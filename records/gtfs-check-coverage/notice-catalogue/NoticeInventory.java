/**
 * Independent source audit for the GTFS validator. Run with JDK 17 on an archived source tree and
 * its matching CLI. This program never loads a feed or invokes the validators.
 */
import com.sun.source.tree.*;
import com.sun.source.util.*;
import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import java.util.stream.Collectors;
import java.util.stream.Stream;
import javax.lang.model.element.*;
import javax.lang.model.type.TypeMirror;
import javax.lang.model.util.Elements;
import javax.lang.model.util.Types;
import javax.tools.*;
import org.mobilitydata.gtfsvalidator.notice.Notice;
import org.mobilitydata.gtfsvalidator.notice.ValidationNotice;
import org.mobilitydata.gtfsvalidator.validator.ClassGraphDiscovery;

public final class NoticeInventory {
  static final String PREFIX = "org.mobilitydata.gtfsvalidator.";
  static final String VP = PREFIX + "validator.";
  static final String ANNOTATION = PREFIX + "annotation.GtfsValidator";
  static final String NC = PREFIX + "notice.NoticeContainer";

  final Map<String, String> origins = new TreeMap<>();
  final Map<ExecutableElement, Set<ExecutableElement>> edges = new LinkedHashMap<>();
  final Map<ExecutableElement, List<Site>> creations = new LinkedHashMap<>();
  final Map<ExecutableElement, List<Sink>> sinks = new LinkedHashMap<>();
  final Map<String, ExecutableElement> entry = new TreeMap<>();
  final List<Residual> references = new ArrayList<>();
  Types types;
  Elements elements;
  Trees trees;
  TypeMirror container, notice;

  boolean overridesValidator(ExecutableElement method) {
    TypeElement enclosing = (TypeElement) method.getEnclosingElement();
    for (String base : List.of("FileValidator", "SingleEntityValidator")) {
      for (Element e : elements.getTypeElement(VP + base).getEnclosedElements()) {
        if (e instanceof ExecutableElement parent
            && parent.getSimpleName().contentEquals("validate")
            && elements.overrides(method, parent, enclosing)) return true;
      }
    }
    return false;
  }

  int constructors;

  record Site(String binary, long line, String kind, String context) {}

  record Sink(String api, long line, String kind, String argumentType) {}

  record Residual(ExecutableElement caller, ExecutableElement target, long line, String reason) {}

  static void require(boolean ok, String message) {
    if (!ok) throw new IllegalArgumentException(message);
  }

  String owner(Element e) {
    return elements.getBinaryName((TypeElement) e.getEnclosingElement()).toString();
  }

  String method(ExecutableElement m) {
    return owner(m).replace(VP, "") + "." + m.getSimpleName();
  }

  boolean is(TypeMirror candidate, TypeMirror target) {
    return candidate != null
        && candidate.getKind() == javax.lang.model.type.TypeKind.DECLARED
        && types.isSubtype(types.erasure(candidate), types.erasure(target));
  }

  final class Scan extends TreePathScanner<Void, Void> {
    final CompilationUnitTree unit;
    final String origin;
    ExecutableElement current;

    Scan(CompilationUnitTree unit, String origin) {
      this.unit = unit;
      this.origin = origin;
    }

    long line(Tree node) {
      return unit.getLineMap()
          .getLineNumber(trees.getSourcePositions().getStartPosition(unit, node));
    }

    @Override
    public Void visitClass(ClassTree node, Void p) {
      TypeElement te = (TypeElement) trees.getElement(getCurrentPath());
      if (te != null
          && te.getAnnotationMirrors().stream()
              .anyMatch(a -> a.getAnnotationType().toString().equals(ANNOTATION))) {
        String key = elements.getBinaryName(te).toString();
        require(origins.putIfAbsent(key, origin) == null, "duplicate validator " + key);
      }
      ExecutableElement saved = current;
      current = null;
      super.visitClass(node, p);
      current = saved;
      return null;
    }

    @Override
    public Void visitMethod(MethodTree node, Void p) {
      ExecutableElement saved = current;
      current = (ExecutableElement) trees.getElement(getCurrentPath());
      if (current != null) {
        edges.putIfAbsent(current, new LinkedHashSet<>());
        if (current.getSimpleName().contentEquals("validate")
            && origins.containsKey(owner(current))
            && overridesValidator(current)) {
          require(current.getModifiers().contains(Modifier.PUBLIC), "non-public entry " + current);
          require(
              entry.putIfAbsent(owner(current), current) == null, "overloaded validate " + current);
        }
      }
      super.visitMethod(node, p);
      current = saved;
      return null;
    }

    void call(ExecutableElement target, Tree node, List<? extends ExpressionTree> args) {
      if (target == null) return;
      if (current != null) edges.get(current).add(target);
      if (!(node instanceof MethodInvocationTree)
          && target.getKind() == ElementKind.CONSTRUCTOR
          && is(target.getEnclosingElement().asType(), notice)) {
        require(current != null, "field-level notice " + node);
        constructors++;
        String context = getCurrentPath().getParentPath().getLeaf().getKind().toString();
        if (context.equals("METHOD_INVOCATION")) {
          Element parent = trees.getElement(getCurrentPath().getParentPath());
          context = method((ExecutableElement) parent);
        }
        creations
            .computeIfAbsent(current, k -> new ArrayList<>())
            .add(new Site(owner(target), line(node), node.getKind().toString(), context));
      }
      if (current == null) return;
      String name = target.getSimpleName().toString();
      if (owner(target).equals(NC) && name.startsWith("addValidationNotice")) {
        require(args != null && !args.isEmpty(), "indirect notice sink " + node);
        ExpressionTree first = args.get(0);
        TypeMirror t = trees.getTypeMirror(new TreePath(getCurrentPath(), first));
        String arg = t.toString();
        if (t instanceof javax.lang.model.type.DeclaredType d) {
          arg = elements.getBinaryName((TypeElement) d.asElement()).toString();
        }
        sinks
            .computeIfAbsent(current, k -> new ArrayList<>())
            .add(new Sink(name, line(node), first.getKind().toString(), arg));
      }
      if (is(target.getReturnType(), notice)) {
        references.add(new Residual(current, target, line(node), "returns-notice"));
      }
      if (args != null)
        for (ExpressionTree arg : args) {
          TypeMirror type = trees.getTypeMirror(new TreePath(getCurrentPath(), arg));
          if (is(type, container)) {
            references.add(new Residual(current, target, line(node), "passes-container"));
          }
          if (is(type, notice) && !owner(target).equals(NC)) {
            references.add(new Residual(current, target, line(node), "passes-notice"));
          }
        }
    }

    @Override
    public Void visitMethodInvocation(MethodInvocationTree node, Void p) {
      call((ExecutableElement) trees.getElement(getCurrentPath()), node, node.getArguments());
      return super.visitMethodInvocation(node, p);
    }

    @Override
    public Void visitNewClass(NewClassTree node, Void p) {
      call((ExecutableElement) trees.getElement(getCurrentPath()), node, node.getArguments());
      return super.visitNewClass(node, p);
    }

    @Override
    public Void visitMemberReference(MemberReferenceTree node, Void p) {
      call((ExecutableElement) trees.getElement(getCurrentPath()), node, null);
      return super.visitMemberReference(node, p);
    }
  }

  Map<ExecutableElement, String> reach(ExecutableElement root) {
    var paths = new LinkedHashMap<ExecutableElement, String>();
    var queue = new ArrayDeque<ExecutableElement>();
    queue.add(root);
    paths.put(root, root.getSimpleName().toString());
    while (!queue.isEmpty()) {
      var head = queue.removeFirst();
      for (var e : edges.getOrDefault(head, Set.of())) {
        if (!edges.containsKey(e) || paths.containsKey(e)) continue;
        paths.put(e, paths.get(head) + " > " + e.getSimpleName());
        queue.add(e);
      }
    }
    return paths;
  }

  void examine(Path original, Path generated) throws Exception {
    JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
    require(compiler != null, "JDK 17 is required");
    var diagnostics = new DiagnosticCollector<JavaFileObject>();
    try (StandardJavaFileManager fm =
        compiler.getStandardFileManager(diagnostics, Locale.ROOT, StandardCharsets.UTF_8)) {
      List<Path> inputs = new ArrayList<>();
      for (Path dir : List.of(original, generated)) {
        try (Stream<Path> files = Files.walk(dir)) {
          inputs.addAll(files.filter(p -> p.toString().endsWith(".java")).sorted().toList());
        }
      }
      var args =
          List.of(
              "--release",
              "17",
              "-proc:none",
              "-encoding",
              "UTF-8",
              "-classpath",
              System.getProperty("java.class.path"));
      JavacTask task =
          (JavacTask)
              compiler.getTask(
                  null, fm, diagnostics, args, null, fm.getJavaFileObjectsFromPaths(inputs));
      var units = task.parse();
      task.analyze();
      boolean errors = false;
      for (var d : diagnostics.getDiagnostics()) {
        if (d.getKind() == Diagnostic.Kind.ERROR) {
          System.err.println(d.toString());
          errors = true;
        }
      }
      require(!errors, "attribution failed");
      types = task.getTypes();
      elements = task.getElements();
      trees = Trees.instance(task);
      container = elements.getTypeElement(NC).asType();
      notice = elements.getTypeElement(PREFIX + "notice.ValidationNotice").asType();
      for (var unit : units) {
        Path p = Path.of(unit.getSourceFile().toUri());
        new Scan(unit, p.startsWith(generated) ? "generated" : "handwritten").scan(unit, null);
      }
    }
  }

  static void output(Path dest, String header, List<String> rows) throws IOException {
    Collections.sort(rows);
    rows.add(0, header);
    Files.write(dest, rows, StandardCharsets.UTF_8);
  }

  void save(Path out) throws Exception {
    Files.createDirectories(out);
    Set<String> discovered =
        ClassGraphDiscovery.discoverValidatorsInDefaultPackage().stream()
            .map(Class::getName)
            .collect(Collectors.toCollection(TreeSet::new));
    require(
        discovered.equals(origins.keySet()),
        "source/JAR validator inventory mismatch " + discovered.size() + " vs " + origins.size());
    require(discovered.equals(entry.keySet()), "unresolved entry");
    Set<ExecutableElement> visited = new HashSet<>();
    int hit = 0;
    List<String> sites = new ArrayList<>(), calls = new ArrayList<>(), issues = new ArrayList<>();
    Set<String> pairs = new TreeSet<>(), classes = new TreeSet<>();
    for (String v : discovered) {
      String name = v.substring(VP.length());
      Set<String> made = new TreeSet<>();
      var paths = reach(entry.get(v));
      visited.addAll(paths.keySet());
      for (var pair : paths.entrySet()) {
        var m = pair.getKey();
        for (var s : creations.getOrDefault(m, List.of())) {
          Class<? extends ValidationNotice> cls =
              Class.forName(s.binary, false, NoticeInventory.class.getClassLoader())
                  .asSubclass(ValidationNotice.class);
          String code = Notice.getCode(cls);
          String severity = ValidationNotice.getDefaultSeverityLevel(cls).name();
          String prefix = String.join("\t", name, origins.get(v), code, severity, s.binary);
          pairs.add(prefix);
          made.add(code);
          sites.add(
              String.join(
                  "\t", prefix, String.valueOf(s.line), s.kind, s.context, pair.getValue()));
          hit++;
        }
        for (var s : sinks.getOrDefault(m, List.of())) {
          calls.add(
              String.join(
                  "\t",
                  name,
                  origins.get(v),
                  s.api,
                  String.valueOf(s.line),
                  s.kind,
                  s.argumentType,
                  pair.getValue()));
        }
      }
      require(!made.isEmpty(), "no emitter identified for " + name);
      classes.add(name + "\t" + origins.get(v) + "\t" + String.join(" ", made));
    }
    require(
        hit == constructors,
        "reachable vs total notice constructions " + hit + " vs " + constructors);
    for (var ref : references) {
      if (!visited.contains(ref.caller) || edges.containsKey(ref.target)) continue;
      issues.add(
          String.join(
              "\t", method(ref.caller), String.valueOf(ref.line), ref.reason, method(ref.target)));
    }
    output(out.resolve("validators.tsv"), "validator\torigin\tcodes", new ArrayList<>(classes));
    String h = "validator\torigin\tcode\tdefault_severity\tbinary_notice";
    output(out.resolve("pairs.tsv"), h, new ArrayList<>(pairs));
    output(out.resolve("sites.tsv"), h + "\tline\tkind\tcontext\tpath", sites);
    output(
        out.resolve("calls.tsv"),
        "validator\torigin\tsink\tline\tkind\targument_type\tpath",
        calls);
    output(out.resolve("external.tsv"), "caller\tline\tkind\ttarget", issues);
    System.out.printf(
        "Audited %d validator roots, %d construction sites, %d validator/notice pairs, %d sinks, %d"
            + " residual references%n",
        discovered.size(), hit, pairs.size(), calls.size() - 1, issues.size() - 1);
  }

  public static void main(String[] args) throws Exception {
    require(args.length == 3, "arguments: authored-validator-dir generated-validator-dir out-dir");
    var audit = new NoticeInventory();
    audit.examine(Path.of(args[0]).toRealPath(), Path.of(args[1]).toRealPath());
    audit.save(Path.of(args[2]));
  }
}
