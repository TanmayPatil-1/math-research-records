package audit;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;
import org.junit.runner.*;
import org.junit.runner.notification.*;
import org.mobilitydata.gtfsvalidator.annotation.GtfsValidator;
import org.mobilitydata.gtfsvalidator.notice.NoticeContainer;
import org.mobilitydata.gtfsvalidator.notice.ValidationNotice;
import org.mobilitydata.gtfsvalidator.validator.FileValidator;
import org.mobilitydata.gtfsvalidator.validator.SingleEntityValidator;

/** Synchronous observer. Records attempted emissions before any export cap is applied. */
public final class Probe {
  static final StackWalker WALKER =
      StackWalker.getInstance(StackWalker.Option.RETAIN_CLASS_REFERENCE);
  static final SortedMap<String, Integer> hits = new TreeMap<>();
  static volatile String source;
  static int calls, outside;

  static boolean isEntry(StackWalker.StackFrame frame) {
    if (!frame.getMethodName().equals("validate")) return false;
    var cls = frame.getDeclaringClass();
    if (!cls.isAnnotationPresent(GtfsValidator.class)) return false;
    var signature = frame.getMethodType();
    int n = signature.parameterCount();
    return ((n == 1 && FileValidator.class.isAssignableFrom(cls))
            || (n == 2 && SingleEntityValidator.class.isAssignableFrom(cls)))
        && signature.parameterType(n - 1).equals(NoticeContainer.class);
  }

  public static synchronized void observe(ValidationNotice notice, String severity) {
    calls++;
    String validator =
        WALKER.walk(
            stack ->
                stack
                    .filter(Probe::isEntry)
                    .map(frame -> frame.getDeclaringClass().getSimpleName())
                    .findFirst()
                    .orElse(""));
    if (validator.isEmpty()) {
      outside++;
      validator = "OUTSIDE";
    }
    var key =
        String.join(
            "\t",
            validator,
            notice.getCode(),
            notice.getClass().getName(),
            severity,
            Objects.requireNonNull(source));
    hits.merge(key, 1, Integer::sum);
  }

  public static synchronized void save(Path output) throws Exception {
    var lines = new ArrayList<String>();
    lines.add("validator\tcode\tbinary_notice\tseverity\tinput\tattempts");
    hits.forEach((key, count) -> lines.add(key + "\t" + count));
    Files.write(output, lines);
    System.out.printf("Calls %d outside validator roots %d%n", calls, outside);
  }

  public static void main(String[] args) throws Exception {
    if (args[1].equals("--feed")) {
      source = args[2] + ".zip";
      Runtime.getRuntime()
          .addShutdownHook(
              new Thread(
                  () -> {
                    try {
                      save(Path.of(args[0]));
                    } catch (Exception e) {
                      throw new RuntimeException(e);
                    }
                  }));
      org.mobilitydata.gtfsvalidator.cli.Main.main(Arrays.copyOfRange(args, 3, args.length));
      return;
    }
    var runner = new JUnitCore();
    runner.addListener(
        new RunListener() {
          @Override
          public void testStarted(Description d) {
            source = d.getTestClass().getSimpleName() + "." + d.getMethodName();
          }

          @Override
          public void testFinished(Description d) {
            source = null;
          }
        });
    Class<?>[] tests = new Class<?>[args.length - 1];
    for (int i = 1; i < args.length; i++) tests[i - 1] = Class.forName(args[i]);
    var result = runner.run(tests);
    System.out.printf(
        "JUnit classes %d tests %d ignored %d assumptions skipped %d failures %d%n",
        tests.length,
        result.getRunCount(),
        result.getIgnoreCount(),
        result.getAssumptionFailureCount(),
        result.getFailureCount());
    if (!result.wasSuccessful()) {
      for (Failure f : result.getFailures()) System.err.println(f.getTrace());
      throw new AssertionError("JUnit failures");
    }
    save(Path.of(args[0]));
  }
}
