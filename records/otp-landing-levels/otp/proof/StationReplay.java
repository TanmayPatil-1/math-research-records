import java.io.File;
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.Instant;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import org.onebusaway.gtfs.impl.GtfsRelationalDaoImpl;
import org.onebusaway.gtfs.model.Level;
import org.onebusaway.gtfs.model.Stop;
import org.onebusaway.gtfs.serialization.GtfsReader;
import org.opentripplanner.graph_builder.issue.api.DataImportIssueStore;
import org.opentripplanner.graph_builder.module.AddTransitEntitiesToGraph;
import org.opentripplanner.gtfs.mapping.GTFSToTransitDataImportMapper;
import org.opentripplanner.model.GenericLocation;
import org.opentripplanner.model.impl.TransitDataImportBuilder;
import org.opentripplanner.routing.api.request.RouteRequest;
import org.opentripplanner.street.api.path.step.VerticalTransportation;
import org.opentripplanner.street.api.request.StreetSearchRequest;
import org.opentripplanner.street.graph.Graph;
import org.opentripplanner.street.model.StreetMode;
import org.opentripplanner.street.model.edge.Edge;
import org.opentripplanner.street.model.edge.ElevatorAlightEdge;
import org.opentripplanner.street.model.edge.ElevatorBoardEdge;
import org.opentripplanner.street.model.edge.ElevatorHopEdge;
import org.opentripplanner.street.model.edge.PathwayEdge;
import org.opentripplanner.street.model.edge.PathwayEscalatorEdge;
import org.opentripplanner.street.model.vertex.StationElementVertex;
import org.opentripplanner.street.path.DefaultStreetPath;
import org.opentripplanner.street.search.StreetSearchBuilder;
import org.opentripplanner.street.search.state.State;
import org.opentripplanner.street.service.streetdetails.internal.DefaultStreetDetailsRepository;
import org.opentripplanner.street.service.streetdetails.internal.DefaultStreetDetailsService;
import org.opentripplanner.streetadapter.StreetSearchRequestMapper;
import org.opentripplanner.transit.model.site.Pathway;
import org.opentripplanner.transit.model.site.PathwayMode;
import org.opentripplanner.transit.model.site.StationElement;
import org.opentripplanner.transit.model.site.StopTransferPriority;
import org.opentripplanner.transit.service.SiteRepository;

/** Exercise the OTP GTFS reader, mapper, graph build and station-only street search offline. */
final class StationReplay {

  private record Pair(String from, String to) {}

  private record Link(Pair endpoints, int modeGroup, double distance) {}

  private record Lift(Pathway path, StationElement<?, ?> from, StationElement<?, ?> to) {}

  private final String id;
  private final boolean mapped;
  private final GraphQLReplay api;
  private final Graph graph = new Graph();
  private final DefaultStreetDetailsRepository details = new DefaultStreetDetailsRepository();
  private final Map<String, StationElementVertex> stations = new TreeMap<>();
  private final Map<Pair, Lift> directions = new HashMap<>();
  private final Map<Link, Set<String>> direct = new HashMap<>();
  private final Map<Pair, VerticalTransportation.Elevator> instructions = new HashMap<>();
  private final DefaultStreetDetailsService service = new DefaultStreetDetailsService(details);
  private final Set<String> masked = new HashSet<>();

  static void check(boolean test, String explanation) {
    if (!test) throw new IllegalArgumentException(explanation);
  }

  private void register(Pathway path, StationElement<?, ?> a, StationElement<?, ?> b) {
    var key = path.getId().getId();
    if (path.getPathwayMode() == PathwayMode.ELEVATOR) {
      var pair = new Pair(
        "elevator/" + a.getId() + "_" + path.getId(),
        "elevator/" + b.getId() + "_" + path.getId()
      );
      check(directions.put(pair, new Lift(path, a, b)) == null, "duplicate lift direction");
    } else {
      var pair = new Pair(a.getId().getId(), b.getId().getId());
      // Some stations have stairs, an escalator and a walkway sharing both endpoints.
      int group = switch (path.getPathwayMode()) {
        case STAIRS -> 2;
        case ESCALATOR -> 4;
        default -> 1;
      };
      var link = new Link(pair, group, path.getLengthWithFallback());
      var alternatives = direct.computeIfAbsent(link, ignored -> new TreeSet<>());
      // The packaged feeds have unique keys. Local feeds may have indistinguishable links.
      check(id.equals("stationLocal") || alternatives.isEmpty(), "ambiguous link " + link);
      check(alternatives.add(key), "duplicate directed pathway " + key);
    }
  }

  StationReplay(File zip, String id, boolean projection, boolean mapped) throws Exception {
    this.mapped = mapped;
    this.id = id;
    String feed = "TEST";
    var reader = new GtfsReader();
    reader.setDefaultAgencyId(feed);
    reader.setInputLocation(zip);
    if (projection) {
      reader.setEntityClasses(
        List.of(Level.class, Stop.class, org.onebusaway.gtfs.model.Pathway.class)
      );
    }
    var dao = new GtfsRelationalDaoImpl();
    reader.setEntityStore(dao);
    reader.run();
    if (!projection) {
      check(dao.getAllTrips().size() == 2 && dao.getAllStopTimes().size() == 4, "service rows");
    }
    for (var line : dao.getAllPathways()) {
      if (line.getPathwayMode() == 2 || line.getPathwayMode() == 4) {
        masked.add(line.getId().getId());
      }
    }
    var builder = new TransitDataImportBuilder(new SiteRepository(), DataImportIssueStore.NOOP);
    var mapper = new GTFSToTransitDataImportMapper(
      builder,
      feed,
      DataImportIssueStore.NOOP,
      false,
      StopTransferPriority.defaultValue()
    );
    mapper.mapStopTripAndRouteDataIntoBuilder(dao);
    check(builder.getPathways().size() == dao.getAllPathways().size(), "pathway mapping");
    for (var p : builder.getPathways()) {
      register(p, p.getFromStop(), p.getToStop());
      if (p.isBidirectional()) register(p, p.getToStop(), p.getFromStop());
    }
    for (var alternatives : direct.values()) {
      if (alternatives.size() > 1 && !Collections.disjoint(masked, alternatives)) {
        check(masked.containsAll(alternatives), "mixed filter permissions");
        masked.add(String.join("+", alternatives));
      }
    }
    // OTP itself adds zero-distance links from boarding areas to their parent platforms.
    for (var area : builder.getBoardingAreas().asImmutableMap().values()) {
      if (area.getParentStop() == null) continue;
      var child = area.getId().getId();
      var parent = area.getParentStop().getId().getId();
      var name = Set.of("parent:" + child);
      for (var pair : List.of(new Pair(child, parent), new Pair(parent, child))) {
        // The link's group depends on whether the boarding area is wheelchair accessible.
        for (int group : List.of(1, 2)) {
          check(direct.put(new Link(pair, group, 0.0), name) == null, "ambiguous parent link");
        }
      }
    }
    var imported = builder.build();
    api = new GraphQLReplay(imported.siteRepository(), service);
    AddTransitEntitiesToGraph.addToGraph(imported, 0, graph, details);
    graph.index();
    for (var vertex : graph.findVertices(StationElementVertex.class)) {
      check(stations.put(vertex.getId().getId(), vertex) == null, "duplicate station vertex");
    }
    System.out.printf(
      Locale.ROOT,
      "%s %d source stops, %d pathways, %d directed lift hops%n",
      id,
      dao.getAllStops().size(),
      dao.getAllPathways().size(),
      directions.size()
    );
  }

  private StreetSearchRequest request(String from, String to) {
    var instant = Instant.parse("2026-12-31T10:00:00Z");
    var builder = mapped
      ? StreetSearchRequestMapper.map(
          RouteRequest.of()
            .withFrom(GenericLocation.fromStopId(stations.get(from).getId()))
            .withTo(GenericLocation.fromStopId(stations.get(to).getId()))
            .withDateTime(instant)
            .withJourney(j -> j.withWheelchair(true))
            .buildRequest()
        )
      : StreetSearchRequest.of().withStartTime(instant).withWheelchairEnabled(true);
    var req = builder.withMode(StreetMode.WALK).build();
    check(req.wheelchairEnabled() && req.startTime().equals(instant), "request mapping");
    check(req.walk().speed() == (mapped ? 1.0 : 1.33), "unexpected walk speed");
    check(req.walk().reluctance() == 2.0, "unexpected walk reluctance");
    check(req.wheelchair().inaccessibleStreetReluctance() == 25, "accessibility multiplier");
    check(req.wheelchair().stairsReluctance() == 100, "stairs multiplier");
    return req;
  }

  private static String index(StationElement<?, ?> element) {
    return element.level() == null ? "" : Double.toString(element.level().index());
  }

  private String label(Edge edge, StationElement<?, ?> element) {
    var info = details.findHorizontalEdgeLevelInfo(edge);
    if (info.isEmpty()) return "";
    var src = element.level();
    check(src != null, "invented label");
    var expected = Objects.requireNonNullElse(src.name(), String.valueOf(src.index()));
    check(
      info.get().name().equals(expected) && info.get().level() == src.index(),
      "label mismatch"
    );
    return Double.toString(info.get().level());
  }

  private static Pair labels(Edge hop) {
    return new Pair(hop.getFromVertex().getLabelString(), hop.getToVertex().getLabelString());
  }

  private Lift movement(Edge edge) {
    return Objects.requireNonNull(directions.get(labels(edge)), "unexpected or reversed elevator");
  }

  private static State advance(State state, Edge edge) {
    check(edge.getFromVertex() == state.getVertex(), "non-contiguous hop");
    var result = edge.traverse(state);
    check(result.length == 1 && result[0].getVertex() == edge.getToVertex(), "traversal");
    return result[0];
  }

  private static String quoted(String text) {
    var quote = Character.toString(34);
    return quote + text.replace(quote, quote + quote) + quote;
  }

  private List<VerticalTransportation.Elevator> elevators(DefaultStreetPath path) {
    return path
      .computeLegs(0, service)
      .stream()
      .flatMap(leg -> leg.computeSteps().stream())
      .map(step -> step.verticalTransportation())
      .filter(VerticalTransportation.Elevator.class::isInstance)
      .map(VerticalTransportation.Elevator.class::cast)
      .toList();
  }

  /** Check every directed lift, including the independent board and alight vertices. */
  private void inventory(PrintWriter out) {
    Map<String, Edge> board = new HashMap<>(),
      alight = new HashMap<>();
    List<ElevatorHopEdge> hops = new ArrayList<>();
    for (var v : graph.getVertices()) {
      for (var e : v.getOutgoing()) {
        if (e instanceof ElevatorBoardEdge) {
          check(board.put(e.getToVertex().getLabelString(), e) == null, "duplicate board");
        } else if (e instanceof ElevatorAlightEdge) {
          check(alight.put(e.getFromVertex().getLabelString(), e) == null, "duplicate alight");
        } else if (e instanceof ElevatorHopEdge hop) {
          hops.add(hop);
        }
      }
    }
    check(
      hops.size() == directions.size() &&
        board.size() == hops.size() &&
        alight.size() == hops.size(),
      "expected a separate board and alight per hop"
    );
    var seen = new HashSet<Pair>();
    List<String> rows = new ArrayList<>();
    for (var edge : hops) {
      var m = movement(edge);
      var key = labels(edge);
      check(seen.add(key), "duplicate hop");
      var entry = board.get(key.from);
      var exit = alight.get(key.to);
      check(entry.getFromVertex() == stations.get(m.from.getId().getId()), "wrong board");
      check(exit.getToVertex() == stations.get(m.to.getId().getId()), "wrong alight");
      long seconds = edge
        .getTravelTime()
        .map(d -> d.getSeconds())
        .orElse(0L);
      check(seconds == m.path.getTraversalTime(), "explicit time changed");
      var request = request(m.from.getId().getId(), m.to.getId().getId());
      var origin = new State(entry.getFromVertex(), request);
      var beforeAlight = advance(advance(origin, entry), edge);
      var finalState = advance(beforeAlight, exit);
      long expectedSeconds = seconds > 0 ? seconds : (long) (20 * edge.getLevels());
      check(
        finalState.getElapsedTimeMilliseconds() == (90 + expectedSeconds) * 1000,
        "observed time per lift"
      );
      var directPath = new DefaultStreetPath(finalState);
      var ride = elevators(directPath);
      api.add(
        String.join(
          ",",
          id,
          "hop",
          m.from.getId().getId(),
          m.to.getId().getId(),
          m.path.getId().getId(),
          ""
        ),
        directPath,
        ride
      );
      check(ride.size() == 1, "expected exactly one elevator instruction");
      var step = ride.getFirst();
      check(
        Objects.equals(step.from(), details.findHorizontalEdgeLevelInfo(entry).orElse(null)) &&
          Objects.equals(step.to(), details.findHorizontalEdgeLevelInfo(exit).orElse(null)),
        "step levels disagree with graph"
      );
      instructions.put(key, step);
      rows.add(
        String.join(
          ",",
          id,
          m.path.getId().getId(),
          m.from.getId().getId(),
          m.to.getId().getId(),
          index(m.from),
          index(m.to),
          Double.toString(edge.getLevels()),
          label(entry, m.from),
          label(exit, m.to),
          Long.toString(seconds),
          step.verticalDirection().name(),
          quoted(step.from() == null ? "" : step.from().name()),
          quoted(step.to() == null ? "" : step.to().name()),
          Long.toString(finalState.getElapsedTimeMilliseconds())
        )
      );
    }
    Collections.sort(rows);
    rows.forEach(out::println);
  }

  private String key(Edge edge) {
    if (edge instanceof ElevatorHopEdge) return movement(edge).path.getId().getId();
    if (
      edge.getFromVertex() instanceof StationElementVertex a &&
      edge.getToVertex() instanceof StationElementVertex b
    ) {
      int group =
        edge instanceof PathwayEscalatorEdge
          ? 4
          : edge instanceof PathwayEdge p && !p.isWheelchairAccessible()
            ? 2
            : 1;
      var pair = new Pair(a.getId().getId(), b.getId().getId());
      var link = new Link(pair, group, edge.getDistanceMeters());
      return String.join(
        "+",
        Objects.requireNonNull(direct.get(link), "unmatched direct edge " + link)
      );
    }
    return "";
  }

  // Read the concrete state chain to cross-check GTFS IDs, elapsed time and routing cost.
  @SuppressWarnings("deprecation")
  private void route(PrintWriter out, PrintWriter costs, String from, String to, String filter) {
    Set<String> blocked = new HashSet<>();
    if (!filter.equals("none")) blocked.addAll(masked);
    if (filter.equals("outage905")) blocked.addAll(List.of("haecl-100", "haecl-101"));
    var req = request(from, to);
    check(req.elevator().hopTime().getSeconds() == 20, "default per-level fallback");
    check(req.elevator().boardSlack().getSeconds() == 90, "default boarding reserve");
    var search = StreetSearchBuilder.of()
      .withRequest(req)
      .withFrom(Objects.requireNonNull(stations.get(from)))
      .withTo(Objects.requireNonNull(stations.get(to)))
      .withPreStartHook(() -> {});
    if (!blocked.isEmpty()) search.withSkipEdgeStrategy((s, edge) -> blocked.contains(key(edge)));
    var paths = search.getPathsToTarget();
    var prefix = String.join(",", id, from, to, filter);
    if (paths.isEmpty()) {
      out.println(prefix + ",0,,,");
      costs.println(prefix + ",,");
      return;
    }
    check(paths.size() == 1, "unexpected number of paths");
    var path = (DefaultStreetPath) paths.getFirst();
    var expected = new ArrayList<VerticalTransportation.Elevator>();
    List<String> steps = new ArrayList<>(),
      nodes = new ArrayList<>();
    for (var state : path.states()) {
      if (state.getVertex() instanceof StationElementVertex x) nodes.add(x.getId().getId());
      if (state.getBackEdge() != null) {
        if (state.getBackEdge() instanceof ElevatorHopEdge e) {
          expected.add(Objects.requireNonNull(instructions.get(labels(e))));
        }
        var k = key(state.getBackEdge());
        check(!blocked.contains(k), "closed pathway");
        if (!k.isEmpty()) steps.add(k);
      }
    }
    check(steps.size() + 1 == nodes.size(), "missing route detail");
    check(elevators(path).equals(expected), "route elevator instructions " + prefix);
    api.add(String.join(",", id, "route", from, to, "", filter), path, expected);
    out.printf(
      Locale.ROOT,
      "%s,%d,%d,%s,%s%n",
      prefix,
      paths.size(),
      path.states().getLast().getElapsedTimeMilliseconds(),
      String.join("|", steps),
      String.join("|", nodes)
    );
    costs.printf(
      Locale.ROOT,
      "%s,%.6f,%s%n",
      prefix,
      path.states().getLast().getWeight(),
      String.join(
        "|",
        expected
          .stream()
          .map(i -> i.verticalDirection().name())
          .toList()
      )
    );
  }

  public static void main(String[] args) throws Exception {
    boolean mapped = args.length == 3 && args[2].equals("--mapped");
    check(args.length == 2 || mapped, "expected input, output and optional --mapped");
    var root = Path.of(args[0]);
    var output = Path.of(args[1]);
    try (
      var out = new PrintWriter(output.resolve("routes.csv").toFile(), StandardCharsets.UTF_8);
      var api = new PrintWriter(output.resolve("api.csv").toFile(), StandardCharsets.UTF_8);
      var costs = new PrintWriter(output.resolve("costs.csv").toFile(), StandardCharsets.UTF_8);
      var hops = new PrintWriter(output.resolve("hops.csv").toFile(), StandardCharsets.UTF_8)
    ) {
      out.println("case_id,origin,destination,filter,routes,elapsed_ms,links,vertices");
      api.println(
        "case_id,source,origin,destination,pathway_id,filter,position,feature,vertical_direction,from_level,from_name,to_level,to_name"
      );
      costs.println("case_id,origin,destination,filter,weight,elevators");
      hops.println(
        "case_id,pathway_id,origin,destination,input_from,input_to,levels,board,alight,explicit_seconds,vertical_direction,from_name,to_name,observed_ms"
      );
      for (var test : Files.readAllLines(root.resolve("cases.txt"))) {
        var probe = new StationReplay(
          root.resolve(test + ".zip").toFile(),
          test,
          test.startsWith("station"),
          mapped
        );
        probe.inventory(hops);
        for (var line : Files.readAllLines(root.resolve(test + ".txt"))) {
          String[] p = line.split(",");
          probe.route(out, costs, p[0], p[1], p[2]);
        }
        probe.api.write(api);
      }
      check(
        !api.checkError() && !out.checkError() && !costs.checkError() && !hops.checkError(),
        "writing traces"
      );
    }
  }
}
