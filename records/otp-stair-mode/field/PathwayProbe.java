import java.io.File;
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.Instant;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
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
import org.opentripplanner.streetadapter.StreetSearchRequestMapper;
import org.opentripplanner.street.api.request.StreetSearchRequest;
import org.opentripplanner.street.graph.Graph;
import org.opentripplanner.street.model.StreetMode;
import org.opentripplanner.street.model.edge.Edge;
import org.opentripplanner.street.model.edge.ElevatorHopEdge;
import org.opentripplanner.street.model.edge.PathwayEdge;
import org.opentripplanner.street.model.edge.PathwayEscalatorEdge;
import org.opentripplanner.street.model.vertex.StationElementVertex;
import org.opentripplanner.street.path.DefaultStreetPath;
import org.opentripplanner.street.search.StreetSearchBuilder;
import org.opentripplanner.street.search.state.State;
import org.opentripplanner.street.service.streetdetails.internal.DefaultStreetDetailsRepository;
import org.opentripplanner.transit.model.site.StopTransferPriority;
import org.opentripplanner.transit.service.SiteRepository;

/** Offline station-only requests. Never infer a counted stair from an inaccessible connector. */
final class PathwayProbe {
  private record Direct(String from, String to, int mode) {}
  private final Graph graph = new Graph();
  private final boolean mapped;
  private final Map<String, StreetSearchRequest> preferences = new HashMap<>();
  private final Map<Direct, String> ids = new HashMap<>();
  private final Map<String, StationElementVertex> stations = new HashMap<>();
  private final Set<String> excluded = new HashSet<>();

  private static void require(boolean ok, String message) {
    if (!ok) throw new IllegalArgumentException(message);
  }

  private void add(String a, String b, int mode, String id) {
    require(mode == 1 || mode == 2 || mode == 4 || mode == 5, "unsupported pathway mode");
    require(ids.put(new Direct(a, b, mode), id) == null, "duplicate directed pathway");
    if (mode == 2 || mode == 4) excluded.add(id);
  }

  PathwayProbe(File file, boolean mapped) throws Exception {
    this.mapped = mapped;
    String feed = "TEST";
    var reader = new GtfsReader();
    var dao = new GtfsRelationalDaoImpl();
    reader.setDefaultAgencyId(feed);
    reader.setEntityStore(dao);
    reader.setInputLocation(file);
    reader.setEntityClasses(List.of(Level.class, Stop.class, org.onebusaway.gtfs.model.Pathway.class));
    reader.run();
    var builder = new TransitDataImportBuilder(new SiteRepository(), DataImportIssueStore.NOOP);
    var mapper = new GTFSToTransitDataImportMapper(builder, feed, DataImportIssueStore.NOOP,
      false, StopTransferPriority.defaultValue());
    mapper.mapStopTripAndRouteDataIntoBuilder(dao);
    require(dao.getAllPathways().size() == builder.getPathways().size(), "unmapped pathways");
    for (var row : dao.getAllPathways()) {
      String a = row.getFromStop().getId().getId();
      String b = row.getToStop().getId().getId();
      int mode = row.getPathwayMode();
      String id = row.getId().getId();
      add(a, b, mode, id);
      if (row.getIsBidirectional() == 1) add(b, a, mode, id);
    }
    for (var area : builder.getBoardingAreas().asImmutableMap().values()) {
      String child = area.getId().getId();
      String parent = Objects.requireNonNull(area.getParentStop()).getId().getId();
      for (var pair : List.of(new Direct(child, parent, 0), new Direct(parent, child, 0))) {
        ids.put(pair, "parent:" + child);
      }
    }
    AddTransitEntitiesToGraph.addToGraph(builder.build(), 0, graph, new DefaultStreetDetailsRepository());
    graph.index();
    for (var v : graph.findVertices(StationElementVertex.class)) {
      require(stations.put(v.getId().getId(), v) == null, "duplicate graph location");
    }
  }

  private String id(Edge edge) {
    if (!(edge.getFromVertex() instanceof StationElementVertex from) ||
        !(edge.getToVertex() instanceof StationElementVertex to)) return "";
    String a = from.getId().getId();
    String b = to.getId().getId();
    String parent = ids.get(new Direct(a, b, 0));
    if (parent != null) return parent;
    int kind = edge instanceof PathwayEscalatorEdge ? 4 :
      edge instanceof PathwayEdge p && !p.isWheelchairAccessible() ? 2 : 1;
    return Objects.requireNonNull(ids.get(new Direct(a, b, kind)), "unexpected edge " + a + " " + b);
  }

  private StreetSearchRequest request(String policy) {
    boolean wheelchair = !policy.equals("walk");
    var b = mapped ?
      // Dummy coordinates satisfy RouteRequest validation. Clear both envelopes because the
      // station search uses explicit graph vertices and no street-link search.
      StreetSearchRequestMapper.map(RouteRequest.of()
        .withFrom(GenericLocation.fromCoordinate(0,0))
        .withTo(GenericLocation.fromCoordinate(1,1))
        .withJourney(j -> j.withWheelchair(wheelchair)).buildRequest())
        .withFromEnvelope(null).withToEnvelope(null) :
      StreetSearchRequest.of();
    b.withMode(StreetMode.WALK)
      .withStartTime(Instant.parse("2026-12-28T09:01:20Z"))
      .withWheelchairEnabled(!policy.equals("walk"));
    if (policy.startsWith("factor")) {
      b.withWheelchair(w -> w.withStairsReluctance(Double.parseDouble(policy.substring(6))));
    }
    var request = b.build();
    require(request.walk().speed() == (mapped ? (wheelchair ? 1.0 : 1.35) : 1.33), "unexpected speed " + request.walk().speed());
    require(request.walk().reluctance() == 2.0, "unexpected reluctance");
    return request;
  }

  @SuppressWarnings("deprecation")
  private void run(PrintWriter out, String a, String b, String policy) {
    var req = preferences.computeIfAbsent(policy, this::request);
    var search = StreetSearchBuilder.of()
      .withRequest(req)
      .withFrom(Objects.requireNonNull(stations.get(a), a))
      .withTo(Objects.requireNonNull(stations.get(b), b))
      .withPreStartHook(() -> {});
    if (policy.equals("omit")) search.withSkipEdgeStrategy((state, edge) -> excluded.contains(id(edge)));
    var paths = search.getPathsToTarget();
    String key = a + "," + b + "," + policy;
    if (paths.isEmpty()) {
      out.println(key + ",,,,");
      return;
    }
    require(paths.size() == 1, "multiple search results");
    var states = ((DefaultStreetPath) paths.getFirst()).states();
    var last = states.getLast();
    var vertices = new ArrayList<String>();
    var links = new ArrayList<String>();
    boolean inLift = false;
    for (var s : states) {
      if (s.getBackEdge() instanceof ElevatorHopEdge) inLift = true;
      if (!(s.getVertex() instanceof StationElementVertex current)) continue;
      String v = current.getId().getId();
      if (!vertices.isEmpty()) {
        String edgeId = inLift
          ? Objects.requireNonNull(ids.get(new Direct(vertices.getLast(), v, 5)))
          : id(s.getBackEdge());
        require(!edgeId.isEmpty(), "missing edge id");
        links.add(edgeId);
      }
      vertices.add(v);
      inLift = false;
    }
    out.printf(Locale.ROOT, "%s,%d,%.6f,%s,%s%n", key, last.getElapsedTimeMilliseconds(),
      last.getWeight(), String.join("|", links), String.join("|", vertices));
  }

  /** No transit service is required for a station-only comparison. */
  public static void main(String[] args) throws Exception {
    var probe = new PathwayProbe(new File(args[0]), args[3].equals("mapped"));
    try (var out = new PrintWriter(new File(args[2]), StandardCharsets.UTF_8)) {
      out.println("origin,destination,policy,ms,weight,ids,vertices");
      for (String query : Files.readAllLines(Path.of(args[1]))) {
        var r = query.split(",");
        probe.run(out, r[0], r[1], r[2]);
      }
      require(!out.checkError(), "could not write traces");
    }
  }
}
