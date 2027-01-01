package org.opentripplanner.transit.transfer.regular.internal;

import java.io.PrintWriter;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;
import org.opentripplanner.core.model.id.FeedScopedId;
import org.opentripplanner.place.api.NearbyStop;
import org.opentripplanner.routing.api.request.RouteRequest;
import org.opentripplanner.routing.graph.SerializedGraphObject;
import org.opentripplanner.street.model.edge.ElevatorHopEdge;
import org.opentripplanner.street.model.edge.EscalatorEdge;
import org.opentripplanner.street.model.edge.StreetEdge;
import org.opentripplanner.transfer.streetadapter.ClosableFacilities;
import org.opentripplanner.transfer.streetadapter.RaptorStopIndexAdaptor;
import org.opentripplanner.transfer.streetadapter.RegularTransferPreferencesMapper;
import org.opentripplanner.transfer.streetadapter.StreetTransferPathProvider;
import org.opentripplanner.transit.transfer.regular.AlternativePath;
import org.opentripplanner.transit.transfer.regular.spi.TransferSearch;

/** Compare the saved transfer choices with fresh street searches on the same graph. */
public final class Matrix {

  static final List<String> IDS = List.of(
    "F.PA1",
    "F.PA2",
    "F.PA3",
    "F.PA4",
    "F.PA5",
    "F.PA6",
    "F.A 9",
    "F.A 10"
  );

  static void require(boolean condition, Object msg) {
    if (!condition) throw new IllegalStateException(String.valueOf(msg));
  }

  static Set<String> closed(int mask) {
    var ids = new TreeSet<String>();
    for (int i = 0; i < IDS.size(); ++i) if ((mask & (1 << i)) != 0) ids.add(IDS.get(i));
    return Set.copyOf(ids);
  }

  static String describe(TransferSearch<NearbyStop> search, NearbyStop path, Set<String> closed) {
    if (path == null) return "-";
    var criteria = search.computePathCriteria(path).orElseThrow();
    var ids = ClosableFacilities.ids(path);
    require(Collections.disjoint(ids, closed), ids + " vs " + closed);
    int used = 0,
      stairs = 0,
      escalators = 0,
      unnamed = 0;
    for (var id : ids) {
      require(IDS.contains(id), id);
      used |= 1 << IDS.indexOf(id);
    }
    for (var edge : path.edges()) {
      if (edge instanceof EscalatorEdge) ++escalators;
      if (edge instanceof StreetEdge e && e.isStairs()) ++stairs;
      if (edge instanceof ElevatorHopEdge e && e.id().isEmpty()) ++unnamed;
    }
    return (
      used +
      "/" +
      criteria.durationInSeconds() +
      "/" +
      criteria.c1() +
      "/" +
      stairs +
      "/" +
      escalators +
      "/" +
      unnamed
    );
  }

  static void trace(
    PrintWriter out,
    SerializedGraphObject data,
    String profile,
    int rank,
    NearbyStop path
  ) {
    int n = 0;
    for (var e : path.edges()) {
      var a = e.getFromVertex();
      var b = e.getToVertex();
      var level = data.streetDetailsRepository
        .findHorizontalEdgeLevelInfo(e)
        .map(t -> Double.toString(t.level()))
        .orElse("");
      String lift = e instanceof ElevatorHopEdge hop ? hop.id().orElse("") : "";
      out.println(
        String.join(
          "\t",
          profile,
          Integer.toString(rank),
          Integer.toString(n++),
          a.getLabelString().replaceFirst("^split_[0-9]+$", "split"),
          Long.toString(Math.round(a.getY() * 1e7)),
          Long.toString(Math.round(a.getX() * 1e7)),
          e.getClass().getSimpleName(),
          b.getLabelString().replaceFirst("^split_[0-9]+$", "split"),
          Long.toString(Math.round(b.getY() * 1e7)),
          Long.toString(Math.round(b.getX() * 1e7)),
          Long.toString(Math.round(e.getDistanceMeters() * 1000)),
          lift,
          level,
          e instanceof StreetEdge v ? Boolean.toString(v.isWheelchairAccessible()) : ""
        )
      );
    }
  }

  public static void main(String[] args) throws Exception {
    var data = SerializedGraphObject.load(Path.of(args[0]).toFile());
    data.graph.index();
    var indexed = new RaptorStopIndexAdaptor(data.transitRepository.getSiteRepository());
    var facilities = new TreeSet<String>();
    for (var edge : data.graph.listEdges()) {
      if (edge instanceof ElevatorHopEdge e) e.id().ifPresent(facilities::add);
    }
    require(facilities.equals(new TreeSet<>(IDS)), facilities);
    var platforms = new TreeMap<Integer, Integer>();
    for (String line : Files.readAllLines(Path.of(args[1]))) {
      var row = line.split("\t");
      var id = FeedScopedId.of("1", row[1]);
      int index = indexed.toStopIndex(id);
      require(index >= 0 && id.equals(indexed.toStopId(index)), line);
      require(platforms.put(Integer.parseInt(row[0]), index) == null, row[0]);
    }
    var repo =
      (DefaultRegularTransferRepository<NearbyStop>) data.regularTransferBuildRepository.createRuntimeRepository();
    var templates = repo.freeze().paths();
    var parameters = data.buildConfig.transferProfiles();
    require(parameters.pathAlternatives(), "expected alternatives");
    var provider = new StreetTransferPathProvider(
      data.graph,
      StreetTransferPathProvider.createNearbyStopFinder(data.graph, data.transitRepository)
    );
    var directory = Path.of(args[2]);
    try (
      var out = new PrintWriter(Files.newBufferedWriter(directory.resolve("matrix.csv")));
      var saved = new PrintWriter(Files.newBufferedWriter(directory.resolve("templates.csv")));
      var trace = new PrintWriter(Files.newBufferedWriter(directory.resolve("crossing.tsv")))
    ) {
      out.println("profile,from,to,mask,stored,fresh,sameEdges");
      saved.println("profile,from,to,rank,path");
      trace.println(
        "profile\trank\tstep\tfrom\tlatE7\tlonE7\tedge\tto\tendLatE7\tendLonE7\tmm\tid\tlevel\twheelchairFlag"
      );
      for (var item : parameters.profiles()) {
        var profile = new TransferProfileState<NearbyStop, RouteRequest>(
          item,
          parameters.maxDurations(item.type()),
          provider,
          new RegularTransferPreferencesMapper()
        );
        var prefs = profile.userPreferences();
        require(templates.profiles().contains(prefs), prefs);
        var search = profile.search();
        // Preserve the actual order of the graph-build templates, including plain transfers.
        for (var from : platforms.entrySet()) {
          for (var to : platforms.entrySet()) {
            if (from.getKey().equals(to.getKey())) continue;
            var best = templates.findPath(prefs, from.getValue(), to.getValue());
            require(best != null, "expected a baseline path for each directed platform pair");
            var paths = templates.alternativePaths(prefs, from.getValue(), to.getValue());
            if (paths.isEmpty()) {
              require(ClosableFacilities.ids(best).isEmpty(), "untracked lift");
              paths = List.of(new AlternativePath<>(best, Set.of()));
            }
            require(paths.getFirst().path().edges().equals(best.edges()), "primary path");
            int rank = 0;
            for (var p : paths) {
              require(
                ClosableFacilities.ids(p.path()).equals(p.closableFacilityIds()),
                "id mismatch"
              );
              require(
                search.accepts(
                  indexed.toStopId(from.getValue()),
                  indexed.toStopId(to.getValue()),
                  search.computePathCriteria(p.path()).orElseThrow(),
                  profile.maxDurations()
                ),
                "stored path fails profile duration check"
              );
              saved.println(
                item.id() +
                  "," +
                  from.getKey() +
                  "," +
                  to.getKey() +
                  "," +
                  rank +
                  "," +
                  describe(search, p.path(), Set.of())
              );
              if (from.getKey() == 6 && to.getKey() == 16) trace(
                trace,
                data,
                item.id(),
                rank,
                p.path()
              );
              ++rank;
            }
          }
        }
        int count = 0;
        for (int mask = 0; mask < 1 << IDS.size(); ++mask) {
          // This reference searches the streets again with the reported closures already applied.
          // It bypasses the stored templates and transit-pattern thinning. The two-argument
          // provider above accepts every source and target for this street-only comparison.
          var blocked = closed(mask);
          var selection = new OpenTemplatePaths<>(templates, blocked);
          for (var from : platforms.entrySet()) {
            var current = CheapestPathPerStop.find(
              indexed,
              search.findNearbyStops(
                indexed.toStopId(from.getValue()),
                profile.maxDurations(),
                blocked
              )
            );
            for (var to : platforms.entrySet()) {
              if (to.getKey().equals(from.getKey())) continue;
              var stored = selection.findPath(prefs, from.getValue(), to.getValue());
              var direct = current.get(to.getValue());
              var fresh = direct == null ? null : direct.path();
              if (fresh != null) {
                require(
                  search.accepts(
                    indexed.toStopId(from.getValue()),
                    indexed.toStopId(to.getValue()),
                    search.computePathCriteria(fresh).orElseThrow(),
                    profile.maxDurations()
                  ),
                  "fresh path fails profile duration check"
                );
              }
              boolean same =
                stored == null
                  ? fresh == null
                  : fresh != null && stored.edges().equals(fresh.edges());
              out.println(
                item.id() +
                  "," +
                  from.getKey() +
                  "," +
                  to.getKey() +
                  "," +
                  mask +
                  "," +
                  describe(search, stored, blocked) +
                  "," +
                  describe(search, fresh, blocked) +
                  "," +
                  (same ? 1 : 0)
              );
              ++count;
            }
          }
        }
        System.out.println(item.id() + " checked=" + count);
      }
      require(!out.checkError() && !saved.checkError() && !trace.checkError(), "write failure");
    }
  }
}
