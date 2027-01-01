import java.nio.file.Files;
import java.nio.file.Path;
import java.time.Instant;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import org.opentripplanner.routing.api.request.RouteRequest;
import org.opentripplanner.routing.graph.SerializedGraphObject;
import org.opentripplanner.street.model.StreetMode;
import org.opentripplanner.street.model.edge.Edge;
import org.opentripplanner.street.model.edge.ElevatorAlightEdge;
import org.opentripplanner.street.model.edge.ElevatorBoardEdge;
import org.opentripplanner.street.model.edge.ElevatorHopEdge;
import org.opentripplanner.street.model.edge.PathwayEdge;
import org.opentripplanner.street.model.vertex.StationElementVertex;
import org.opentripplanner.street.model.vertex.Vertex;
import org.opentripplanner.street.search.request.StreetSearchRequest;
import org.opentripplanner.street.search.state.State;

/** Read this run's saved graphs and traverse individual directed links in isolation. */
final class GraphProbe {
  static final StreetSearchRequest REQUEST = StreetSearchRequest.of()
    .withMode(StreetMode.WALK)
    .withStartTime(Instant.parse("2026-12-31T14:02:00Z"))
    .withWheelchairEnabled(true)
    .withWalk(w -> w.withSpeed(RouteRequest.defaultValue().preferences().walk().speed()))
    .build();

  private static void require(boolean condition, String message) {
    if (!condition) throw new IllegalStateException(message);
  }

  private static String id(Vertex vertex) {
    return ((StationElementVertex) vertex).getId().getId();
  }

  private static State traverse(State current, Edge edge) {
    require(edge.getFromVertex() == current.getVertex(), "disconnected start");
    var next = edge.traverse(current);
    require(next.length == 1 && next[0].getVertex() == edge.getToVertex(), "traversal");
    return next[0];
  }

  private static String level(SerializedGraphObject data, Edge edge) {
    return data.streetDetailsRepository.findHorizontalEdgeLevelInfo(edge)
      .map(info -> info.level() + "\t" + info.name()).orElse("\t");
  }

  private static String pathway(Vertex station, Vertex onboard) {
    String label = onboard.getLabelString();
    String prefix = "elevator/" + station.getLabelString() + "_";
    require(label.startsWith(prefix), "unrecognized elevator label " + label);
    String scoped = label.substring(prefix.length());
    return scoped.substring(scoped.indexOf(':') + 1);
  }

  private static void inspect(Path graphPath, String graphName, List<String> rows) {
    var data = SerializedGraphObject.load(graphPath.toFile());
    var board = new HashMap<Vertex, Edge>();
    var alight = new HashMap<Vertex, Edge>();
    var lifts = new ArrayList<ElevatorHopEdge>();
    for (var edge : data.graph.listEdges()) {
      if (edge instanceof ElevatorBoardEdge) {
        require(board.put(edge.getToVertex(), edge) == null, "duplicate board");
      } else if (edge instanceof ElevatorAlightEdge) {
        require(alight.put(edge.getFromVertex(), edge) == null, "duplicate alight");
      } else if (edge instanceof ElevatorHopEdge hop) {
        lifts.add(hop);
      } else if (edge instanceof PathwayEdge link && link.getSteps() != 0) {
        var state = traverse(new State(link.getFromVertex(), REQUEST), link);
        rows.add(String.join("\t", "stair", graphName,
          id(link.getFromVertex()), id(link.getToVertex()),
          Integer.toString(link.getSteps()), Double.toString(link.getDistanceMeters()),
          Long.toString(state.getElapsedTimeMilliseconds()), Double.toString(state.getWeight())));
      }
    }
    require(lifts.size() == board.size() && lifts.size() == alight.size(), "edge pairing");
    for (var lift : lifts) {
      var entry = board.get(lift.getFromVertex());
      var exit = alight.get(lift.getToVertex());
      var from = entry.getFromVertex();
      var to = exit.getToVertex();
      String key = pathway(from, lift.getFromVertex());
      require(key.equals(pathway(to, lift.getToVertex())), "different pathway IDs");
      var riding = traverse(traverse(new State(from, REQUEST), entry), lift);
      var end = traverse(riding, exit);
      rows.add(String.join("\t", "lift", graphName, key, id(from), id(to),
        Double.toString(lift.getLevels()), level(data, entry), level(data, exit),
        lift.getTravelTime().map(t -> Long.toString(t.toSeconds())).orElse(""),
        Long.toString(end.getElapsedTimeMilliseconds())));
    }
  }

  public static void main(String[] args) throws Exception {
    var rows = new ArrayList<String>();
    for (int i = 1; i < args.length; i++) {
      inspect(Path.of(args[i], "graph.obj"), args[i], rows);
    }
    Collections.sort(rows);
    Files.writeString(Path.of(args[0]), String.join("\n", rows) + "\n");
  }
}
