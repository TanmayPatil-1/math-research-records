import java.io.BufferedReader;
import java.io.BufferedWriter;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.Instant;
import java.util.List;
import org.opentripplanner.core.model.i18n.NonLocalizedString;
import org.opentripplanner.core.model.id.FeedScopedId;
import org.opentripplanner.model.plan.walkstep.verticaltransportation.StairsUse;
import org.opentripplanner.model.plan.walkstep.verticaltransportation.VerticalTransportationUseMapper;
import org.opentripplanner.street.api.request.StreetSearchRequest;
import org.opentripplanner.street.geometry.WgsCoordinate;
import org.opentripplanner.street.model.StreetMode;
import org.opentripplanner.street.model.edge.PathwayEdge;
import org.opentripplanner.street.model.vertex.TransitPathwayNodeVertex;
import org.opentripplanner.street.path.step.StatesToStreetStepsMapper;
import org.opentripplanner.street.search.state.State;
import org.opentripplanner.street.service.streetdetails.internal.DefaultStreetDetailsRepository;
import org.opentripplanner.street.service.streetdetails.internal.DefaultStreetDetailsService;
import org.opentripplanner.utils.lang.DoubleUtils;

/** Isolate one GTFS pathway direction at a time. No complete stations or timetables. */
final class IsolatedSteps {

  private static final DefaultStreetDetailsService DETAILS = new DefaultStreetDetailsService(
    new DefaultStreetDetailsRepository()
  );
  private static final StreetSearchRequest WALK = request(false);
  private static final StreetSearchRequest CHAIR = request(true);

  private static StreetSearchRequest request(boolean wheelchair) {
    return StreetSearchRequest.of()
      .withMode(StreetMode.WALK)
      .withStartTime(Instant.EPOCH)
      .withWheelchairEnabled(wheelchair)
      .build();
  }

  private static TransitPathwayNodeVertex node(String feed, String id, WgsCoordinate location) {
    return new TransitPathwayNodeVertex(
      new FeedScopedId(feed, id),
      location,
      new NonLocalizedString(id)
    );
  }

  private static void observe(PathwayEdge edge, StreetSearchRequest request, BufferedWriter out)
    throws IOException {
    var start = new State(edge.getFromVertex(), request);
    var states = edge.traverse(start);
    if (states.length != 1) {
      throw new IllegalStateException("Expected one successful traversal");
    }
    var tip = states[0];
    var steps = new StatesToStreetStepsMapper(
      List.of(start, tip), null, 0, DETAILS
    ).generateSteps();
    if (steps.size() != 1) {
      throw new IllegalStateException("Expected one instruction");
    }
    var step = steps.getFirst();
    if (
      step.distance() != DoubleUtils.roundTo2Decimals(edge.getDistanceMeters()) ||
      step.nameIsDerived() != edge.nameIsDerived()
    ) {
      throw new IllegalStateException("Unexpected distance or name source");
    }
    var feature = VerticalTransportationUseMapper.map(step.verticalTransportation());
    if (
      feature != null &&
      (!(feature instanceof StairsUse) || feature.from() != null || feature.to() != null)
    ) {
      throw new IllegalStateException("Unexpected feature or invented floor");
    }
    out.write("\t" + tip.getElapsedTimeMilliseconds());
    out.write("\t" + Double.toHexString(tip.getWeight()));
    out.write("\t" + step.distance());
    out.write("\t" + step.directionText().toString());
    out.write("\t" + step.relativeDirection().name());
    out.write("\t" + (feature == null ? "-" : feature.verticalDirection().name()));
  }

  private static void run(String row, BufferedWriter out) throws IOException {
    String[] f = row.split("\t", -1);
    if (f.length != 15) {
      throw new IllegalArgumentException("Unexpected input fields");
    }
    var a = new WgsCoordinate(Double.parseDouble(f[5]), Double.parseDouble(f[6]));
    var b = new WgsCoordinate(Double.parseDouble(f[8]), Double.parseDouble(f[9]));
    double length = Double.parseDouble(f[10]);
    boolean stairs = f[3].equals("2");
    var edge = PathwayEdge.createPathwayEdge(
      node(f[0], f[4], a),
      node(f[0], f[7], b),
      NonLocalizedString.ofNullable(f[14].isEmpty() ? null : f[14]),
      Integer.parseInt(f[11]),
      length > 0 ? length : a.distanceTo(b),
      Integer.parseInt(f[12]),
      Double.parseDouble(f[13]),
      !stairs,
      stairs
    );
    out.write(f[0] + "\t" + f[1] + "\t" + f[2]);
    observe(edge, WALK, out);
    observe(edge, CHAIR, out);
    out.write("\n");
  }

  public static void main(String[] args) throws IOException {
    try (
      BufferedReader input = Files.newBufferedReader(Path.of(args[0]));
      BufferedWriter output = Files.newBufferedWriter(Path.of(args[1]))
    ) {
      int i = 0;
      String line;
      while ((line = input.readLine()) != null) {
        try {
          run(line, output);
          ++i;
        } catch (RuntimeException ex) {
          throw new IllegalArgumentException("Invalid record at line " + (i + 1), ex);
        }
      }
      System.out.println(i + " isolated pathways, two profiles");
    }
  }
}
