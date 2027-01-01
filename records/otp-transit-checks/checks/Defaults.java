import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.time.Instant;
import org.opentripplanner.model.GenericLocation;
import org.opentripplanner.core.model.i18n.NonLocalizedString;
import org.opentripplanner.street.model.StreetMode;
import org.opentripplanner.street.model.edge.PathwayEdge;
import org.opentripplanner.street.model.vertex.SplitterVertex;
import org.opentripplanner.street.search.state.State;
import org.opentripplanner.streetadapter.StreetSearchRequestMapper;
import org.opentripplanner.routing.api.request.preference.AccessibilityPreferences;
import org.opentripplanner.standalone.config.RouterConfig;
import tools.jackson.databind.json.JsonMapper;

/** Exercise the actual router configuration parser, without a network or application server. */
final class Defaults {
  private static void entity(PrintStream out, AccessibilityPreferences preference) {
    out.print("\t" + preference.onlyConsiderAccessible());
    if (preference.onlyConsiderAccessible()) {
      out.print("\t-\t-");
    } else {
      out.print("\t" + preference.unknownCost() + "\t" + preference.inaccessibleCost());
    }
  }

  private static void sample(PrintStream out, String name, RouterConfig router) {
    var pref = router.routingRequestDefaults().preferences().wheelchair();
    out.print(name + "\t" + pref.stairsReluctance() + "\t" + pref.inaccessibleStreetReluctance());
    entity(out, pref.stop());
    entity(out, pref.trip());
    entity(out, pref.elevator());

    // Both builds know this is a staircase. Isolate the effect of the configuration.
    var request = router.routingRequestDefaults().copyOf()
      .withFrom(GenericLocation.fromCoordinate(52.0, 13.0))
      .withTo(GenericLocation.fromCoordinate(52.0, 13.0001))
      .withDateTime(Instant.parse("2026-12-28T09:00:00Z"))
      .withJourney(j -> j.withWheelchair(true))
      .buildRequest();
    var street = StreetSearchRequestMapper.map(request).withMode(StreetMode.WALK).build();
    if (!street.wheelchairEnabled()) {
      throw new IllegalStateException("Expected a wheelchair request");
    }
    var label = new NonLocalizedString("Test stair");
    var a = new SplitterVertex("A", 13.0, 52.0, label);
    var b = new SplitterVertex("B", 13.0001, 52.0, label);
    var step = PathwayEdge.createPathwayEdge(a, b, label, 5, 7, 19, 0, false);
    var states = step.traverse(new State(a, street));
    if (states.length != 1) {
      throw new IllegalStateException("Unexpected traversal");
    }
    out.print("\t" + states[0].getElapsedTimeMilliseconds() + "\t" + states[0].getWeight());
    for (int points = 1; points <= 2; points++) {
      var slope = pref.maxSlope() + points / 100.0;
      var ramp = PathwayEdge.createPathwayEdge(a, b, label, 5, 7, 0, slope, true);
      var traversed = ramp.traverse(new State(a, street));
      if (traversed.length != 1 || traversed[0].getElapsedTimeMilliseconds() != 5000) {
        throw new IllegalStateException("Unexpected slope traversal");
      }
      out.print("\t" + traversed[0].getWeight());
    }
    out.println();
  }

  public static void main(String[] args) throws Exception {
    var mapper = JsonMapper.builder().build();
    try (var out = new PrintStream(Path.of(args[0]).toFile(), StandardCharsets.UTF_8)) {
      out.print("input\tstairsReluctance\tinaccessibleStreetReluctance");
      for (var name : new String[] { "stop", "trip", "elevator" }) {
        out.print("\t" + name + ".strict\t" + name + ".unknown\t" + name + ".inaccessible");
      }
      out.println("\ttimeMs\tweight\tslope1\tslope2");
      sample(out, "default", RouterConfig.DEFAULT);
      for (int i = 1; i < args.length; ++i) {
        var source = Path.of(args[i]);
        var name = source.getFileName().toString();
        var config = new RouterConfig(mapper.readTree(source.toFile()), name, true);
        sample(out, name, config);
      }
      if (out.checkError()) {
        throw new java.io.IOException("Could not write output");
      }
    }
  }
}
