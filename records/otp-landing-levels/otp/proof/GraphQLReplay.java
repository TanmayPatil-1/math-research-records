import graphql.ExecutionInput;
import graphql.GraphQL;
import graphql.schema.GraphQLList;
import java.io.PrintWriter;
import java.time.ZoneOffset;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import org.opentripplanner.apis.gtfs.SchemaFactory;
import org.opentripplanner.core.model.id.FeedScopedId;
import org.opentripplanner.model.plan.walkstep.WalkStep;
import org.opentripplanner.model.plan.walkstep.verticaltransportation.ElevatorUse;
import org.opentripplanner.routing.algorithm.mapping.StreetLegMapper;
import org.opentripplanner.street.api.path.step.VerticalTransportation;
import org.opentripplanner.street.path.DefaultStreetPath;
import org.opentripplanner.street.service.streetdetails.StreetDetailsService;
import org.opentripplanner.street.service.streetdetails.model.Level;
import org.opentripplanner.transit.model.site.Entrance;
import org.opentripplanner.transit.model.site.RegularStop;
import org.opentripplanner.transit.service.NoopSiteResolver;
import org.opentripplanner.transit.service.SiteRepository;

/**
 * Run the upstream step.feature query in process. Only the root field is added for this test.
 * Its value is the set of actual WalkSteps emitted by OTP's StreetLegMapper for the station paths.
 */
final class GraphQLReplay {

  private record Entry(String key, WalkStep step, VerticalTransportation.Elevator expected) {}

  private static final String QUERY = """
  {
    replaySteps {
      feature {
        __typename
        ... on ElevatorUse {
          from { level name }
          to { level name }
          verticalDirection
        }
      }
    }
  }
  """;
  private static final GraphQL API = createApi();
  private final StreetLegMapper mapper;
  private final List<Entry> entries = new ArrayList<>();

  private static GraphQL createApi() {
    var schema = SchemaFactory.createSchema();
    var fieldType = GraphQLList.list(schema.getObjectType("step"));
    var query = schema
      .getQueryType()
      .transform(q -> q.field(f -> f.name("replaySteps").type(fieldType)));
    return GraphQL.newGraphQL(schema.transform(s -> s.query(query))).build();
  }

  GraphQLReplay(SiteRepository repository, StreetDetailsService details) {
    var resolver = new NoopSiteResolver() {
      @Override
      public RegularStop getStop(FeedScopedId id) {
        return repository.getRegularStop(id);
      }

      @Override
      public Entrance getEntrance(FeedScopedId id) {
        return repository.getEntrance(id);
      }
    };
    mapper = new StreetLegMapper(resolver, ZoneOffset.UTC, details, 0);
  }

  void add(String key, DefaultStreetPath path, List<VerticalTransportation.Elevator> expected) {
    var steps = mapper
      .map(path, List.of(), null)
      .stream()
      .flatMap(leg -> leg.listWalkSteps().stream())
      .filter(step -> step.verticalTransportationUse().orElse(null) instanceof ElevatorUse)
      .toList();
    StationReplay.check(steps.size() == expected.size(), "mapped elevator count " + key);
    for (int i = 0; i < steps.size(); i++) {
      entries.add(new Entry(key + "," + i, steps.get(i), expected.get(i)));
    }
  }

  private static Map<String, Object> level(Level value) {
    return value == null ? null : Map.of("level", value.level(), "name", value.name());
  }

  private static String fields(Object value) {
    if (value == null) return ",\"\"";
    var data = (Map<?, ?>) value;
    return data.get("level") + ",\"" + data.get("name").toString().replace("\"", "\"\"") + "\"";
  }

  void write(PrintWriter out) {
    var rows = new ArrayList<String>();
    for (int start = 0; start < entries.size(); start += 128) {
      var batch = entries.subList(start, Math.min(entries.size(), start + 128));
      var root = Map.of("replaySteps", batch.stream().map(Entry::step).toList());
      var result = API.execute(ExecutionInput.newExecutionInput().query(QUERY).root(root).build());
      StationReplay.check(result.getErrors().isEmpty(), "GraphQL query " + result.getErrors());
      Map<String, List<Map<String, Object>>> data = result.getData();
      var steps = data.get("replaySteps");
      StationReplay.check(steps.size() == batch.size(), "GraphQL batch length");
      for (int i = 0; i < steps.size(); i++) {
        var entry = batch.get(i);
        var source = entry.expected();
        var feature = (Map<?, ?>) steps.get(i).get("feature");
        StationReplay.check(
          feature != null &&
            "ElevatorUse".equals(feature.get("__typename")) &&
            Objects.equals(level(source.from()), feature.get("from")) &&
            Objects.equals(level(source.to()), feature.get("to")) &&
            source.verticalDirection().name().equals(feature.get("verticalDirection")),
          "GraphQL feature mismatch " + entry.key() + " " + feature
        );
        rows.add(
          String.join(
            ",",
            entry.key(),
            feature.get("__typename").toString(),
            feature.get("verticalDirection").toString(),
            fields(feature.get("from")),
            fields(feature.get("to"))
          )
        );
      }
    }
    Collections.sort(rows);
    rows.forEach(out::println);
  }
}
