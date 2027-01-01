import com.google.gson.Gson;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.LocalDate;
import java.util.*;
import org.mobilitydata.gtfsvalidator.input.CountryCode;
import org.mobilitydata.gtfsvalidator.input.DateForValidation;
import org.mobilitydata.gtfsvalidator.input.GtfsInput;
import org.mobilitydata.gtfsvalidator.notice.NoticeContainer;
import org.mobilitydata.gtfsvalidator.table.GtfsFeedLoader;
import org.mobilitydata.gtfsvalidator.util.ServiceIntervalCache;
import org.mobilitydata.gtfsvalidator.validator.ClassGraphDiscovery;
import org.mobilitydata.gtfsvalidator.validator.DefaultValidatorProvider;
import org.mobilitydata.gtfsvalidator.validator.ValidationContext;
import org.mobilitydata.gtfsvalidator.validator.ValidatorLoader;

/** Observe the loader's actual multimap and the notices produced by all built-in validators. */
public final class ObserveCoverage {
  public static void main(String[] args) throws Exception {
    var tables = ClassGraphDiscovery.discoverTables();
    var validators = ClassGraphDiscovery.discoverValidatorsInDefaultPackage();
    if (validators.size() != 156)
      throw new IllegalStateException("Unexpected validator count " + validators.size());
    var registry = ValidatorLoader.createForClasses(validators);
    var outputs = new TreeMap<String, Object>();
    int threads = Integer.parseInt(args[1]);
    for (int i = 2; i < args.length; i++) {
      Path path = Path.of(args[i]);
      var context =
          ValidationContext.builder()
              .setCountryCode(CountryCode.forStringOrUnknown("US"))
              .setDateForValidation(new DateForValidation(LocalDate.of(2026, 12, 31)))
              .set(ServiceIntervalCache.class, new ServiceIntervalCache())
              .build();
      var loader = new GtfsFeedLoader(tables);
      loader.setNumThreads(threads);
      var notices = new NoticeContainer();
      try (var input = GtfsInput.createFromPath(path, notices)) {
        var feed =
            loader.loadAndValidate(input, new DefaultValidatorProvider(context, registry), notices);
        if (!notices.getSystemErrors().isEmpty())
          throw new IllegalStateException(notices.exportSystemErrors().toString());
        var status = new TreeMap<String, String>();
        for (String name : input.getFilenames())
          status.put(name, feed.getTableForFilename(name).orElseThrow().getTableStatus().name());
        var skipped = new TreeMap<String, List<String>>();
        loader
            .getSkippedValidators()
            .forEach(
                (reason, validator) ->
                    skipped
                        .computeIfAbsent(reason.name(), r -> new ArrayList<>())
                        .add(validator.getSimpleName()));
        skipped.values().forEach(Collections::sort);
        var record = new TreeMap<String, Object>();
        record.put("status", status);
        record.put("notices", notices.exportValidationNotices().getAsJsonArray("notices"));
        record.put("skipped", skipped);
        // The same probe runs against the baseline, which has no partial accessor.
        var partial = new ArrayList<String>();
        try {
          var accessor = GtfsFeedLoader.class.getMethod("getPartiallyRunValidators");
          for (Object type : (Set<?>) accessor.invoke(loader)) {
            partial.add(((Class<?>) type).getSimpleName());
          }
          Collections.sort(partial);
          record.put("partial", partial);
        } catch (NoSuchMethodException expectedOnBaseline) {
          record.put("partialAccessorUnavailable", true);
        }
        outputs.put(path.getFileName().toString(), record);
      }
    }
    Files.writeString(Path.of(args[0]), new Gson().toJson(outputs) + "\n");
  }
}
