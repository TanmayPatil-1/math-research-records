import com.google.common.collect.ArrayListMultimap;
import java.util.List;
import java.util.Map;
import org.mobilitydata.gtfsvalidator.reportsummary.SkippedNoticeCodes;
import org.mobilitydata.gtfsvalidator.table.GtfsFeedLoader.SkippedValidatorReason;
import org.mobilitydata.gtfsvalidator.validator.ClassGraphDiscovery;

/** Ask the patched production class for every default validator's notice codes. */
public final class MapCheck {
  public static void main(String[] args) {
    List<Class<?>> validators = ClassGraphDiscovery.discoverValidatorsInDefaultPackage();
    Map<String, List<String>> first = null;
    for (SkippedValidatorReason why : SkippedValidatorReason.values()) {
      var input = ArrayListMultimap.<SkippedValidatorReason, Class<?>>create();
      input.putAll(why, validators);
      var actual = SkippedNoticeCodes.forParsingErrors(input);
      if (why == SkippedValidatorReason.VALIDATORS_NO_NEED_TO_RUN) {
        if (!actual.isEmpty()) throw new AssertionError("Inapplicable checks leaked");
        continue;
      }
      if (actual.size() != validators.size()) throw new AssertionError("Missing " + why);
      if (first != null && !first.equals(actual)) throw new AssertionError("Different " + why);
      first = actual;
    }
    if (first == null || first.isEmpty()) throw new AssertionError("No active validators");
    System.out.println("validator\tcode");
    first.forEach((validator, codes) -> {
      if (codes.isEmpty()) throw new AssertionError(validator);
      for (String code : codes) System.out.println(validator + "\t" + code);
    });
  }
}

