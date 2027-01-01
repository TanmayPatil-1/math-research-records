import org.junit.Test;

public class ProbeTest {
  @Test
  public void processorSchemaRuns() {
    if (Boolean.getBoolean("failProbe")) {
      org.junit.Assert.fail("LOCAL_AGGREGATE_SENTINEL");
    }
  }
}
