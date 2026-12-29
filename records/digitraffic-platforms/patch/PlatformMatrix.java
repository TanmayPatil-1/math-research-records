// Additional differential check, separate from the proposed changes. EUPL-1.2.
import static org.mockito.Mockito.mock;
import static org.mockito.Mockito.when;

import java.security.MessageDigest;
import java.util.HexFormat;
import java.time.LocalDate;
import java.time.LocalTime;
import java.time.ZoneOffset;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.TreeSet;

import com.google.transit.realtime.GtfsRealtime.FeedMessage;
import com.google.transit.realtime.GtfsRealtime.TripUpdate.StopTimeUpdate;
import fi.livi.rata.avoindata.common.dao.gtfs.GTFSTripRepository;
import fi.livi.rata.avoindata.common.domain.common.TrainId;
import fi.livi.rata.avoindata.common.domain.gtfs.GTFSTrain;
import fi.livi.rata.avoindata.common.domain.gtfs.GTFSTrip;
import fi.livi.rata.avoindata.updater.service.gtfs.GTFSTrainBuilder;
import fi.livi.rata.avoindata.updater.service.gtfs.realtime.FeedMessageService;

/** Check three-stop trips after an actual protobuf round trip.
 * Compare each case with an ordinary trip having identical timing inputs.
 * This does not assert the correctness of the underlying delay algorithm.
 */
public final class PlatformMatrix {
    private enum Platform { ORDINARY, CHANGED, UNKNOWN }
    private enum Middle { BOTH, ARRIVAL, DEPARTURE, SKIPPED, NO_TIMES }
    private static final LocalDate DATE = LocalDate.now(ZoneOffset.UTC).plusDays(1);
    private static final String[] NAMES = {"A", "B", "C"};
    private static final int[] DELAYS = {-1, 0, 2};
    private static final FeedMessageService SERVICE = service();

    private static FeedMessageService service() {
        final GTFSTripRepository trips = mock(GTFSTripRepository.class);
        when(trips.findAll()).thenReturn(List.of(new GTFSTrip(1L, DATE, DATE, "trip", "route", 2L)));
        return new FeedMessageService(trips);
    }

    private static Map<Integer, StopTimeUpdate> evaluate(int x, int y, int z, Middle profile, Platform[] flags) throws Exception {
        final GTFSTrain t = new GTFSTrainBuilder(new TrainId(1, DATE), LocalTime.NOON)
                .departure("A", 0).rowActualTime(x)
                .arrival("B", 10).rowActualTime(y)
                .departure("B", 11).rowActualTime(y)
                .arrival("C", 20).rowActualTime(z)
                .build();
        if (profile == Middle.ARRIVAL || profile == Middle.NO_TIMES) t.timeTableRows.get(2).actualTime = null;
        if (profile == Middle.DEPARTURE || profile == Middle.NO_TIMES) t.timeTableRows.get(1).actualTime = null;
        if (profile == Middle.SKIPPED) t.timeTableRows.get(2).cancelled = true;
        final int[] stop = {0,1,1,2};
        for (int i=0; i<4; i++) {
            var row = t.timeTableRows.get(i);
            row.commercialTrack = "2";
            if (flags[stop[i]] == Platform.CHANGED) row.commercialTrackChanged = row.scheduledTime.minusMinutes(4);
            row.unknownTrack = flags[stop[i]] == Platform.UNKNOWN;
        }
        byte[] bytes = SERVICE.createTripUpdateFeedMessage(List.of(t)).toByteArray();
        FeedMessage output = FeedMessage.parseFrom(bytes);
        if (output.getEntityCount()!=1) throw new AssertionError("missing or multiple entities");
        Map<Integer,StopTimeUpdate> rows = new TreeMap<>();
        int last=0;
        for (StopTimeUpdate s : output.getEntity(0).getTripUpdate().getStopTimeUpdateList()) {
            if (s.getStopSequence()<=last || s.getStopSequence()>3) throw new AssertionError("bad visit order");
            last=s.getStopSequence();
            rows.put(last,s);
        }
        return rows;
    }

    private static StopTimeUpdate timing(StopTimeUpdate u) {
        return u.toBuilder().clearStopId().clearStopTimeProperties().build();
    }

    public static void main(String[] args) throws Exception {
        MessageDigest reference = MessageDigest.getInstance("SHA-256");
        int cases=0, failures=0, early=0, lost=0, shifted=0, controls=0;
        final Platform[] plain = {Platform.ORDINARY, Platform.ORDINARY, Platform.ORDINARY};
        for (int x: DELAYS) for (int y: DELAYS) for (int z: DELAYS) for (Middle profile: Middle.values()) {
            var base = evaluate(x,y,z,profile,plain);
            reference.update((byte)base.size());
            for (var stop : base.values()) {
                byte[] bytes=stop.toByteArray();
                if (bytes.length>255) throw new AssertionError("control row too long");
                reference.update((byte)bytes.length);
                reference.update(bytes);
            }
            for (Platform a:Platform.values()) for (Platform b:Platform.values()) for (Platform c:Platform.values()) {
                cases++;
                Platform[] flags = {a,b,c};
                var observations = evaluate(x,y,z,profile,flags);
                var expected = new TreeSet<>(base.keySet());
                if (b!=Platform.ORDINARY && profile!=Middle.NO_TIMES) expected.add(2);
                if (c!=Platform.ORDINARY) expected.add(3);
                boolean wrong = !observations.keySet().equals(expected);
                boolean lostAssignment = expected.stream().anyMatch(seq -> !observations.containsKey(seq) &&
                        flags[seq-1]!=Platform.ORDINARY);
                if (lostAssignment) lost++;
                if (x<0 && a!=Platform.ORDINARY && !observations.get(1).getStopTimeProperties().hasAssignedStopId()) early++;
                boolean timingChange = base.entrySet().stream().anyMatch(e -> !observations.containsKey(e.getKey())
                        || !timing(e.getValue()).equals(timing(observations.get(e.getKey()))));
                if (timingChange) shifted++;
                for (var e: observations.entrySet()) {
                    var row=e.getValue();
                    int i=e.getKey()-1;
                    if (flags[i]==Platform.ORDINARY) {
                        wrong |= row.hasStopTimeProperties() || !row.getStopId().equals(NAMES[i]+"_2");
                    } else {
                        String target=NAMES[i]+(flags[i]==Platform.UNKNOWN ? "_0" : "_2");
                        wrong |= row.hasStopId() || !target.equals(row.getStopTimeProperties().getAssignedStopId());
                    }
                    if (!base.containsKey(e.getKey())) {
                        boolean arr = i==2 || profile!=Middle.DEPARTURE;
                        boolean dep = i==1 && profile!=Middle.ARRIVAL;
                        int delay = (i==2 ? z : y)*60;
                        wrong |= arr!=row.hasArrival() || dep!=row.hasDeparture();
                        wrong |= arr && row.getArrival().getDelay()!=delay;
                        wrong |= dep && row.getDeparture().getDelay()!=delay;
                    }
                }
                if (a==Platform.ORDINARY && b==Platform.ORDINARY && c==Platform.ORDINARY) controls++;
                if (wrong || timingChange) failures++;
            }
        }
        System.out.println("ordinary_sha256=" + HexFormat.of().formatHex(reference.digest()));
        System.out.printf("cases=%d controls=%d failed_cases=%d early_loss=%d missing_update=%d changed_base_timing=%d%n",
                cases,controls,failures,early,lost,shifted);
        if(cases!=3645 || controls!=135 || failures!=0) throw new AssertionError("Platform matrix failed");
    }
}
