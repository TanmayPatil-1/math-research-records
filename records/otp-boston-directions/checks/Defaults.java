import org.opentripplanner.routing.api.request.RouteRequest;
import org.opentripplanner.transit.model.basic.TransitMode;

/** Read the unmodified JAR's request defaults independently of the itinerary output. */
class Defaults {
  public static void main(String[] args) {
    var prefs = RouteRequest.defaultValue().preferences();
    var transit = prefs.transit();
    var elevator = prefs.street().elevator();
    var mode = TransitMode.SUBWAY;
    System.out.println("subway_board_slack_s=" + transit.boardSlack().valueOf(mode).toSeconds());
    System.out.println("subway_alight_slack_s=" + transit.alightSlack().valueOf(mode).toSeconds());
    System.out.println("transfer_slack_s=" + prefs.transfer().slack().toSeconds());
    System.out.println("elevator_board_slack_s=" + elevator.boardSlack().toSeconds());
    System.out.println("elevator_hop_s=" + elevator.hopTime().toSeconds());
    System.out.println("walk_speed_mps=" + prefs.walk().speed());
    System.out.println("wheelchair_stairs_reluctance=" + prefs.wheelchair().stairsReluctance());
    var edgeRequest = GraphProbe.REQUEST;
    System.out.println("probe_walk_speed_mps=" + edgeRequest.walk().speed());
    System.out.println("probe_walk_reluctance=" + edgeRequest.walk().reluctance());
    System.out.println("probe_inaccessible_reluctance=" + edgeRequest.wheelchair().inaccessibleStreetReluctance());
    System.out.println("probe_stairs_reluctance=" + edgeRequest.wheelchair().stairsReluctance());
    System.out.println("probe_elevator_board_slack_s=" + edgeRequest.elevator().boardSlack().toSeconds());
    System.out.println("probe_elevator_hop_s=" + edgeRequest.elevator().hopTime().toSeconds());
  }
}
