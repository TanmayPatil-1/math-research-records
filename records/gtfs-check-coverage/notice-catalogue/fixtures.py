"""Tiny, entirely synthetic schedules for observing notices. No network access."""
from pathlib import Path
import csv
import io
import sys
import zipfile

TABLES = {
    "agency": """agency_id,agency_name,agency_url,agency_timezone
A,transit,https://example.org/,America/New_York""",
    "booking_rules": """booking_rule_id,booking_type,phone_number,message
B,0,+1-617-555-0100,call""",
    "calendar": """service_id,monday,tuesday,wednesday,thursday,friday,saturday,sunday,start_date,end_date
S,1,1,1,1,1,1,1,20260101,20270430
X,1,1,1,1,1,1,1,20260405,20260404""",
    "feed_info": """feed_publisher_name,feed_publisher_url,feed_lang,feed_start_date,feed_end_date,feed_version,feed_contact_url
Example,https://example.org/,en,20260201,20260101,1,https://example.org/contact""",
    "routes": """route_id,agency_id,route_short_name,route_long_name,route_type
R,A,r,local,3
R2,unknown,2,Outer,3""",
    "shapes": """shape_id,shape_pt_lat,shape_pt_lon,shape_pt_sequence,shape_dist_traveled
L,42.31,-71.10,1,0
L,42.32,-71.10,2,1
L,42.33,-71.10,3,2
C,42.320001,-71.10,1,0
C,42.320002,-71.10,2,0
D,0,0,1,0
D,89.999,0,2,2""",
    "stops": """stop_id,stop_name,stop_lat,stop_lon,location_type,parent_station,level_id,zone_id
A,first,42.31,-71.10,0,,,Z
B,Second,42.33,-71.10,0,,,Z
C,Third,0,0,0,unknown,unknown,Z
D,Last,89.999,0,0,,,Z""",
    "trips": """route_id,service_id,trip_id,trip_headsign,shape_id
R,S,T,downtown,L
unknown,S,T2,Library,unknown""",
    "stop_times": """trip_id,stop_id,stop_sequence,arrival_time,departure_time,shape_dist_traveled,pickup_type,drop_off_type,start_pickup_drop_off_window,end_pickup_drop_off_window,pickup_booking_rule_id,drop_off_booking_rule_id,location_group_id
T,A,1,08:00:00,08:00:00,0,0,0,,,,,
T,B,2,08:30:00,08:30:00,1,0,0,,,,,
T2,unknown,1,09:11:00,09:00:00,,0,0,,,unknown,unknown,
T2,,2,,,,2,1,09:30:00,10:00:00,,,unknown
unknown,A,1,09:30:00,09:30:00,,0,0,,,,,""",
    "frequencies": """trip_id,start_time,end_time,headway_secs
unknown,10:00:00,09:00:00,300
unknown,11:00:00,11:00:00,600""",
    "timeframes": """timeframe_group_id,start_time,end_time,service_id
P,10:00:00,09:00:00,S
Q,10:00:00,10:00:00,S""",
    "transfers": """from_stop_id,to_stop_id,from_route_id,to_route_id,from_trip_id,to_trip_id,transfer_type
unknown,unknown,unknown,unknown,unknown,unknown,0
A,B,,,,,4""",
    "pathways": """pathway_id,from_stop_id,to_stop_id,pathway_mode,is_bidirectional,signposted_as
P,unknown,unknown,1,1,outside""",
    "levels": """level_id,level_index,level_name
L,0,ground""",
    "location_groups": """location_group_id,location_group_name
G,city""",
    "location_group_stops": """location_group_id,stop_id
G,A""",
    "attributions": """attribution_id,agency_id,route_id,trip_id,organization_name,is_producer
A,unknown,unknown,unknown,Example,1""",
    "areas": """area_id,area_name
A,South""",
    "stop_areas": """area_id,stop_id
unknown,unknown""",
    "networks": """network_id,network_name
N,network""",
    "route_networks": """network_id,route_id
unknown,unknown""",
    "fare_media": """fare_media_id,fare_media_name,fare_media_type
M,Cash,0""",
    "rider_categories": """rider_category_id,rider_category_name,is_default_fare_category
D,Adult,1""",
    "fare_products": """fare_product_id,amount,currency,fare_media_id,rider_category_id
P,1.234,USD,unknown,unknown""",
    "fare_leg_rules": """leg_group_id,from_area_id,to_area_id,from_timeframe_group_id,to_timeframe_group_id,fare_product_id
L,unknown,unknown,unknown,unknown,unknown""",
    "fare_transfer_rules": """from_leg_group_id,to_leg_group_id,fare_transfer_type,fare_product_id
unknown,unknown,0,unknown""",
    "fare_leg_join_rules": """from_network_id,to_network_id,from_stop_id,to_stop_id
N,N,unknown,unknown""",
    "fare_attributes": """fare_id,price,currency_type,payment_method,transfers,agency_id
F,1.00,USD,0,0,unknown""",
    "fare_rules": """fare_id,route_id,origin_id,destination_id,contains_id
unknown,unknown,unknown,unknown,unknown""",
}

# Two deliberately dangling references use the same public code. Only the agency
# lookup should disappear after corrupting the agency URL. The third
# case drops the optional agency_id column while keeping a readable agency.
SMALL = {
    "agency": """agency_id,agency_name,agency_url,agency_timezone
A,Example,https://example.org/,America/New_York""",
    "calendar": TABLES["calendar"].rsplit("\n", 1)[0],
    "routes": """route_id,agency_id,route_short_name,route_type
R,missingAgency,7,3""",
    "trips": """route_id,service_id,trip_id
missingRoute,S,T""",
    "stops": """stop_id,stop_name,stop_lat,stop_lon
A,First,42.31,-71.10
B,Second,42.33,-71.10""",
    "stop_times": """trip_id,stop_id,stop_sequence,arrival_time,departure_time
T,A,1,08:00:00,08:00:00
T,B,2,08:30:00,08:30:00""",
}

def create(tables, output):
    with zipfile.ZipFile(output, "w") as z:
        for name, text in sorted(tables.items()):
            if name.endswith(".geojson"):
                filename = name
            else:
                filename = name + ".txt"
                rows = list(csv.reader(io.StringIO(text)))
                if any(len(row) != len(rows[0]) for row in rows):
                    raise ValueError(name)
            info = zipfile.ZipInfo(filename, (2026, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, text + "\n")

def build(path):
    path.mkdir(parents=True, exist_ok=True)
    create(TABLES, path / "all.zip")

    create(SMALL, path / "baseline.zip")
    broken = dict(SMALL, agency=SMALL["agency"].replace("https://example.org/", "example.org"))
    create(broken, path / "parse_error.zip")
    absent = dict(SMALL, routes=SMALL["routes"].replace("agency_id,", "").replace("missingAgency,", ""))
    create(absent, path / "absent.zip")


if __name__ == "__main__":
    build(Path(sys.argv[1]))
