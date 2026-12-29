"""Check the 11 calls against selected NeTEx XML. Specific to this archive, not a general importer."""
import argparse
import csv
from datetime import date
from hashlib import sha256
import json
from pathlib import Path
import sys
from xml.etree import ElementTree as XML
from zipfile import ZipFile

EV = Path(__file__).resolve().parent / "evidence"
SHARED = "_FTR_shared_data.xml"
LINE = "FTR_L_Helsinki-Kirkkonummi-Siuntio.xml"
DAY = date(2026, 12, 29)
TIMESTAMP = "2026-12-29T05:05:33.173459992"


def require(ok, what):
    if not ok:
        raise ValueError(what)


def nodes(root, tag):
    return root.findall(".//{http://www.netex.org.uk/netex}" + tag)


def index(root, tag):
    entries = nodes(root, tag)
    result = {el.attrib["id"]:el for el in entries}
    require(len(entries) == len(result), "ambiguous " + tag)
    return result


def ref(el, tag):
    item, = nodes(el, tag)
    return item.attrib["ref"]


def seconds(value):
    h, m, s = map(int, value.split(":"))
    return h*3600 + m*60 + s


def verify(full=None):
    meta = json.loads((EV/"sources.json").read_bytes())
    if full:
        require(sha256(full.read_bytes()).hexdigest() == meta["netex"]["sha256"], "unexpected full ZIP")
    with ZipFile(full or EV/"netex.zip") as z:
        parts = []
        for name in [SHARED, LINE]:
            data = z.read(name)
            require(sha256(data).hexdigest() == meta["xml"][name]["sha256"], "changed " + name)
            root = XML.fromstring(data)
            require(root.findtext("{*}PublicationTimestamp") == TIMESTAMP, "unexpected publication")
            parts.append(root)
    shared, line = parts
    points = index(shared,"ScheduledStopPoint")
    platforms = index(shared,"PassengerStopAssignment")
    day_types = index(shared,"DayType")
    periods = index(shared,"OperatingPeriod")
    exceptions = nodes(shared,"DayTypeAssignment")
    journeys = nodes(line,"ServiceJourney")
    patterns = index(line,"JourneyPattern")
    require(DAY.weekday()==1, "expected Tuesday")

    def active(journey):
        key = ref(journey, "DayTypeRef")
        assignments = [d for d in exceptions if ref(d,"DayTypeRef") == key]
        # All four trains have one period per day type and no exception on the target date.
        require(not any(d.findtext("{*}Date")==DAY.isoformat() for d in assignments), "check date override")
        period, = [d for d in assignments if d.find("{*}OperatingPeriodRef") is not None]
        p = periods[ref(period,"OperatingPeriodRef")]
        first = date.fromisoformat(p.findtext("{*}FromDate").split("T")[0])
        last = date.fromisoformat(p.findtext("{*}ToDate").split("T")[0])
        days, = nodes(day_types[key],"DaysOfWeek")
        return first <= DAY <= last and "Tuesday" in days.text.split()

    def quay(key, row):
        point = points[key]
        require(point.findtext("{*}PrivateCode")==row["parent"] and
                point.findtext("{*}Name")==row["name"], "station code or name")
        link, = [p for p in platforms.values() if ref(p,"ScheduledStopPointRef")==key]
        return ref(link,"QuayRef")

    rows = [r for r in json.loads((EV/"observations.json").read_bytes()) if r["result"]=="missing-id"]
    trains = {r["eid"].split("_update_")[0] for r in rows}
    services = {}
    for train in trains:
        journey, = [j for j in journeys if j.findtext("{*}PrivateCode")==train and active(j)]
        require(ref(journey,"LineRef")=="FTR:Line:L", "unexpected line")
        services[train] = journey
    result = set()
    for row in rows:
        train = row["eid"].split("_update_")[0]
        require(row["day"] == DAY.strftime("%Y%m%d") and row["trip"].startswith(train+"_"), "train/date")
        j = services[train]
        pattern = patterns[ref(j,"JourneyPatternRef")]
        calls = index(pattern,"StopPointInJourneyPattern")
        dep, = [t for t in nodes(j,"TimetabledPassingTime") if
                int(calls[ref(t,"StopPointInJourneyPatternRef")].attrib["order"]) == row["seq"]]
        call = calls[ref(dep,"StopPointInJourneyPatternRef")]
        planned = ref(call,"ScheduledStopPointRef")
        require(int(dep.findtext("{*}DepartureDayOffset","0"))==0 and
                seconds(dep.findtext("{*}DepartureTime"))==seconds(row["planned"]), "departure mismatch")
        require(planned == "FTR:ScheduledStopPoint:"+row["scheduled"].replace("_","-"), "scheduled code")
        # The live code supplies a candidate for a second catalogue lookup only.
        alternative = "FTR:ScheduledStopPoint:"+row["sid"].replace("_","-")
        first, second = quay(planned,row), quay(alternative,row)
        require(first!=second, "identical quay references")
        result.add((train, row["seq"], row["name"], row["planned"], row["scheduled"], first, row["sid"], second))
    require(len(rows)==23 and len(services)==4 and len(result)==11, "scope changed")
    require(len({v[6] for v in result})==len({v[7] for v in result})==6, "expected six alternatives")
    return sorted(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", type=Path, help="Optional original FTR-netex.zip with matching digest")
    parser.add_argument("--csv", action="store_true", help="Write the 11 matched calls to stdout")
    args = parser.parse_args()
    result = verify(args.full)
    if args.csv:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(["train","sequence","station","planned_departure","scheduled_gtfs","scheduled_quay",
                         "realtime_gtfs","candidate_quay"])
        writer.writerows(result)
    else:
        print("PASS NeTEx agrees on 11 scheduled visits. All six alternative codes have distinct quay references.")
