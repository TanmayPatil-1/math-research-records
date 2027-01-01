"""Check GTFS calls and summarize the selection without distributing the schedule."""

from collections import Counter, defaultdict
from itertools import permutations
from zipfile import ZipFile

from project import DATE, STATIONS, WINDOW, require, rows, seconds, station
from query import ORIGIN, ORIGINS


class Schedule:
    def __init__(self, archive):
        with ZipFile(archive) as z:
            self.routes = {r["route_id"]: r for r in rows(z, "routes")}
            self.trips = {r["trip_id"]: r for r in rows(z, "trips")}
            self.stops = {r["stop_id"]: r for r in rows(z, "stops")}
            self.counts = {
                name[:-4]: sum(1 for _ in rows(z, name[:-4]))
                for name in z.namelist()
                if name != "stop_times.txt"
            }
            self.calls = defaultdict(list)
            for row in rows(z, "stop_times"):
                require(
                    row["pickup_type"] == row["drop_off_type"] == "0",
                    "unexpected permission",
                )
                self.calls[row["trip_id"]].append(
                    (
                        int(row["stop_sequence"]),
                        row["stop_id"],
                        seconds(row["arrival_time"]),
                        seconds(row["departure_time"]),
                    )
                )
        self.counts["stop_times"] = sum(map(len, self.calls.values()))
        for calls in self.calls.values():
            calls.sort()
        require(self.calls.keys() == self.trips.keys(), "trip coverage")

    def check_leg(self, trip, board, alight, dep, arr):
        boarded = False
        for _, stop, arrival, departure in self.calls[trip]:
            if boarded and stop == alight and arrival == arr:
                return
            if stop == board and departure == dep:
                boarded = True
        raise ValueError(("check scheduled calls", trip, board, alight, dep, arr))

    def route(self, trip):
        return self.routes[self.trips[trip]["route_id"]]

    def describe(self):
        members = {
            k: station(s)
            for k, s in self.stops.items()
            if s["location_type"] == "0" and station(s)
        }
        require(
            {k for k, s in members.items() if s == STATIONS[ORIGIN]}
            == {ORIGIN + ":" + s for s in ORIGINS},
            "Potsdamer Platz origin coverage",
        )
        unparented = sorted(k for k in members if not self.stops[k]["parent_station"])
        pairs = defaultdict(set)
        morning = set()
        for trip, calls in self.calls.items():
            earlier = set()
            for _, sid, a, d in calls:
                if sid not in members:
                    continue
                if WINDOW[0] <= d and a < WINDOW[1]:
                    morning.add(trip)
                name = members[sid]
                for origin in earlier - {name}:
                    pairs[origin, name].add(trip)
                earlier.add(name)
        names = sorted(set(STATIONS.values()))
        return {
            "service_date": DATE,
            "rows": self.counts,
            "route_type_trip_counts": Counter(
                self.route(t)["route_type"] for t in self.trips
            ),
            "wheelchair_accessible": Counter(
                r["wheelchair_accessible"] for r in self.trips.values()
            ),
            "direction_id": Counter(r["direction_id"] for r in self.trips.values()),
            "member_boarding_stops": Counter(members.values()),
            "member_wheelchair_boarding": Counter(
                self.stops[k]["wheelchair_boarding"] for k in members
            ),
            "unparented_members": unparented,
            "trip_counts_by_station_pair": {
                a + " to " + b: len(pairs[a, b]) for a, b in permutations(names, 2)
            },
            "trips_calling_0800_to_1100": len(morning),
            "pickup_and_drop_off_type_zero": self.counts["stop_times"],
        }
