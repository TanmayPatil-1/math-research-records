"""Read the small tables offline and verify passenger-level invariants."""

import csv
import json
from collections import Counter, defaultdict

from engine import POLICIES
from project import require, seconds
from query import DEST, ORIGIN, ORIGINS, STATES, requests
from records import COLUMNS, Leg, Response

NONE = "NO_TRANSIT_CONNECTION"
WINDOW = "NO_TRANSIT_CONNECTION_IN_SEARCH_WINDOW"
PLATFORM = "platform.chair.standard"
PARENT = "parent.chair.standard"
MEMBERS = {
    ORIGIN: {ORIGIN + ":" + x for x in ORIGINS if x not in {":1", ":3", ":4", ":5"}},
    DEST: {DEST + ":1:50", DEST + ":1:51"},
}


def read(folder, name):
    with (folder / name).open(encoding="utf-8", newline="") as f:
        yield from csv.DictReader(f, strict=True)


def endpoint(var, actual):
    key = var["location"]["stopLocation"]["stopLocationId"].removeprefix("1:")
    return actual in MEMBERS.get(key, {key})


def load(folder):
    legs = defaultdict(list)
    for row in read(folder, "legs.csv"):
        key = row.pop("journey")
        require(int(row.pop("leg")) == len(legs[key]) + 1, "leg order")
        item = Leg(**row)
        require(
            seconds(item.arrive) - seconds(item.depart) == int(item.duration),
            "leg time",
        )
        if legs[key]:
            prev = legs[key][-1]
            require(
                prev.destination == item.origin
                and seconds(prev.arrive) <= seconds(item.depart),
                "continuity",
            )
        legs[key].append(item)
    responses = {}
    used = set()
    for row in read(folder, "responses.csv"):
        ids = row["journeys"].split()
        used.update(ids)
        require(all(i in legs for i in ids), "unknown journey")
        error = row["error"]
        require(
            error in ("", NONE, WINDOW) and bool(ids) != bool(error), "routing outcome"
        )
        responses[row["response"]] = Response(
            row["window_used"], error, tuple(tuple(legs[i]) for i in ids)
        )
    require(used == legs.keys(), "unreferenced journey")
    matrix = {}
    references = set()
    for row in read(folder, "matrix.csv"):
        key = (row.pop("state"), row.pop("request"))
        require(key not in matrix and tuple(row) == COLUMNS, "matrix row")
        references.update(row.values())
        matrix[key] = {col: responses[code] for col, code in row.items()}
    require(references == responses.keys(), "unreferenced response")
    return matrix


def check_all(matrix):
    expected = [(state, key) for state, _ in STATES for key, _, _ in requests()]
    require(list(matrix) == expected and len(expected) == 245, "matrix coverage")
    for state, closed in STATES:
        forbidden = {"F.PA" + digit for digit in closed}
        for request, _, variables in requests():
            row = matrix[state, request]
            if state == "reopen":
                require(row == matrix["open", request], "failed restoration")
            for col, result in row.items():
                policy, variant = col.split("_")
                if state in ("open", "four"):
                    require(
                        result == row[policy + "_before"], "unexpected early difference"
                    )
                if request.endswith(".direct"):
                    require(result.error == NONE, "direct result")
                if not variables["wheelchair"]:
                    require(
                        result == row["cost_" + variant],
                        "regular routing changed by wheelchair policy",
                    )
                elif policy == "strict":
                    require(result.error == NONE, "strict wheelchair result")
                for legs in result.journeys:
                    require(
                        endpoint(variables["origin"], legs[0].origin), "wrong origin"
                    )
                    require(
                        endpoint(variables["destination"], legs[-1].destination),
                        "wrong destination",
                    )
                    if request.endswith(".one"):
                        require(
                            sum(bool(leg.trip) for leg in legs) <= 2, "extra transfer"
                        )
                    for leg in legs:
                        features = set(leg.features.split("|"))
                        require(not forbidden & features, "closed lift reported")
                        if variables["wheelchair"]:
                            require(
                                not {"StairsUse", "EscalatorUse"} & features,
                                "wheelchair features",
                            )
                            if leg.trip and policy == "cost":
                                require(
                                    leg.wheelchair_accessible == "1",
                                    "unknown trip under stop costs",
                                )


def comparison(matrix):
    """Compare the earliest arrival among the returned itineraries for each paired query."""
    counts = Counter()
    omitted = Counter()

    def earliest(result):
        return min(seconds(legs[-1].arrive) for legs in result.journeys)

    for (_, key), row in matrix.items():
        for policy in POLICIES:
            before = row[policy + "_before"]
            after = row[policy + "_after"]
            if before == after:
                counts["identical"] += 1
                continue
            require(after.journeys, "lost all itineraries or changed an error")
            if not before.journeys:
                counts["gained"] += 1
                continue
            require(
                earliest(after) < earliest(before),
                "changed list without an earlier arrival",
            )
            counts["earlier"] += 1
            if set(before.journeys) - set(after.journeys):
                omitted[key.split(".")[1]] += 1
    require(
        counts == {"identical": 647, "gained": 29, "earlier": 59}, "paired outcomes"
    )
    require(
        omitted == {"regular": 30, "chair": 1}, "prior alternatives no longer shown"
    )
    auto = matrix["pair", "parent.chair.automatic"]
    previous = set(auto["permissive_before"].journeys)
    missing = previous - set(auto["permissive_after"].journeys)
    extended = matrix["pair", "parent.chair.extended"]["permissive_after"]
    require(
        len(missing) == 1
        and next(iter(missing))[0].trip == "315140133"
        and missing <= set(extended.journeys),
        "RB10 appears with the extended request",
    )
    return counts


def verify(folder, verbose=True):
    facts = json.loads((folder / "scope.json").read_bytes())
    require(
        facts["rows"]["trips"] == 5747 and facts["rows"]["stop_times"] == 151494,
        "schedule scope",
    )
    require(facts["member_wheelchair_boarding"] == {"0": 39}, "stop flags")
    for direction in ("Potsdamer Platz to Bellevue", "Bellevue to Potsdamer Platz"):
        require(facts["trip_counts_by_station_pair"][direction] == 0, "direct schedule")
    m = load(folder)
    check_all(m)
    summary = comparison(m)

    def result(state, request=PLATFORM, column="cost_after"):
        return m[state, request][column]

    def target(state, request=PLATFORM):
        legs = result(state, request).journeys[0]
        require(legs[0].trip == "315044776" and legs[0].arrive == "09:17:00", "RE3")
        require(
            legs[1].origin == "de:11000:900003200:3:55"
            and legs[1].destination == "de:11000:900003201:3:55",
            "platforms 6 and 16",
        )
        return legs

    for state, duration, features, trip, at in (
        ("open", "235", "F.PA4", "314861883", "09:26:48"),
        ("four", "455", "F.PA5|F.PA1", "314875766", "09:29:18"),
        ("pair", "498", "F.PA6|F.PA1", "314923237", "09:31:48"),
    ):
        _, walk, last = target(state)
        require(
            (walk.duration, walk.features, last.trip, last.arrive)
            == (duration, features, trip, at),
            state,
        )
        require(result(state) == result(state, PARENT), "parent vs platform")
    for case in ("platform", "parent"):
        for kind in ("standard", "extended", "automatic"):
            key = f"{case}.chair.{kind}"
            require(result("pair", key, "cost_before").error == WINDOW, "original pair")
            require(
                result("pair", key).journeys == result("pair").journeys,
                "recovered pair",
            )
        one = f"{case}.chair.one"
        error = NONE if case == "platform" else WINDOW
        require(
            result("pair", one, "cost_before").error == error, "bounded original pair"
        )
        require(result("pair", one) == result("pair"), "bounded recovered pair")
        for column in ("cost_before", "cost_after"):
            require(result("triple", one, column).error == error, "bounded triple")
    for column, want in (("cost_before", {12}), ("cost_after", {3, 12})):
        offers = {
            i
            for i in range(1, len(ORIGINS) + 1)
            if result("pair", f"origin-{i:02}.chair.one", column).journeys
        }
        require(offers == want, "individual origin alternatives")
        bus = result("pair", "bus-origin.chair.standard", column)
        require(bus == result("pair", "origin-12.chair.one", column), "M41 origin")
        require(
            bus.journeys[0][1].duration == "576"
            and bus.journeys[0][1].features == "F.A 10|F.PA1",
            "M41 transfer",
        )
    require(
        result("pair", "reverse.chair.standard")
        == result("open", "reverse.chair.standard"),
        "reverse control",
    )
    walk = target("pair")[1]
    early = target("pair", "platform.chair.slack114")[2]
    require(
        early.trip == "314875766"
        and seconds(early.depart) - seconds(walk.arrive) == 114,
        "S7 boundary",
    )
    for slack in (115, 120):
        require(
            result("pair", f"platform.chair.slack{slack}") == result("pair"),
            "slack control",
        )
    for key, column, trip in (
        ("bus-origin.chair.standard", "cost_before", "314679889"),
        (PARENT, "permissive_before", "315035536"),
        ("parent.regular.standard", "cost_before", "315035536"),
    ):
        legs = result("pair", key, column).journeys[0]
        require(
            legs[0].trip == trip
            and legs[-1].trip == "314854048"
            and legs[-1].arrive == "09:36:48",
            "alternative",
        )
    require(
        result("pair", PARENT, "permissive_after").journeys[1:]
        == result("pair", PARENT, "permissive_before").journeys,
        "FEX retained",
    )
    require(result("pair", PLATFORM, "permissive_before").error == WINDOW, "FEX origin")
    require(
        result("pair", PARENT, "permissive_before").journeys[0][0].wheelchair_accessible
        == "0",
        "FEX flag",
    )
    require(
        result("pair", PARENT, "permissive_after").journeys[0]
        == result("pair").journeys[0],
        "earlier RE3",
    )
    require(
        result("pair", "parent.regular.standard").journeys[0][-1].arrive == "09:26:48",
        "regular control",
    )
    require(
        result("triple") == result("triple", PLATFORM, "cost_before"), "triple detour"
    )
    detour = result("triple").journeys[0]
    require(
        detour[0].destination == "de:12073:900340055:1:50"
        and detour[-1].arrive == "12:41:48",
        "Seehausen",
    )
    if verbose:
        print(
            f"Verified {len(m) * len(COLUMNS):,} recorded responses across the six configurations."
        )
        print(
            f"Paired queries    {summary['identical']} unchanged, {summary['gained']} gained routes, {summary['earlier']} earlier arrivals."
        )
        print("31 answer lists omitted at least one previous option.")
        print(
            "Wheelchair, unknown stops allowed, platform to platform, 20-minute departure window"
        )
        print("F.PA4 + F.PA5 unavailable")
        print("Before   ", result("pair", PLATFORM, "cost_before").error)
        print(
            "After    RE3 09:15 -> 09:17, 498 s via F.PA6 + F.PA1, S9 09:29:42 -> 09:31:48"
        )
        print("Bus stop M41 -> S5 arrives 09:36:48 on both builds")
        print(
            "Default stop policy gives no wheelchair connection even with all lifts open."
        )
        print(
            "Synthetic status changes on a clipped map. Unsuitable for travel advice."
        )
