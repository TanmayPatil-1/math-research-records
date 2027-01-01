"""Find one directed chain of mapped station links avoiding all stairs and escalators.
This checks link connectivity only. It cannot confirm that a route is usable.
"""

import argparse
from collections import defaultdict, deque
import json
from pathlib import Path
import sys
from typing import NamedTuple
from zipfile import BadZipFile, ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from station_review import ReviewError, _members, _rows, review  # noqa: E402


class Link(NamedTuple):
    record: int
    pathway_id: str
    from_stop_id: str
    to_stop_id: str
    pathway_mode: str


class Network:
    """Compute distances backwards, then break shortest-path ties in file order."""

    def __init__(self, path):
        report = review(path)
        self.stairs = {
            row["record"]: row
            for row in report["findings"]
            if row["rule"] == "STAIR_COUNT"
        }
        self.outgoing = defaultdict(list)
        self.incoming = defaultdict(list)
        self.reversible = set()
        self.complete = True
        try:
            with ZipFile(path) as archive:
                members = _members(archive)
                self.stops = {
                    row["stop_id"] for _, row in _rows(archive, members["stops.txt"])
                }
                for n, row in _rows(archive, members.get("pathways.txt")):
                    direction = row.get("is_bidirectional")
                    if direction not in ("0", "1"):
                        self.complete = False
                    mode = row["pathway_mode"]
                    if mode in ("2", "4"):
                        if n in self.stairs and direction == "1":
                            self.reversible.add(n)
                        continue
                    a = row["from_stop_id"]
                    b = row["to_stop_id"]
                    self._add(Link(n, row["pathway_id"], a, b, mode))
                    if direction == "1":
                        self._add(Link(n, row["pathway_id"], b, a, mode))
        except (
            BadZipFile,
            UnicodeError,
            NotImplementedError,
            EOFError,
            OSError,
        ) as error:
            raise ReviewError("Cannot reread the station tables.") from error

    def _add(self, link):
        self.outgoing[link.from_stop_id].append(link)
        self.incoming[link.to_stop_id].append(link.from_stop_id)

    def detour(self, record, *, reverse=False, target=None):
        row = self.stairs.get(record)
        if row is None:
            raise ReviewError("Choose a STAIR_COUNT record number from the report.")
        a, b = row["from_stop_id"], row["to_stop_id"]
        if reverse:
            if record not in self.reversible:
                raise ReviewError("The selected stair is not marked bidirectional.")
            a, b = b, a
        if target is not None:
            b = target.strip(" \t\r\n")
            if b not in self.stops:
                raise ReviewError("Choose a destination ID from stops.txt.")
        result = {
            "status": "unavailable",
            "record": record,
            "from_stop_id": a,
            "to_stop_id": b,
            "links": [],
        }
        if not self.complete:
            return result
        # Distances use exact pathway counts. No implicit parent or street connections.
        q = deque([b])
        distance = {b: 0}
        while q and a not in distance:
            stop = q.popleft()
            for predecessor in self.incoming.get(stop, ()):
                if predecessor not in distance:
                    distance[predecessor] = distance[stop] + 1
                    q.append(predecessor)
        if a not in distance:
            result["status"] = "none"
            return result
        result["status"] = "found"
        while a != b:
            step = next(
                edge
                for edge in self.outgoing[a]
                if distance.get(edge.to_stop_id) == distance[a] - 1
            )
            result["links"].append(step._asdict())
            a = step.to_stop_id
        return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("feed", type=Path, help="local GTFS Schedule ZIP")
    p.add_argument(
        "--record",
        type=int,
        required=True,
        help="reported STAIR_COUNT record in pathways.txt",
    )
    p.add_argument(
        "--reverse", action="store_true", help="reverse a bidirectional stair first"
    )
    p.add_argument("--to", help="override destination with an explicit stop ID")
    args = p.parse_args()
    try:
        data = Network(args.feed).detour(
            args.record, reverse=args.reverse, target=args.to
        )
    except ReviewError as error:
        p.error(str(error))
    json.dump(data, sys.stdout, ensure_ascii=False, indent=2)
    print()


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    main()
