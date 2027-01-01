"""Minimal converter for the pinned Neuenhagen highway graph, excluding contributor data."""

from decimal import Decimal
from pathlib import Path
import struct
from xml.etree import ElementTree as ET

from project import check, file_hash

SOURCE_SHA = "fec7bed49fa2b6ad827917f14bf311abecfe1e2f4bfce8fc82bae28c23b5976d"
CREDIT = "© OpenStreetMap contributors, https://www.openstreetmap.org/copyright"
TERMS = "https://opendatacommons.org/licenses/odbl/1-0/"
TAGS = set("""
    access barrier bicycle bridge bus covered crossing cycleway entrance foot footway
    highway incline inclined indoor junction kerb kerb:height lane lanes layer level lit
    motor_vehicle motorcar name oneway passageway railway ramp service sidewalk smoothness
    step_count steps street_lamp surface tactile_paving tunnel vehicle wheelchair width area
""".split())


def extract(source):
    check(file_hash(source) == SOURCE_SHA, "OSM snapshot differs")
    document = ET.parse(source).getroot()

    def tags(entry):
        return {t.get("k"): t.get("v") for t in entry.findall("tag") if t.get("k") in TAGS}

    ways = []
    required = set()
    for way in document.findall("way"):
        attributes = tags(way)
        if "highway" not in attributes:
            continue
        refs = [int(node.get("ref")) for node in way.findall("nd")]
        ways.append([int(way.get("id")), refs, attributes])
        required.update(refs)
    nodes = [
        [int(n.get("id")), n.get("lat"), n.get("lon"), tags(n)] for n in document.findall("node")
        if int(n.get("id")) in required
    ]
    return {"attribution": CREDIT, "license": TERMS, "ways": sorted(ways), "nodes": sorted(nodes)}


def varint(n):
    check(n >= 0, "unsigned value required")
    bits = bytearray()
    while n >= 128:
        bits.append(n & 127 | 128)
        n >>= 7
    bits.append(n)
    return bytes(bits)


def zig(n):
    return varint((n << 1) ^ (n >> 63))


def size_field(field, data):
    return varint((field << 3) | 2) + varint(len(data)) + data


def scalar(field, value):
    return varint(field << 3) + varint(value)


def frame(name, data):
    blob = size_field(1, data)
    hdr = size_field(1, name.encode("ascii")) + scalar(3, len(blob))
    return struct.pack(">I", len(hdr)) + hdr + blob


def pbf(source):
    """Encode simple, uncompressed OSM PBF messages using one ten-millionth of a degree resolution."""
    check(source["attribution"] == CREDIT and source["license"] == TERMS, "missing map credit")
    nodes, ways = source["nodes"], source["ways"]
    check(len(nodes) == 326 and len(ways) == 80, "map inventory")
    check({n[0] for n in nodes} == {r for w in ways for r in w[1]}, "missing map node")
    table = {"": 0}

    def tags(row):
        if not row:
            return b""
        check(row.keys() <= TAGS, "unsupported tags")
        items = sorted(row.items())
        columns = zip(*items, strict=True)
        return b"".join(
            size_field(i, b"".join(varint(table.setdefault(text, len(table))) for text in column))
            for i, column in enumerate(columns, 2)
        )

    def value(n):
        return zig(int(Decimal(n) * 10_000_000))

    node_block = bytearray()
    way_block = bytearray()
    for ref, lat, lon, attrib in nodes:
        node = b"\x08" + zig(ref) + tags(attrib) + b"\x40" + value(lat) + b"\x48" + value(lon)
        node_block.extend(size_field(1, node))
    for ref, ids, attrib in ways:
        deltas = b"".join(zig(x - y) for x, y in zip(ids, [0] + ids[:-1], strict=True))
        way = scalar(1, ref) + tags(attrib) + size_field(8, deltas)
        way_block.extend(size_field(3, way))
    strings = b"".join(size_field(1, s.encode("utf-8")) for s in table)
    header = size_field(4, b"OsmSchema-V0.6") + size_field(16, b"Offline test") + size_field(17, CREDIT.encode("utf-8"))
    data = size_field(1, strings) + size_field(2, node_block) + size_field(2, way_block) + scalar(17, 100)
    return frame("OSMHeader", header) + frame("OSMData", data)
