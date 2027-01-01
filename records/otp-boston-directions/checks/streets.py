"""Construct a tiny invented pedestrian grid for a fully local OTP graph build."""

import struct


def varint(number):
    if number < 0:
        raise ValueError(number)
    encoded = bytearray()
    while number >= 128:
        encoded.append((number % 128) | 128)
        number >>= 7
    encoded.append(number)
    return bytes(encoded)


def signed(number):
    return varint(number * 2 if number >= 0 else -2 * number - 1)


def field(index, payload):
    return varint(index * 8) + payload


def block(index, payload):
    return varint(index * 8 + 2) + varint(len(payload)) + payload


def frame(kind, payload):
    raw = block(1, payload)
    header = block(1, kind) + field(3, varint(len(raw)))
    return struct.pack(">I", len(header)) + header + raw


def streets():
    # The tags describe fictional walkways. They are not OSM observations.
    tags = (
        b"",
        b"highway",
        b"footway",
        b"name",
        b"Garden Walk",
        b"wheelchair",
        b"yes",
        b"surface",
        b"paved",
    )
    table = b"".join(block(1, item) for item in tags)
    rows, cols = 59, 9
    group = bytearray()
    grid = []
    for row in range(rows):
        ids = []
        for column in range(cols):
            ref = row * cols + column + 1
            ids.append(ref)
            lat = 423492000 + row * 2000
            lon = -710599400 + (column - 4) * 3200
            node = field(1, signed(ref)) + field(8, signed(lat)) + field(9, signed(lon))
            group.extend(block(1, node))
        grid.append(ids)
    for way_id, ids in enumerate([*grid, *zip(*grid)], 1):
        refs = b"".join(signed(n - p) for n, p in zip(ids, [0, *ids[:-1]]))
        way = (
            field(1, varint(way_id))
            + block(2, bytes([1, 3, 5, 7]))
            + block(3, bytes([2, 4, 6, 8]))
            + block(8, refs)
        )
        group.extend(block(3, way))
    header = block(4, b"OsmSchema-V0.6") + block(16, b"Offline test")
    data = block(1, table) + block(2, bytes(group)) + field(17, varint(100))
    return frame(b"OSMHeader", header) + frame(b"OSMData", data)
