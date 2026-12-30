"""Small, schema-specific GTFS Realtime reader for the 94 frozen bulletins.

Field numbers follow Google's gtfs-realtime.proto (linked in NOTICE.md).
Unknown fields are skipped. This is not a general Protocol Buffers implementation.
"""
from dataclasses import dataclass


def varint(buf, pos):
    value = 0
    for shift in range(0, 70, 7):
        if pos >= len(buf):
            raise ValueError("truncated varint")
        b = buf[pos]
        pos += 1
        if shift == 63 and b > 1:
            raise ValueError("overflow")
        value |= (b & 127) << shift
        if b < 128:
            return value, pos
    raise ValueError("invalid varint")


def fields(buf):
    """Return a mapping from field number to its occurrences in wire order."""
    out = {}
    pos = 0
    while pos < len(buf):
        key, pos = varint(buf, pos)
        tag, kind = divmod(key, 8)
        if not 0 < tag < 1 << 29:
            raise ValueError("bad field number")
        if kind == 0:
            val, pos = varint(buf, pos)
        else:
            if kind == 2:
                n, pos = varint(buf, pos)
            elif kind in (1, 5):
                n = 8 if kind == 1 else 4
            else:
                raise ValueError("unsupported wire type")
            if n > len(buf) - pos:
                raise ValueError("truncated field")
            val = buf[pos:pos+n]
            pos += n
        out.setdefault(tag, []).append(val)
    return out


def one(m, tag, default=b""):
    vals = m.get(tag)
    if vals is None:
        return default
    if len(vals) != 1 or type(vals[0]) is not type(default):
        raise ValueError(f"unexpected field {tag}")
    return vals[0]


def string(m, tag):
    return one(m, tag).decode("utf-8")


@dataclass(frozen=True, slots=True)
class Update:
    entity: str
    trip: str
    day: str
    route: str
    trip_status: int
    sequence: int | None
    direct: str
    assigned: str
    stop_status: int
    arrival: bool
    departure: bool
    has_delay: bool
    has_time: bool


def parse(data):
    msg = fields(data)
    h = fields(one(msg, 1))
    if string(h, 1) != "2.0" or one(h, 2, 0) != 0 or not one(h, 3, 0):
        raise ValueError("expected a timestamped GTFS-RT 2.0 FULL_DATASET")
    return one(h, 3, 0), trip_updates(msg.get(2, ()))


def trip_updates(entities):
    seen = set()
    for raw in entities:
        item = fields(raw)
        eid = string(item, 1)
        if not eid or eid in seen or one(item, 2, 0):
            raise ValueError("invalid, repeated or deleted entity")
        seen.add(eid)
        if 3 not in item:
            continue
        tu = fields(one(item, 3))
        t = fields(one(tu, 1))
        head = (eid, string(t, 1), string(t, 3), string(t, 5), one(t, 4, 0))
        yield [decode_update(head, fields(u)) for u in tu.get(2, ())]


def decode_update(head, u):
    target = string(fields(one(u, 6)), 1)
    # Delay/time presence only matters for explicit assignments in this study.
    pred = [fields(one(u, k)) for k in (2, 3) if k in u] if target else []
    return Update(*head, one(u, 1, 0) if 1 in u else None, string(u, 4), target,
                  one(u, 5, 0), 2 in u, 3 in u,
                  any(1 in x for x in pred), any(2 in x for x in pred))
