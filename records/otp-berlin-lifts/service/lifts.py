"""Read lift references from this particular hash-pinned, uncompressed station PBF."""

from io import BytesIO
from struct import unpack

from project import MAP_SHA, digest, require


def varint(data):
    value = 0
    for shift in range(0, 70, 7):
        byte = data.read(1)[0]
        value |= (byte & 127) << shift
        if byte < 128:
            return value
    raise ValueError("varint")


def unsigned(blob):
    stream = BytesIO(blob)
    while stream.tell() < len(blob):
        yield varint(stream)


def fields(blob):
    stream = BytesIO(blob)
    while stream.tell() < len(blob):
        key, wire = divmod(varint(stream), 8)
        require(wire in (0, 2), "unexpected protobuf field")
        yield key, varint(stream) if wire == 0 else stream.read(varint(stream))


def lifts(path):
    """Match exact 100-nanodegree grid locations to the OSM elevator's own ref tag."""
    require(digest(path) == MAP_SHA, "expected the wide Berlin map")
    with path.open("rb") as f:

        def frame(name):
            header = dict(fields(f.read(unpack(">I", f.read(4))[0])))
            require(header[1] == name, "PBF header")
            return dict(fields(f.read(header[3])))[1]

        frame(b"OSMHeader")
        block = list(fields(frame(b"OSMData")))
        require(not f.read(1) and dict(block)[17] == 100, "PBF granularity")
    strings = [text.decode("utf-8") for _, text in fields(dict(block)[1])]

    def names(node, key):
        return [strings[i] for i in unsigned(node.get(key, b""))]

    refs = {}
    for kind, group in block:
        if kind != 2:
            continue
        for elem, blob in fields(group):
            if elem != 1:
                continue
            node = dict(fields(blob))

            tags = dict(zip(names(node, 2), names(node, 3), strict=True))
            if tags.get("highway") == "elevator" and "ref" in tags:
                coord = tuple(((node[k] >> 1) ^ -(node[k] & 1)) / 1e7 for k in (8, 9))
                require(coord not in refs, "ambiguous elevator location")
                refs[coord] = tags["ref"]
    require(
        {f"F.PA{i}" for i in range(1, 7)} <= set(refs.values()), "missing platform lift"
    )
    return refs
