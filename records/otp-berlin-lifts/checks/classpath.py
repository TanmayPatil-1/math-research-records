"""Obtain the production classpath from a locally built OTP checkout without packaging a JAR."""

import argparse
import os
from pathlib import Path
from xml.etree import ElementTree as ET

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
checkout = args.checkout.resolve()
reports = checkout / "application/target/surefire-reports"
matches = list(reports.glob("TEST-*.DefaultTransferSearchTest.xml"))
if len(matches) != 1:
    parser.error("run the application test DefaultTransferSearchTest in this checkout")
node = ET.parse(matches[0]).find("./properties/property[@name='java.class.path']")
if node is None:
    parser.error("test report has no classpath property")
entries = []
for item in node.attrib["value"].split(os.pathsep):
    path = Path(item)
    if path.name == "test-classes":
        continue
    if not path.is_absolute() or not path.exists():
        parser.error(f"missing or relative classpath entry {item}")
    entries.append(str(path))
for relative in ("application", "transit/transfer"):
    if str(checkout / relative / "target/classes") not in entries:
        parser.error("build application and its upstream modules in one Maven reactor")
with args.output.open("x", encoding="utf-8") as stream:
    stream.write(os.pathsep.join(entries) + "\n")
print(f"Saved {len(entries)} classpath entries in {args.output.name}")
