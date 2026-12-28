"""A portable toolkit including the one-extra-token regression and its recorded output."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"review"))
from bundle import Bundle

def main():
    bundle = Bundle()
    bundle.include("TOOLS-SHA256SUMS")
    bundle.add("review/bundle.py")
    bundle.add("logs/repair-stress.txt")
    bundle.add("logs/tools-clean.txt")
    bundle.add("VALIDATION.md")
    bundle.group("validation", "stress.cjs check.py pack.py")
    bundle.finish("VALIDATION-SHA256SUMS","Macedon-03-tested-tools")

if __name__=="__main__":
    main()
