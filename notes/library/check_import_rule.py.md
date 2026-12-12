# `check_import_rule.py`

This page holds the script `check_import_rule.py` as it is, in the code block below. To use it, save the content of the block under that name.

```python
#!/usr/bin/env python3
"""Report direct imports, enforce the two bridge rules and check the reverse direction."""
import argparse
import os
import re
import sys
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("root", type=Path)
parser.add_argument("--list", action="store_true", help="list every direct import of a copy")
parser.add_argument("--weil-root", type=Path, help="source directory of a separate weil-conjectures package")
args = parser.parse_args()
root = args.root
if not (root / "Langlands").is_dir():
    parser.error("the repository root must contain Langlands/")
if args.weil_root and not (args.weil_root / "WeilConjectures").is_dir():
    parser.error("--weil-root must contain WeilConjectures/")

COPIES = {
    "Nyll": "Nyll",
    "FontaineWintenberger": "FontaineWintenberger",
    "StacksCore": "Stacks",
    "StacksFrontier": "Stacks",
    "Hironaka": "Hironaka",
    "WeilConjectures": "WeilConjectures",
}
# modules of a copy that any Library file may import
OPEN = [
    r"^Nyll\.ValuedFieldTheory\.(Valuation|LocalField)(\.|$)",
    r"^Nyll\.ClassFieldTheory\.LubinTate\.FormalModule(\.|$)",
]
# Only these two copies require bridges.
BRIDGES = {
    "Nyll": "Langlands/ClassFieldTheory/",
    "FontaineWintenberger": "Langlands/LocalFactor/Ramification/Wintenberger/",
}
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.'«»]+)", re.M)


def lean_files(base, top):
    entry = base / (top + ".lean")
    if entry.is_file():
        yield entry
    for directory, dirs, names in os.walk(base / top):
        dirs[:] = [d for d in dirs if d != ".lake"]
        for name in names:
            if name.endswith(".lean"):
                yield Path(directory) / name


def imports(path):
    # Only read the module header. Ignore comments, including nested module documentation.
    depth = 0
    with path.open(encoding="utf-8-sig") as source:
        for line in source:
            if depth or "/-" in line or "--" in line:
                out = []
                i = 0
                while i < len(line):
                    if line.startswith("/-", i):
                        depth += 1
                        out.append(" ")
                        i += 2
                    elif depth and line.startswith("-/", i):
                        depth -= 1
                        i += 2
                    elif not depth and line.startswith("--", i):
                        break
                    else:
                        if not depth:
                            out.append(line[i])
                        i += 1
                line = "".join(out)
            line = line.strip()
            if not line or line in {"module", "prelude"}:
                continue
            match = IMPORT.match(line)
            if not match:
                break
            yield match.group(1)


direct = []
violations = []
for path in lean_files(root, "Langlands"):
    rel = path.relative_to(root).as_posix()
    for m in imports(path):
        copy = COPIES.get(m.split(".")[0])
        if copy is None:
            continue
        direct.append((rel, copy, m))
        if copy in BRIDGES and not rel.startswith(BRIDGES[copy]) and not any(re.search(p, m) for p in OPEN):
            violations.append((rel, copy, m))

back = []
sources = [(root, top) for top in COPIES if top != "WeilConjectures"]
weil_roots = [root, root / "external" / "weil-conjectures"]
if args.weil_root:
    weil_roots.append(args.weil_root)
seen = set()
for base in weil_roots:
    if base.resolve() in seen:
        continue
    if (base / "WeilConjectures").is_dir() or (base / "WeilConjectures.lean").is_file() or (base / "Weil").is_dir():
        seen.add(base.resolve())
        sources.extend((base, top) for top in ("WeilConjectures", "Weil"))
if not seen:
    print("Reverse imports unchecked for weil-conjectures (supply --weil-root).")
for base, top in sources:
    if not (base / top).is_dir() and not (base / (top + ".lean")).is_file():
        if top != "Weil":
            print("Reverse imports unchecked for %s (source absent)." % top)
        continue
    for path in lean_files(base, top):
        for m in imports(path):
            if m.split(".")[0] == "Langlands":
                back.append((path.relative_to(base).as_posix(), m))

by = {}
for rel, copy, m in direct:
    key = (copy, "/".join(rel.split("/")[:3]))
    by.setdefault(key, set()).add(rel)
print("Library files that import a copy directly: %d" % len(set(r for r, _, _ in direct)))
for group in sorted(set(COPIES.values())):
    print("  %s direct imports: %d" % (group, sum(c == group for _, c, _ in direct)))
for (copy, d), files in sorted(by.items()):
    print("  %-22s %-50s %d files" % (copy, d, len(files)))
if args.list:
    for rel, copy, m in sorted(direct):
        print("    %s  <-  %s" % (rel, m))
print("restricted imports outside the bridge directories and the open zone: %d" % len(violations))
for rel, copy, m in sorted(violations):
    print("  %s imports %s" % (rel, m))
print("files of a copy that import the Library: %d" % len({f for f, _ in back}))
for rel, m in sorted(back)[:40]:
    print("  %s imports %s" % (rel, m))
sys.exit(1 if violations or back else 0)
```
