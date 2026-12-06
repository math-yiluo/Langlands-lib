# `stx-diagfix.py`

This page holds the script `stx-diagfix.py` as it is, in the code block below. To use it, save the content of the block under that name.

```python
#!/usr/bin/env python3
"""List in tools/extra-decls.tsv the left-out declarations of the copy that elaboration of kept commands
used as instances or as simp theorems without leaving them in the terms.

    python3 tools/stx-diagfix.py [--dry] DIAG_DIR MODULE [MODULE ...]

Run from the workspace root. DIAG_DIR holds, for each MODULE (dotted name), the messages `MODULE.json` of a
compile of the whole copy's file with `-D diagnostics=true -D diagnostics.threshold=0 -D pp.fullNames=true`
(run-diag.sh). For every kept command of the module (ranges of .tmp/stx-work/commands.tsv) the section
`[type_class] used instances` of the diagnostics message at the command is read, and the section
`[simp] used theorems`; a name there that is a left-out constant of the copy gets a row
`name<TAB>module<TAB>why` (the module is the one that declares it). The messages print a private name without
its prefix: a name that is no constant of the copy is looked for among the private ones of the module.
Auxiliary constants are taken back to the declaration that owns them. The cone must be made again after new
rows. The last line printed is `new rows: N`.
"""
import json
import os
import re
import sys

WS = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
TABLE = os.path.join(WS, 'tools', 'extra-decls.tsv')
WORK = os.path.join(WS, '.tmp', 'stx-work')
AUX_RE = re.compile(r'\.(_[^.]*|match_\d+|proof_\d+|eq_\d+)(\.|$)')


def main():
    args = sys.argv[1:]
    dry = args[:1] == ['--dry']
    if dry:
        args = args[1:]
    diag_dir, modules = args[0], args[1:]
    kept_ranges = {}          # module -> [(start line, end line, first kept name)]
    kept, dropped = set(), {}
    with open(os.path.join(WORK, 'commands.tsv'), encoding='utf-8') as f:
        for line in f:
            m, sl, sc, el, ec, k, consts = line.rstrip('\n').split('\t')
            names = [c.lstrip('*') for c in consts.split(' ') if c]
            if k == '1':
                kept.update(names)
                kept_ranges.setdefault(m, []).append((int(sl), int(el), names[0] if names else '?'))
            else:
                for c in names:
                    dropped.setdefault(c, m)
    have = set()
    if os.path.exists(TABLE):
        with open(TABLE, encoding='utf-8') as f:
            for ln in f:
                if ln.strip() and not ln.startswith('#'):
                    have.add(ln.split('\t')[0])
    new, seen = [], set()
    for module in modules:
        path = os.path.join(diag_dir, module + '.json')
        if not os.path.exists(path):
            print(f'left\t{module}\tno diagnostics file')
            continue
        ranges = sorted(kept_ranges.get(module, []))
        with open(path, encoding='utf-8') as f:
            for raw in f:
                raw = raw.strip()
                if not raw.startswith('{'):
                    continue
                msg = json.loads(raw)
                data = msg.get('data', '')
                if '[type_class] used instances' not in data and '[simp] used theorems' not in data:
                    continue
                line = msg.get('pos', {}).get('line')
                end = (msg.get('endPos') or {}).get('line') or line
                owner = None
                for sl, el, first in ranges:
                    # the message lies on the command (the doc comment before it included)
                    if sl <= end and line <= el:
                        owner = first
                        break
                if owner is None:
                    continue
                found = []
                m = re.search(r'\[type_class\] used instances[^\n]*\n((?:\s+\[type_class\] [^\n]*\n?)*)', data)
                if m:
                    found += [(name, 'instance') for name in re.findall(r'\[type_class\] (\S+) ↦ \d+', m.group(1))]
                m = re.search(r'\[simp\] used theorems[^\n]*\n((?:\s+\[simp\] [^\n]*↦ \d+[ \t]*(?:\n|$))*)', data)
                if m:
                    found += [(name, 'simp theorem')
                              for name in re.findall(r'\[simp\] (?:[←↓] ?)*(\S+) ↦ \d+', m.group(1))]
                for name, how in found:
                    if name not in kept and name not in dropped:
                        private = '_private.' + module + '.0.' + name
                        if private in kept or private in dropped:
                            name = private
                    if name in kept or name not in dropped:
                        continue
                    base = name
                    hit = AUX_RE.search(base)
                    if hit:
                        base = base[:hit.start()]
                    if base in kept or base not in dropped:
                        print(f'left\t{module}\tauxiliary {name} of a declaration that is not left out')
                        continue
                    if base in have or base in seen:
                        continue
                    seen.add(base)
                    new.append((base, dropped[base],
                                f'{how} used when elaborating {owner} ({module}), absent from its term'))
    if new and not dry:
        with open(TABLE, 'a', encoding='utf-8', newline='\n') as f:
            for row in new:
                f.write('\t'.join(row) + '\n')
    for row in new:
        print('listed\t' + '\t'.join(row))
    print(f'new rows: {len(new)}')


if __name__ == '__main__':
    main()
```
