# `stx-autofix.py`

This page holds the script `stx-autofix.py` as it is, in the code block below. To use it, save the content of the block under that name.

```python
#!/usr/bin/env python3
"""Read a build log of the extract and list what the compiler's errors show mechanically:

* in tools/cut-binders.tsv the binder groups of `variable` commands at which an error was reported;
* in tools/cut-opens.tsv the namespaces of `unknown namespace` errors at `open` commands.

    python3 tools/stx-autofix.py BUILD_LOG

Run from the workspace root. An error `error: FILE:LINE:COL: message` is taken for the first table when the
line lies in a `variable` command of FILE (the command starts at the nearest line above that begins in
column 0) and COL lies in a bracket group of that line; the row holds the module, the text of the group and
the message. It is taken for the second table when the message is "unknown namespace" and the command at
the line is an `open`; the row holds the module, the namespace as written and the line. Every other error
is printed as `left`, and its module as `diag` (tools/stx-diagfix.py looks at those with the compiler's
diagnostics). The last line printed is `new rows: N`.
"""
import os
import re
import sys

WS = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
BINDERS = os.path.join(WS, 'tools', 'cut-binders.tsv')
OPENS = os.path.join(WS, 'tools', 'cut-opens.tsv')
BINDERS_HEADER = ('# Binder groups of `variable` commands that cannot be elaborated in the extract, found by compiling:\n'
                  '# module<TAB>binder group<TAB>why. tools/stx-extract.py removes them; tools/stx-autofix.py adds rows.\n')
OPENS_HEADER = ('# Namespaces that do not exist where a kept `open` names them, found by compiling:\n'
                '# module (`*`: every module)<TAB>namespace as written<TAB>why. tools/stx-extract.py takes them out\n'
                '# of the `open` commands of the module; tools/stx-autofix.py adds rows.\n')
ERROR_RE = re.compile(r'^error: ((?:StacksCore|StacksFrontier)/\S+?\.lean):(\d+):(\d+): (.*)$')
NS_RE = re.compile(r'unknown namespace `([^`]+)`', re.I)


def groups_of(line):
    out, depth, start = [], 0, None
    for k, ch in enumerate(line):
        if ch in '([{⦃':
            if depth == 0:
                start = k
            depth += 1
        elif ch in ')]}⦄':
            depth -= 1
            if depth == 0 and start is not None:
                out.append((start, k + 1))
                start = None
            depth = max(depth, 0)
    return out


def read_keys(path):
    have = set()
    if os.path.exists(path):
        with open(path, encoding='utf-8') as f:
            for ln in f:
                if ln.strip() and not ln.startswith('#'):
                    parts = ln.rstrip('\n').split('\t')
                    have.add((parts[0], ' '.join(parts[1].split())))
    return have


def append_rows(path, header, rows):
    if not rows:
        return
    fresh = not os.path.exists(path)
    with open(path, 'a', encoding='utf-8', newline='\n') as f:
        if fresh:
            f.write(header)
        for row in rows:
            f.write('\t'.join(row) + '\n')


def main():
    log = sys.argv[1]
    have_b, have_o = read_keys(BINDERS), read_keys(OPENS)
    new_b, new_o, other, diag = [], [], [], []
    texts = {}
    with open(log, encoding='utf-8', errors='replace') as f:
        for ln in f:
            m = ERROR_RE.match(ln.rstrip('\n'))
            if not m:
                continue
            rel, line, col, msg = m.group(1), int(m.group(2)), int(m.group(3)), m.group(4)
            module = rel[:-5].replace('/', '.')

            def leave(why):
                other.append((rel, line, col, msg, why))
                if rel[:-5] not in diag:
                    diag.append(rel[:-5])

            if rel not in texts:
                try:
                    with open(os.path.join(WS, rel), encoding='utf-8') as g:
                        texts[rel] = g.read().split('\n')
                except OSError:
                    texts[rel] = None
            lines = texts[rel]
            if lines is None or line > len(lines):
                leave('file or line not found')
                continue
            k = line - 1
            while k > 0 and (not lines[k] or lines[k][0].isspace() or lines[k].startswith('--')):
                k -= 1
            ns = NS_RE.search(msg)
            if ns:
                here = lines[line - 1]
                if re.match(r'open\b', lines[k]) or re.search(r'\bopen\b', here):
                    key = (module, ns.group(1))
                    if key in have_o:
                        leave('namespace already listed, still an error')
                    else:
                        have_o.add(key)
                        new_o.append((module, ns.group(1), f'unknown namespace at line {line} of the extract'))
                else:
                    leave('unknown namespace outside an open command')
                continue
            if not re.match(r'variable\b', lines[k]):
                leave('not in a variable command')
                continue
            found = [g for g in groups_of(lines[line - 1]) if g[0] <= col < g[1]]
            if not found:
                leave('no bracket group at the column')
                continue
            s, e = found[0]
            group = ' '.join(lines[line - 1][s:e].split())
            key = (module, group)
            if key in have_b:
                leave('binder group already listed, still an error')
                continue
            have_b.add(key)
            new_b.append((module, group, 'error at the binder: ' + msg[:120].replace('\t', ' ')))
    append_rows(BINDERS, BINDERS_HEADER, new_b)
    append_rows(OPENS, OPENS_HEADER, new_o)
    for row in new_b:
        print('listed\tbinder\t' + '\t'.join(row))
    for row in new_o:
        print('listed\topen\t' + '\t'.join(row))
    for rel, line, col, msg, why in other:
        print(f'left\t{rel}:{line}:{col}\t{why}\t{msg[:160]}')
    for rel in diag:
        print(f'diag\t{rel}')
    print(f'new rows: {len(new_b) + len(new_o)}')


if __name__ == '__main__':
    main()
```
