# Tools of the Stacks extract

The directories `StacksCore/` and `StacksFrontier/` are an extract of the Lean library
AxiomMath/Stacks (https://github.com/AxiomMath/Stacks, commit
`c496df0d9beea9deaeabcea8492605f9a0a2313b`, Apache License 2.0). Their files are written by
`tools/stx-extract.py` from a compiled copy of the source; the one file that is not the tool's
output is named in section 8 of `REPORT.md`, which also gives the sizes and the checks.

In this repository each tool and each table is a Markdown file of its name with `.md` added, holding
the file in a code block. To run the tools, save the blocks under their names in a workspace: the
scripts, the Lean tools and their tables under `tools/`, and the two licence tables
(`licenses/Stacks/STX-MANIFEST.tsv`, `licenses/Stacks/STX-RENAMES.tsv`) at the workspace root. Run
every command from the workspace root.

## Making the extract

    python3 tools/stx-extract.py --source COPY [--skip-cone]

`COPY` is the compiled copy: its Lean files and its `.olean` and `.ilean` files. `--skip-cone`
uses the cone of the last run again; it is right when only the renames or the tables of cut
binders and namespaces changed.

Inputs:

- `tools/roots.tsv`: the root declarations (`name, module, why`);
- `tools/extra-decls.tsv`: declarations kept although the cone does not reach them, because
  elaboration of the kept text needs them (`name, module, why`);
- `tools/extra-modules.tsv`: modules kept without a kept declaration, because the kept text of
  other modules uses a name that an `export` command of theirs makes (`module, why`);
- `tools/extra-imports.tsv`: imports that a file needs beyond the modules that its kept terms and
  text name (`module of the extract, imported module, why`);
- `tools/cut-binders.tsv`: binder groups of `variable` commands that cannot be elaborated in the
  extract (`module, binder group, why`);
- `tools/cut-opens.tsv`: namespaces that do not exist where a kept `open` names them
  (`module, namespace, why`);
- `tools/forbidden-imports.tsv`: Mathlib modules that no module of the extract may have in its
  import closure (`module, why`): the three that declare names weil-conjectures also declares;
- `STX-RENAMES.tsv`: the renames (`old full name, new full name, module, clashed with`) and, in
  its header, the rule by which new names are chosen.

What it does:

1. `tools/StxCone.lean`, run by the driver with `lean --run` on the compiled copy, computes the
   cone: the constants of the copy reachable from the roots and extras through types, values and
   proofs, by whole commands; the constants named in the text of kept commands; and, until nothing
   changes, the `rfl` lemmas of the simp sets and the coercion instances whose constants of the
   copy are all kept. It also records, for every module, the modules outside the copy whose
   constants the kept constants use.
2. Every module with a kept command, and every module of `tools/extra-modules.tsv`, is cut: its
   kept declarations, character for character apart from the renames, and its commands that are
   not declarations, less the `example`s, the prefixes of left-out declarations, the names of
   left-out declarations in `attribute`, `export` and `open` commands, the namespaces that exist
   only through left-out declarations, and the binder groups that name left-out declarations or
   that `tools/cut-binders.tsv` lists. The renames are applied at the positions that Lean recorded
   in the copy's `.ilean` files and in `namespace` and `end` commands.
3. The headers are made in import order. A file keeps its source imports of kept modules of the
   copy and of modules outside the copy; an import of a left-out module is replaced by the modules
   it makes visible; `import Mathlib` and the forbidden modules are never written; and every
   module outside the copy that the kept text needs and that the other imports do not make visible
   is imported. The tool stops with an error if a needed module is forbidden, and if the import
   closure of any file contains a forbidden module.

Outputs: the files of `StacksCore/` and `StacksFrontier/` (other files there are removed),
`STX-MANIFEST.tsv` (for every file its source, and every declaration kept or left out, with its
name in the extract and in the source), `tools/extract-stats.txt` (the counts),
`tools/extract-commands.tsv` (every command that is not a declaration and was left out or
rewritten, with the reason), `tools/extract-imports.tsv` (every `import Mathlib` not written and
every import added, with the constant that needs it), `tools/renames-applied.tsv` (every constant
renamed, the generated ones included) and `tools/extract-warnings.txt`. The output depends only on
the inputs: a second run gives the same files.

## Bringing a cut to a clean build

After a build of the extract with errors:

    python3 tools/stx-autofix.py BUILD_LOG
    python3 tools/stx-diagfix.py DIAG_DIR MODULE [MODULE ...]

- `tools/stx-autofix.py` reads the build log. An error at a binder group of a `variable` command
  gives a row of `tools/cut-binders.tsv`; an `unknown namespace` error at an `open` command gives
  a row of `tools/cut-opens.tsv`. It prints every other error as `left` and its module as `diag`.
- `tools/stx-diagfix.py` takes, for each such module, the messages of a compile of the whole file
  of the copy with `-D diagnostics=true -D diagnostics.threshold=0 -D pp.fullNames=true`, as JSON
  in `DIAG_DIR/MODULE.json`. For every kept command it reads the instances and the `simp` theorems
  that elaboration used, and gives a left-out one a row of `tools/extra-decls.tsv`.

Then the extractor runs again (with the cone when declarations were added) and the build is
repeated. A module in error blocks the modules that import it, so several rounds are needed.

## Checks

- `tools/StxRootCheck.lean`, run with `lean --run`: writes the type, the universe parameters and
  the axioms of every root of `tools/roots.tsv`, once on the compiled copy with the renames of
  `tools/renames-applied.tsv` applied and once on the compiled extract. The two outputs must be
  identical.
- `tools/StxNames.lean`, run with `lean --run`: writes the constants of a set of compiled
  modules, one per line with its module and its kind. It serves to compare the names of the
  extract with those of Mathlib, of weil-conjectures and of the Library's other roots.
- The walk through the dependency closure of every root for `sorryAx` is the command printed in
  section 7 of `REPORT.md`.

`tools/stx-checks.py`, `tools/stx-clash.py`, `tools/stx-coimport.py` and `tools/stx-timebuild.py`
belong to the workspace in which an extract of three roots was made, and their fixed paths are
those of that workspace. They were not run on the present extract.
