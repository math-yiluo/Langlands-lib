# Report: the extract of the Stacks formalization in `StacksCore/` and `StacksFrontier/`

`StacksCore/` and `StacksFrontier/` hold an extract of the Lean library AxiomMath/Stacks
(https://github.com/AxiomMath/Stacks, commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, Apache
License 2.0): 5,873 modules, 48 in `StacksCore/` and 5,825 in `StacksFrontier/`. A file of the
extract holds those declarations of its source file that thirteen root theorems need, and nothing
else of it.

- **How it is made.** `tools/stx-extract.py` writes every file of the extract from a compiled copy
  of the source, a list of roots, a table of renames, a list of three Mathlib modules that must not
  be imported, and five short tables of corrections found by compiling. The file at one path is the
  Library's own (section 8).
- **It builds.** All 5,873 modules compile without an error.
- **The roots are the source's theorems.** Each of the thirteen roots has in the extract the type,
  the universe parameters and the axioms (`propext`, `Classical.choice`, `Quot.sound`) that it has
  in the copy, up to the renames, and nothing that a root depends on contains `sorryAx`.
- **Names.** No declaration written in the extract has a name that Mathlib, weil-conjectures or
  the Library's other roots also declare; 190 rows of renames see to that.

`README.md` describes the tools and the tables. The licence table
`licenses/Stacks/STX-MANIFEST.tsv` lists every declaration of every source file with its status in
the extract, and `licenses/Stacks/STX-RENAMES.tsv` the renames.

## 1. How the extract is made

### The copy

The source has 64,215 Lean files. The copy holds 17,863 of them under the source's own paths; they
include everything that the modules of the roots import, directly or through other files. A file of the copy is its
source file with three changes, the same for every file, which the page of each file of the
extract lists under "Origin of the file":

- the two Lean options that the source's Lake configuration sets and that differ from Lean's
  defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`), because the
  Library is compiled without package options;
- the import of the source's own attribute modules is replaced by
  `Mathlib.Tactic.CrossRefAttribute`;
- the references to EGA and SGA that the source writes as attributes of its own are taken out of
  the Lean text (the pages list them).

The copy is compiled with the Library's Lean and Mathlib; the extractor reads its Lean files and
its `.olean` and `.ilean` files.

### The cone

`tools/StxCone.lean` computes the cone: the constants of the copy reachable from the roots and
from the declarations of `tools/extra-decls.tsv` through types, values and proofs. It works by
commands.

- **Source declarations.** Every constant belongs to a source declaration through its range
  (`Lean.findDeclarationRanges?`). An auxiliary constant belongs to the nearest prefix of its name
  that has a range. A command is the outermost range in a module, and a constant that is reached
  keeps its whole command and everything that the command generates.
- **Names written in kept text.** The cone also follows the constants named in the text of kept
  commands, as the copy's `.ilean` files record them; an unused `simp` argument is such a name.
- **Traceless helpers.** Until nothing changes, it adds the `rfl` lemmas of the `simp`,
  `push_cast` and `norm_cast` sets and the coercion instances whose type names only kept constants
  of the copy. Elaboration uses these without leaving a trace in the terms.
- **Outside modules used.** For every module it records the modules outside the copy whose
  constants the kept constants use. The headers need this.

### The cut

- **Declarations** are kept character for character, apart from the renames.
- **Commands that are not declarations** are kept, with these exceptions, each listed in
  `tools/extract-commands.tsv` (1,521 commands left out, 143 rewritten):
  - `example`s (38);
  - prefixes of left-out declarations, such as `omit … in`, `include … in`, `open … in` and
    `set_option … in` (1,237);
  - `attribute`, `export` and `open … (names)` commands that name left-out declarations: the
    left-out names are taken out, and a command left without a name is left out;
  - namespaces that an `open` command names and that exist in the copy only through left-out
    declarations: they are taken out of the command, and an `open` left empty is left out;
  - binder groups of `variable` commands that name left-out declarations or removed variables, or
    that `tools/cut-binders.tsv` lists: they are taken out, and a command that names only removed
    variables is left out.
- **Modules.** A module with no kept command is not in the extract, except those of
  `tools/extra-modules.tsv`.
- **Comments and blank lines.** A comment attached to a left-out declaration goes with it, and runs
  of blank lines between commands are collapsed.

### The headers

The headers are made in import order, by one rule for every file.

1. **What stays.** The source's imports of kept modules of the copy and of modules outside the
   copy stay.
2. **Left-out modules of the copy.** An import of a left-out module is replaced by what that module
   makes visible, repeatedly, by the level rules of the module system
   (`Lean.importModulesCore`): only its `public` imports, or all of them for `import all`.
3. **What is never written.** `import Mathlib` and the three modules of
   `tools/forbidden-imports.tsv` are never written, neither directly nor in a replacement. The
   three are `Mathlib.CategoryTheory.GuitartExact.Prod`, `Mathlib.RingTheory.Depth.Basic` and
   `Mathlib.RepresentationTheory.Stabilizer`: each declares a name that weil-conjectures also
   declares, and no other Mathlib module imports them.
4. **What is added.** A module outside the copy is needed by a file if its constants occur in the
   terms of the file's kept constants, if they are named in its kept text, or if
   `tools/extra-imports.tsv` lists it. A needed module that the file's imports do not make visible
   is imported with `public import`.
5. **Stops.** The tool stops with an error if a needed module is forbidden, naming the declaration
   that needs it, and if the import closure of any file contains a forbidden module.

`tools/extract-imports.tsv` lists the result: 129 lines `import Mathlib` of the source are not
written, and 114 imports are added, each with the constant that needs it.

### The passes

A cut made from the terms alone does not compile at once: elaboration also uses declarations that
leave no trace in the terms. The extract was brought to a clean build by passes. After a build
with errors,

- `tools/stx-autofix.py` reads the build log and lists the binder groups of `variable` commands
  and the unknown namespaces of `open` commands at which the compiler stopped
  (`tools/cut-binders.tsv`, `tools/cut-opens.tsv`);
- for a module with other errors, the whole file of the copy is compiled with Lean's diagnostics,
  and `tools/stx-diagfix.py` lists the left-out instances and `simp` theorems that elaboration of
  the kept commands used (`tools/extra-decls.tsv`);
- the extractor runs again, and the next pass builds what changed and what an error had blocked.

A module in error blocks the modules that import it, so a pass shows one layer of errors. What the
two scripts could not list was found by reading the errors, and is in the tables with its reason:
the rows of `tools/extra-imports.tsv` and `tools/extra-modules.tsv` and some rows of
`tools/extra-decls.tsv`.

## 2. The roots

`tools/roots.tsv` has thirteen declarations in eleven modules.

| Root | Module (under `StacksFrontier.`) | Place |
| --- | --- | --- |
| `AlgebraicGeometry.exists_finiteExtension_smoothAt_genericPoints_fiber_normalization_pullback` | `AlgebraicGeometry.MoreMorphisms.ReducedFibreTheorem` | Stacks Project, Tag 09IL (the reduced fibre theorem) |
| `IsNagataRing.of_isPrecomplete_maximalIdeal` (in the extract `StacksIsNagataRing.of_isPrecomplete_maximalIdeal`) | `RingTheory.Nagata.CompleteLocalRing` | Tag 032W |
| `isNagataRing_tfae` | `RingTheory.Nagata.FiniteType` | Tag 0334 |
| `AlgebraicGeometry.tfae_exists_isAlteration_isRegular` | `AlgebraicGeometry.ResolutionOfSurfaces.Resolution.LipmanTheorem` | Tag 0BGP (Lipman's theorem on the resolution of surfaces) |
| `AlgebraicGeometry.hasResolutionByNormalizedBlowUps_of_adicCompletion_stalks` | `AlgebraicGeometry.ResolutionOfSurfaces.Resolution.Lipman` | Tag 0BGP in dimension two |
| `AlgebraicGeometry.ringKrullDim_adicCompletion_stalk_eq_two_of_mem_singularLocus` | `AlgebraicGeometry.ResolutionOfSurfaces.Resolution.Lipman` | Tag 0BGP in dimension two |
| `AlgebraicGeometry.exists_resolution_of_hasResolutionByNormalizedBlowUps` | `AlgebraicGeometry.ResolutionOfSurfaces.Resolution.LipmanEquivalence` | Tag 0BGP in dimension two |
| `AlgebraicGeometry.hasResolutionByNormalizedBlowUps_of_exists_isResolution_of_gorensteinChain` | `AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteLocalFinal` | Tag 0BGP in dimension two |
| `AlgebraicGeometry.exists_isResolution_of_isAdicComplete_of_gorensteinChain` | `AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteLocalFinal` | Tag 0BGP in dimension two |
| `AlgebraicGeometry.exists_singularPointBlowupChain_isGorenstein` | `AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.InvertibleDualizingBlowupSequence` | Tag 0BGP in dimension two |
| `AlgebraicGeometry.topologicalKrullDim_le_of_isIntegralHom` | `AlgebraicGeometry.Morphisms.Integral.Dimension` | Tag 0BGP in dimension two |
| `Stacks.EtaleCohomology.existsElementaryFibrationNeighbourhood` | `AlgebraicGeometry.EtaleCohomology.Duality.ElementaryFibrationNeighbourhoodExists` | SGA 4, Exposé XI, Proposition 3.3 (Artin's good neighbourhoods) |
| `AlgebraicGeometry.isProper_of_isProjectiveMorphism` | `AlgebraicGeometry.Morphisms.Proper.Projective` | an H-projective morphism is proper |

The roots serve four statements of the Library: `SchemeReducedFibreStatement` (09IL),
`CompleteLocalNormalizationFinitenessStatement` (032W and 0334), `NormalSurfaceResolutionStatement`
(0BGP) and `ArtinElementaryFibrationNeighborhoodStatement` (the last two roots). The files that
prove a Library statement from the extract are bridge files; `notes/library/roots-and-import-rule.md`
lists them.

## 3. Size

| | Files | Lines | Declaration commands |
| --- | --- | --- | --- |
| The source | 64,215 | | |
| The copy | 17,863 | | |
| The files of the copy that the extract cuts | 5,873 | 1,903,584 | 81,403 |
| **The extract** | **5,873** | **1,504,456** | **55,716 kept, 25,687 left out** |

- The extract has 79% of the lines of the files it cuts and 68% of their declaration commands.
- `licenses/Stacks/STX-MANIFEST.tsv` lists 59,490 declarations kept (14,364 of them private) and
  27,039 left out (4,618 private). The counts are larger than those of the commands because a
  command can declare several names.
- 2,298 of the 5,873 files keep every declaration of their source file.
- The compiled extract has 107,745 constants, 76,603 of them not private.

## 4. The tables found by compiling

| Table | Rows | What a row is |
| --- | --- | --- |
| `tools/extra-decls.tsv` | 24 | a declaration kept although the cone does not reach it: an instance or a `simp` theorem that elaboration of kept text uses, or a declaration that a kept `attribute` command names beside kept ones |
| `tools/extra-imports.tsv` | 1 | an import that a file needs although no kept constant uses the module |
| `tools/extra-modules.tsv` | 1 | a module kept without a kept declaration |
| `tools/cut-binders.tsv` | 2 | a binder group of a `variable` command that cannot be elaborated in the extract |
| `tools/cut-opens.tsv` | 1 | a namespace that does not exist where a kept `open` names it |

Two rows show what the terms cannot show.

- **The extra import.** `StacksFrontier/Homology/DerivedCategory/Monoidal/Invertible.lean` imports
  `Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90`. One step of a proof there
  asks for an instance on the carrier of an object of a module category before the object is
  known. In the copy an instance of that Mathlib module makes the instance search wait until the
  object is known; without the module in the import closure the search fails at once. No kept
  constant uses the module.
- **The extra module.** `StacksFrontier/RingTheory/LocalCohomology/Deps/PuncturedSpectrumAffine.lean`
  keeps no declaration of its source. It is in the extract for its command
  `export Stacks (puncturedSpectrum)` in the namespace `Stacks.Divisors`, through which other files
  write `Stacks.Divisors.puncturedSpectrum`.

`tools/extract-warnings.txt` has twelve lines, none of them an error: eight commands that the tool
does not recognize and keeps as they are (four `unseal` commands, two `local instance` lines and
two `theorem` commands), one `end` without its opening, and three notices that two renames apply
at one position of a file.

## 5. The renames and their rule

The rule is stated in the header of `licenses/Stacks/STX-RENAMES.tsv`: a declaration of the extract
whose full name is also declared by weil-conjectures, Mathlib or the Library keeps its namespace,
and its last name component gets the prefix `stacks` in Lean's case convention (`Stacks` before an
UpperCamelCase component, `stacks_` before the name of a theorem, `stacks` with the next letter
capitalised for another definition). A row renames the declaration and every declaration of the
extract in its namespace.

**Why this rule.** The namespace stays, and with it the namespace of a renamed type, because the
kept text uses dot notation on these names (`f.fiberMap`, `X.normalization hX`, `hR.1` on a
hypothesis of class `IsNagataRing`). Moving the declarations under a namespace `Stacks` would break
those uses.

**How it is applied.** The tool rewrites every reference to a renamed constant and its definition
at the positions that Lean recorded in the copy's `.ilean` files, and writes the matching suffix
of the new name, whether the source writes the name in full, relative to a namespace or as the
field of a dot notation. It also rewrites the declared names and the `namespace` and `end`
commands.

The table has 190 rows: 172 for names that weil-conjectures declares, 4 for names that the Library
declares, and 14 for declarations that Lean generates beside a renamed one (for example the
companion that `@[reassoc]` makes, or a parent projection of a renamed class) and that need a row
of their own. With the generated constants, 757 constants of the extract are renamed
(`tools/renames-applied.tsv`). Examples:

| Name in the source | Name in the extract |
| --- | --- |
| `IsNagataRing` | `StacksIsNagataRing` |
| `AlgebraicGeometry.Scheme.normalization` | `AlgebraicGeometry.Scheme.stacksNormalization` |
| `AlgebraicGeometry.IsProjective` | `AlgebraicGeometry.StacksIsProjective` |
| `AlgebraicGeometry.IsQuasiProjective` | `AlgebraicGeometry.StacksIsQuasiProjective` |
| `AlgebraicGeometry.Scheme.Hom.imageMap` | `AlgebraicGeometry.Scheme.Hom.stacksImageMap` |
| `Module.depth` | `Module.stacksDepth` |
| `IsRegularLocalRing.isDomain` | `IsRegularLocalRing.stacks_isDomain` |

A page of the extract calls a declaration by the name it has in the extract and gives the source's
name beside it.

## 6. Imports and layers

- No file of the extract has `import Mathlib`, and none has one of the three forbidden modules in
  its import closure (the tool's stop, section 1).
- The files import only Mathlib, Lean's own libraries and modules of the extract. No file of
  `StacksCore/` imports `StacksFrontier/`.
- Every file sets the two Lean options after its imports.
- The source's other import lines are kept as they are. They were not reduced to what each file
  needs.

## 7. Checks

All checks were made on the compiled extract as a whole.

**The build.** The 5,873 modules compile without an error.

**The roots.** `tools/StxRootCheck.lean` writes out the type of each root completely (constants,
universe levels, binder names and kinds, literals), once in the compiled copy with the renames
applied and once in the extract. For all thirteen roots the two outputs are identical, and so are
the universe parameters and the axioms, which are `propext`, `Classical.choice` and `Quot.sound`.

**No `sorryAx` below a root.** The passes build with a compiler that goes on after an error, and a
declaration that failed can then leave `sorryAx` in a term. The list of axioms that a module prints
for a theorem of another module does not show it in every case, so that list was not relied on
alone: for every root, a command walks the
dependency closure through types and values, proofs included, and reports every constant whose own
type or value mentions `sorryAx`, and for how many of the theorems walked the proof term is
present.

```lean
partial def stxSorryRoots (env : Environment) (root : Name) : Array Name × Nat × Nat × Nat := Id.run do
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut out : Array Name := #[]
  let mut thms := 0
  let mut withProof := 0
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let v := ci.value? (allowOpaque := true)
      if ci matches .thmInfo _ then
        thms := thms + 1
        if v.isSome then withProof := withProof + 1
      let cs := ci.type.getUsedConstants ++ (v.map (·.getUsedConstants)).getD #[]
      if cs.contains ``sorryAx then out := out.push n
      for c in cs do
        if !visited.contains c then stack := stack.push c
  return (out, visited.size, thms, withProof)
```

The command runs in a file that is not a module, so that it sees the proofs of what it imports.
For every root it found no constant that mentions `sorryAx`, and every theorem walked had its proof
term. The largest closure is that of `AlgebraicGeometry.tfae_exists_isAlteration_isRegular`:
205,582 constants, 161,398 of them theorems. The smallest is that of
`AlgebraicGeometry.topologicalKrullDim_le_of_isIntegralHom`: 21,457 constants, 13,708 theorems.

**Names against the other libraries.** `tools/StxNames.lean` writes out the constants of a set of
compiled modules. The constants of the extract that are not private were compared with the 798,311
constants of the environment of `import Mathlib`, with the constants of weil-conjectures, and with
the declarations of `Langlands/`, `Nyll/` and `FontaineWintenberger/`, read from the text of their
files. After the renames, 229 names are shared, all with Mathlib or weil-conjectures and none to
rename: each is a lemma that Lean generates for a declaration `X` outside the extract (`X.eq_1`,
`X.congr_simp` and the like), made inside a module of the extract while a kept proof was
elaborated. Lean fixes such a name from `X`, and its import accepts the same theorem from several
modules (same name, type and universe parameters). The Library's check of its whole tree, which
compares the names of all compiled modules, found no duplicate when the extract entered.

**Names declared twice inside the extract.** 144 names that are not private are declared by more
than one module of the extract: 134 generated lemmas of the kind above, and 10 that the source
writes twice (`AlgebraicGeometry.zeroScheme_zero`, `supp_subset_of_mono`,
`Scheme.Modules.pullback_preservesFiniteLimits`,
`StacksDraft.TorAmplitude.FaithfullyFlat.projResComplex_kFlat` and six instances whose names end
in `_stacksFrontier`). Each time the two are the same theorem, which Lean's import accepts: a file
that imports both modules of each of the ten pairs compiles without a message.
`licenses/Stacks/STX-MANIFEST.tsv` names some of them under one of the two files only (for example
`AlgebraicGeometry.zeroScheme_zero`), and the page of the other file may then not list the
declaration.

## 8. The Library's own file at one path

`StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/StalkBaseChange.lean` is not the
tool's output. The tool writes there the source's file unchanged. The Library's file at that path
proves the same two public statements, `completionMapOfRingHom_id` and
`stalkMap_adicCompletion_isomorphism`, and four more declarations
(`bijective_adicCompletionMap_stalkMap`, `stalkMapAdicCompletionEquiv` and its two lemmas), and it
takes the map of adic completions `adicCompletionMap` from
`StacksFrontier/RingTheory/AdicCompletion/CompletionMap.lean`, as the source does. The three
modules of the extract that import the file use only the two shared statements. The rows of
`licenses/Stacks/STX-MANIFEST.tsv` for this path describe the tool's output; the page of the file
describes the file that is there.

## 9. What was not done

- **A compiled co-import of the whole extract with weil-conjectures.** No file that imports every
  module of the extract together with `WeilConjectures` was compiled. The names were compared
  instead (section 7), and the Library files that import modules of both compile.
- **The source's imports were not reduced** (section 6).
- **`tools/stx-checks.py`, `tools/stx-clash.py`, `tools/stx-coimport.py` and
  `tools/stx-timebuild.py`** are written for the workspace in which an extract of three roots was
  made, and were not run on this extract. The checks of section 7 were run with
  `tools/StxRootCheck.lean` and `tools/StxNames.lean` directly.
