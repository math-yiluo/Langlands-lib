# Small bounded-above acyclic subcomplexes

Module `StacksFrontier.Homology.Injectives.KInjective.SmallAcyclicComplexes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Grothendieck abelian category `C` (with colimits in the universe `w`), the size of an object is the cardinality of its type of subobjects, shrunk to `w`. `acyclicComplexSizeBound C` is the supremum over `n` of the `(n + 1)`-st iterate of `κ ↦ size (∐_κ U)` at `size U`, where `U` is the separator of `C`. `exists_small_boundedAbove_acyclic_subcomplex`: every acyclic, nonzero cochain complex `M` indexed by `ℤ` has a monomorphism `N ⟶ M` from a nonzero acyclic complex `N` whose terms vanish above some integer and all have size at most `acyclicComplexSizeBound C`.

The proof picks a nonzero map `ψ` from the separator into a nonzero term `M.X n`, passes to the acyclic truncation of `M` in degrees `≤ n + 1`, read as a chain complex indexed by `ℕ`, and builds a subcomplex step by step starting from the images of `ψ` and of its composite with the differential. Each step uses exactness of the ambient complex and a small subobject over which a given epimorphism stays epi (of size at most `size (∐_κ U)` with `κ` the size of the target), so the iterated cardinal bounds every term; the chain is then extended back to `ℤ`.

The module docstring also announces that every acyclic complex is an epimorphic image of a coproduct of such small complexes; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [079K](https://stacks.math.columbia.edu/tag/079K) | `acyclicComplexSizeBound` | the cardinal |
| [079K](https://stacks.math.columbia.edu/tag/079K) | `exists_small_boundedAbove_acyclic_subcomplex` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/KInjective/SmallAcyclicComplexes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 52 declarations of the source file 51 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Injectives.exists_epi_coproduct_small_boundedAbove_acyclic`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
