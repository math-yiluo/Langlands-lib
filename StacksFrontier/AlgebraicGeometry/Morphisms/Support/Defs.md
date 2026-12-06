# Support of a sheaf of modules

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The support of a sheaf of modules over a sheaf of rings on a topological space is the set where the stalks are nonzero.

`SheafOfModules.supp` defines membership by existence of a nonzero element in the stalk of the underlying abelian sheaf. The lemma `mem_supp_iff_nontrivial_stalk` expresses the same criterion using Lean's `Nontrivial` predicate.

`supp_eq_of_iso` states that isomorphic sheaves of modules on a scheme have equal supports. The underlying stalk functor carries the given sheaf isomorphism to an isomorphism of abelian groups at each point, preserving nontriviality. This lemma is stated for scheme modules, while the definition applies on any topological space.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [056J](https://stacks.math.columbia.edu/tag/056J) | `mem_supp_iff_nontrivial_stalk` | support_by_stalk |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Support/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
