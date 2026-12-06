# Lifting a prescribed model across a quotient

Module `StacksFrontier.Homology.Perfect.Lifting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be an ideal of a commutative ring R, D a total derived extension-of-scalars datum along R → R/I, and P a class of projective R-modules such that P(M₁) ∧ P(M₁ ⊞ M₂) ↔ P(M₁) ∧ P(M₂) and such that a map between modules in P is surjective when its reduction modulo I is. Suppose K in `D(R)` has a bounded-above representative with terms in P, and E is a bounded-above complex of R/I-modules whose terms are reductions of modules in P. Given an isomorphism of E with `D.functor.obj K` in the derived category, `exists_boundedAbove_lift_representing_iso` gives a bounded-above complex PC with terms in P, an isomorphism of complexes from its reduction to E and an isomorphism `Q(PC) ≅ K`, such that the comparison square with the given identification commutes. `exists_boundedAbove_lift_representing_of_datum`, the general form of [stacks 0BCA] for an arbitrary datum, only asks for some such isomorphism and does not record the square.

The lift is a shift of the cokernel of a map into an acyclic lift of the mapping cone of a quasi-isomorphism realizing the given identification; E is K-projective because its terms are reductions of projectives.

The module docstring also announces the lifting theorem for the canonical datum and its finite stably free instance, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 II 1.2 | `exists_quasiIso_of_derived_iso` | 1.2 d), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/Lifting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 22 are kept. The 10 left out are not needed by the results for which the extract is made: `StacksDraft.Perfect.exists_boundedAbove_isStablyFree_lift_representing`, `StacksDraft.Perfect.exists_boundedAbove_isStablyFree_lift_representing_iso`, `StacksDraft.Perfect.exists_boundedAbove_isStablyFree_lift_representing_of_datum`, `StacksDraft.Perfect.exists_boundedAbove_lift_representing`, `StacksDraft.Perfect.extendScalarsQuotEquiv`, `StacksDraft.Perfect.free_of_free_reduction`, `StacksDraft.Perfect.inducedQuot_eq`, `StacksDraft.Perfect.isStablyFree_biprod_iff`, `StacksDraft.Perfect.isStablyFree_of_isStablyFree_prod`, `StacksDraft.Perfect.surjective_of_extendScalars_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
