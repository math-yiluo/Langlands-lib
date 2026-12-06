# Compact lifts through a triangulated localization

Module `StacksFrontier.CategoryTheory.Triangulated.CompactLift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For compact objects `K i` of a triangulated category with coproducts, `exists_fac_triangEnvelope_of_localizingClosure` factors each map from a compact object to an object of their localizing closure through the triangulated envelope of a finite sum of the `K i`. Compactness first factors the map through a stage of a cell tower; finite-stage factorization uses only finitely many generators.

Let `L ⊣ G` be an adjunction with `L` exact, invertible counit, and coproducts as in the statement. Suppose the `K i` are compact, `L (K i) = 0`, and the unit is invertible on objects right orthogonal to all the shifted `K i`. `localizingClosure_of_isZero` then identifies being killed by `L` with belonging to their localizing closure, in the direction not already supplied by exactness and coproduct preservation. `exists_roof` lifts `g : L c₁ ⟶ L c₂`, with `c₁` compact, to `s : c ⟶ c₁` and `g' : c ⟶ c₂` with `c` compact, `L s` invertible and `L g' = L s ≫ g`. The cone of the unit at `c₂` is killed by `L`, so the obstruction factors through a compact object of the kernel; taking its fibre produces the denominator.

If `G` preserves the coproducts tested and the source has a nonempty compact weakly generating family, `exists_isCompactObject_iso_biprod_shift` lifts `P ⊞ P⟦1⟧` for every compact target object `P` to the image of a compact source object, not necessarily `P` itself.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 2.2 | `kerProp_isTriangulated` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/CompactLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
