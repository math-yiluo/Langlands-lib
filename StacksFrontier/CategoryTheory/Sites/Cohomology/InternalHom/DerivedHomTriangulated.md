# Contravariant triangulatedness of derived internal Hom

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedHomTriangulated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X` (`RingedSite.{u, u, u}`) with weak sheafification of abelian-group sheaves and a derived category `D(O)` of its modules, fix the target object `E` of derived internal Hom. `exists_distinguished_derivedSheafHom`: for a distinguished triangle `T₁ → T₂ → T₃ → T₁[1]` in `D(O)`, the maps `RHom(T₃, E) → RHom(T₂, E) → RHom(T₁, E)` induced by `T.mor₂` and `T.mor₁` extend by some connecting morphism `RHom(T₁, E) → RHom(T₃, E)[1]` to a distinguished triangle. This is the contravariant clause of Tag 08JC.

The proof represents the triangle by a termwise split short exact sequence of complexes. Applying the ordinary internal Hom complex into a K-injective target preserves its short exactness, now in reverse order; the resulting triangle of complexes is compared with the derived one by `derivedSheafHomComparison_naturality_id`, which gives `exists_distinguished_derivedSheafHom_of_ses` for a K-injective complex in the fixed slot. `exists_distinguished_derivedSheafHom_of_ses_obj` passes to an arbitrary fixed object through its K-injective model. The covariant clause is not asserted here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JC](https://stacks.math.columbia.edu/tag/08JC) | `exists_distinguished_derivedSheafHom` | contravariant variable |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomTriangulated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
