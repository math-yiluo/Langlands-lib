# The derived tensor–Hom bijection as tensor followed by evaluation

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCurryingSourceNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (under sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable and existence of all total tensor complexes) and objects `A`, `B`, `Z` of `D(O)`, `derivedCurryHomEquiv_eq_tensor_evaluation` states that a morphism `h : A ⟶ RSheafHom(B, Z)` corresponds under the derived currying bijection `derivedCurryHomEquiv` to the map `A ⊗ᴸ B → Z` obtained by tensoring `h` with the identity of `B` and then evaluating. Here evaluation is the image of the identity of `RSheafHom(B, Z)` under that same bijection. The formula is source naturality (`derivedCurryHomEquiv_naturality_source`) applied at this identity.

The module docstring also announces the converse formula for the inverse bijection; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryingSourceNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.tensor_evaluation_derivedCurryHomEquiv_symm`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
