# Restriction comparisons for dévissage

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Comparison lemmas for restricting a morphism, a module and its fibres to open subschemes.

- `isPullback_resLE'`: for `f : X ⟶ S`, an open `V` of `S` and `U = f⁻¹(V)`, the square of the open immersions `U ⟶ X`, `V ⟶ S` with `f` and its restriction `U ⟶ V` is cartesian.
- `geometricallyIrreducible_resLE`: if `f` has geometrically irreducible fibres and the restriction `U ⟶ V` (for `U ≤ f⁻¹(V)`) is surjective, the restriction has geometrically irreducible fibres.
- `supp_restrict`: for a module `F` of finite type, the support of its restriction to `U` is the inverse image of the support of `F`.
- `restrictPushforwardIso`: for an affine morphism `i : Z ⟶ X`, a quasi-coherent `G` on `Z`, an open `X'` of `X` and `Z' = i⁻¹(X')`, the restriction to `X'` of the direct image of `G` is the direct image of the restriction of `G` to `Z'`; it is the affine base-change isomorphism for the square of `isPullback_resLE'`.
- `fiberSupportHomeo`: the support of `F` on the fibre over `s` is homeomorphic to the set of points of `X` over `s` in the support of `F`.
- `restrictedSupportHomeo` and `restrictedFiberHomeo`: for a restriction `U ⟶ V` and a point `s` of `V`, the points of `U` over `s` in the support of the restricted module are those over `s` in the support of `F`, and the fibre of `U ⟶ V` over `s` is homeomorphic to the part of the fibre of `f` lying in `U`.

The module docstring describes the standard shrinking of a one-step dévissage to compatible standard opens (Stacks 05H9), its existence, and the transport of pure transcendence along ring isomorphisms; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 7 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.dim_eq_of_isOpenEmbedding`, `AlgebraicGeometry.isFiniteType_restrict'`, `AlgebraicGeometry.isQuasicoherent_restrict`, `AlgebraicGeometry.purelyTranscendental_of_ringEquiv`, `AlgebraicGeometry.purelyTranscendental_resLE'`, `AlgebraicGeometry.restrictedFiberDimension`, `AlgebraicGeometry.restrictedSupportDimension`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
