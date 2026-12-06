# Generic points under immersions, and points of fibres

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.NowhereDenseFibres.FibrePoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main definitions and results

For i : T ⟶ X, f : X ⟶ S and s ∈ S, `Scheme.Hom.fiberMapComp` is the canonical map from the fibre of i ≫ f over s to the fibre of f over s. It identifies the source fibre with the pullback of i along the inclusion of the target fibre. The pullback identities give compatibility with the inclusions into T and X (`Scheme.Hom.fiberMapComp_fiberι`) and with the maps to Spec κ(s) (`Scheme.Hom.fiberMapComp_fiberToSpecResidueField`). Its range is the inverse image of the range of i under the target fibre inclusion (`Scheme.Hom.range_fiberMapComp`). If i is a closed immersion, so is the fibre map (`Scheme.Hom.isClosedImmersion_fiberMapComp`, also an instance), by base change.

The imported `Scheme.Hom.asFiberAt` regards a point x with f(x) = s as a point of the fibre over s. It agrees with `asFiber` over f(x) itself (`Scheme.Hom.asFiberAt_rfl`), and the inclusion sends it back to x (`Scheme.Hom.fiberι_asFiberAt`). The fibre map sends the point represented by t to the one represented by i(t) (`Scheme.Hom.fiberMapComp_asFiberAt`), as follows from compatibility with the injective fibre inclusion.

For an open or closed immersion j, if j(a) is generic in an irreducible component, then so is a (`genericPoints_preimage_of_isOpenImmersion`, `genericPoints_preimage_of_isClosedImmersion`). The open case pulls back the component; the closed case uses maximality of the closure of j(a) among irreducible sets.

## Watch for

The module docstring mentions an open-immersion property of the fibre map, but only the closed-immersion property of that map is proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/NowhereDenseFibres/FibrePoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 11 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.asFiberAt_congr`, `AlgebraicGeometry.Scheme.Hom.asFiberAt_mem_genericPoints`, `AlgebraicGeometry.Scheme.Hom.fiberMapComp_isOpenImmersion`, `AlgebraicGeometry.Scheme.Hom.isOpenImmersion_fiberMapComp`, `AlgebraicGeometry.Scheme.Hom.topologicalKrullDimAt_asFiberAt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
