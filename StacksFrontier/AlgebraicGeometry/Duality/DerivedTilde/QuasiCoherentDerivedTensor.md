# Derived tensor products preserve quasi-coherent cohomology

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On any scheme X, `isQuasicoherent_homology_derivedTensor` proves that the derived tensor product of two objects with quasi-coherent cohomology again has quasi-coherent cohomology. The abbreviation `quasiCoherentDerivedTensor` restricts the tensor bifunctor to this full derived subcategory.

## Main comparisons and proof

- `exists_kFlatComplex_iso` gives K-flat representatives and `derivedTensorIsoQTensorComplex` computes derived tensor by the total tensor complex on them.
- On Spec R the equivalence of derived sheafification identifies the input objects with sheafified complexes of R-modules. For K-flat representatives, `derivedTensorDerivedTildeIsoOfKFlat` compares the left side with the derived sheafification of the total tensor complex of the representatives. Thus `exists_iso_derivedTilde_derivedTensor` shows that the derived tensor product of two sheafified objects is isomorphic to some sheafified object, and its cohomology is quasi-coherent. `isQuasicoherent_homology_derivedTensor_of_tensorTilde` and `quasiCoherentDerivedTensor_of_tensorTilde` take this existence statement over every ring as the hypothesis `hten`; the two main declarations discharge it.
- To apply the affine result locally, take K-flat representatives on X and restrict them to spectra in an affine open cover. They remain K-flat. The comparison `pullbackHomologyDerivedTensorIso` uses the exactness of pullback along an open immersion and the commutation of termwise pullback with the total tensor complex. The cohomology of the original tensor is therefore quasi-coherent on the cover and hence globally.

## Watch for

The file proves Tag 08DX(1) at the locally small derived-category model. Its affine comparison is on K-flat representatives, with an existence statement for arbitrary affine inputs, not the full bifunctorial derived comparison of part (2).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DX](https://stacks.math.columbia.edu/tag/08DX) | `isQuasicoherent_homology_derivedTensor` | part (1): D_QCoh is closed under derived tensor product |
| [08DX](https://stacks.math.columbia.edu/tag/08DX) | `quasiCoherentDerivedTensor` | part (1): the restriction D_QCoh ⥤ D_QCoh ⥤ D_QCoh of the derived tensor product |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.1.4 | `preservesFiniteColimits_schemeModulesPullback` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 24 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.quasiCoherentDerivedTensor_obj_obj_obj`, `Stacks.Duality.quasiCoherentDerivedTensor_of_tensorTilde_obj_obj_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
