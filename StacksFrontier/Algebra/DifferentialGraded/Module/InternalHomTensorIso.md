# When derived Hom is tensoring with the bimodule dual

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomTensorIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be differential graded algebras over a commutative ring R, all in one universe, T a differential graded (A, B)-bimodule and S = Hom^•_B(T, B) with its (B, A)-bimodule structure `homDualBimodule`. The map `DifferentialGraded.Bimodule.derivedEvalNatTrans` : − ⊗_B^𝐋 S ⟶ R Hom(T, −) comes from the composite `evalDerivedAux`, on the homotopy category, of the derived-to-ordinary tensor comparison, the ordinary evaluation pairing, and the ordinary-to-derived Hom comparison. Whiskering with the localization is fully faithful on natural transformations, so this composite descends to the derived category. The map is constructed without assuming compactness or invertibility at the regular module. The pairing commutes with shifts at each stage (`evalModuleNatTrans_commShift`, `derivedEvalNatTrans_commShift`), and at the regular module it is the unit isomorphism B ⊗_B S ≅ S (`evalHom_regular`).

`isIso_derivedEvalNatTrans` and `DifferentialGraded.Bimodule.derivedTensorHomDualFunctorIso` assume that the right B-module underlying T is compact in the derived category (the library's `StacksIsCompactObject`), and that the ordinary-to-derived Hom comparison is invertible at the regular right B-module. Under these hypotheses, derived tensoring with S is naturally isomorphic to derived Hom from T. On the regular module the first map is invertible by left orthogonality, evaluation is the tensor unit identification, and the third map is invertible by hypothesis. Compatibility with shifts extends this to shifts of the regular module. Both functors are triangulated, and both preserve the coproducts used in the argument, with compactness providing preservation for derived Hom. Dévissage then gives invertibility everywhere.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZ0](https://stacks.math.columbia.edu/tag/0BZ0) | `derivedTensorHomDualFunctorIso` | the second assertion: the functorial isomorphism N ⊗_B^L S ≅ RHom(T, N) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomTensorIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
