# Properness descends to a stage of an inverse limit

Module `StacksFrontier.AlgebraicGeometry.ChowFiniteType.ModuleSupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an essentially small cofiltered inverse system of schemes with affine transition maps, let `f₀ : X₀ ⟶ Y₀` be a locally finite-type morphism over a stage. Assume the starting stage and both schemes are quasi-compact and quasi-separated. If the pullback to the limit is proper, `stacks_exists_isProper_baseChange_of_isLimit` gives a later stage at which the pullback is proper (Tag 081F).

The argument first descends separatedness from the proper limit morphism to an intermediate stage (Stacks 01ZQ). Pullback along the affine transition preserves the needed quasi-compactness and quasi-separatedness. The separated-case properness theorem then applies using the proved one-affine-open approximation step. Finally the comparison for iterated pullback identifies the resulting morphism with pullback along the composite transition to the original stage. Separatedness at the original stage and Noetherianity of the stage are not hypotheses.

The module docstring also announces Stacks 081G, the descent of properness of the scheme-theoretic support of a quasi-coherent module of finite type; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [081F](https://stacks.math.columbia.edu/tag/081F) | `stacks_exists_isProper_baseChange_of_isLimit` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChowFiniteType/ModuleSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.closedHom`, `AlgebraicGeometry.closedOver`, `AlgebraicGeometry.comapPullbackIso`, `AlgebraicGeometry.comapPullbackIso_hom_comp`, `AlgebraicGeometry.exists_isProper_schemeTheoreticSupport_baseChange_of_isLimit`, `AlgebraicGeometry.isProper_overPullback_closedHom_iff`, `AlgebraicGeometry.isProper_subschemeι_of_support_eq`, `AlgebraicGeometry.support_schemeTheoreticSupport_pullback`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.exists_isProper_baseChange_of_isLimit` is `AlgebraicGeometry.stacks_exists_isProper_baseChange_of_isLimit` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
