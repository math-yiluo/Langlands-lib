# Containments between standard opens of Proj

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjBasicOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be an ℕ-graded ring with homogeneous elements `f` and `g` of positive degrees `m,n`. If `D₊(g) ⊆ D₊(f)`, `exists_pow_eq_mul_of_basicOpen_le` gives `gᵉ = a f` for some positive `e`, with homogeneous `a`. The containment is interpreted as radical membership, and a homogeneous component of the coefficient gives a homogeneous witness. The identity also implies that `f` is a unit in the ordinary localization at `g` (`isUnit_algebraMap_away_of_basicOpen_le`). This and the criterion below assume `AddSubgroupClass σ A`; the divisibility and the refinement need only `AddSubmonoidClass σ A`.

`exists_finite_basicOpen_refinement` refines an open cover of a positive-degree standard open by finitely many positive-degree standard opens, indexed by `Fin n`, each lying in a member of the original cover and with union the given open; the members of the cover need not lie in `D₊(f)`. The proof covers `D₊(f)` by the `D₊(f·a)` with `a` a homogeneous component of an element whose standard open lies in a member of the cover; `f` lies in the radical of the ideal these products span, so a power of `f` involves only finitely many of them.

`basicOpen_le_iSup_iff_span_isLocalizationElem_eq_top` says that standard opens `D₊(gᵢ)` cover `D₊(f)` if and only if the degree-zero fractions `gᵢ^m/f^deg(gᵢ)` generate the unit ideal in the degree-zero localization at `f`. On the affine chart these are the functions whose basic opens give the intersections with the `D₊(gᵢ)`; the claim is the unit-ideal criterion for a cover of a spectrum.

The module docstring also announces the degree-precise divisibility, the unit `f^n/g^m` in `A₍g₎` and Tag 01MA's description of standard opens of `Spec A₍f₎`; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjBasicOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 6 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Proj.exists_homogeneous_awayι_preimage_basicOpen_eq`, `AlgebraicGeometry.Proj.isLocalizationElem_eq_mk_pow`, `AlgebraicGeometry.Proj.mk_succ_mul_eq_mk`, `ProjectiveSpectrum.exists_pow_eq_mul_of_basicOpen_le_degree`, `ProjectiveSpectrum.isUnit_isLocalizationElem_of_basicOpen_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
