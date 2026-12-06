# `RENAMES.tsv`

This page holds the table `RENAMES.tsv` as it is, in the code block below. To use it, save the content of the block under that name.

```text
# Renames of the copy of hironaka, applied by hir_rename_apply.py. Rule: a declaration whose full name
# is also declared by weil-conjectures, the Stacks extract, Mathlib or the Library keeps its namespace,
# and its last name component `c` gets the prefix `hironaka` in Lean's case convention: `Hironaka` + c
# when c is UpperCamelCase (types, classes, predicates), `hironaka_` + c for theorems, `hironaka` + c
# with its first letter capitalised for other definitions. A row renames the declaration and every
# declaration in its namespace (its name as a prefix). A constant that Lean generates beside a renamed
# declaration has a row with the name generated after the rename.
old full name	new full name	module	clashes with
Algebra.IsSmoothAt.of_isRegularLocalRing	Algebra.IsSmoothAt.hironaka_of_isRegularLocalRing	Hironaka.Algebra.RegularSmooth.RegularImpliesSmooth	weil-conjectures (theorem in WeilConjectures.Mathlib.RingTheory.Smooth.Local)
AlgebraicGeometry.IsProjective	AlgebraicGeometry.HironakaIsProjective	Hironaka.Scheme.ProjectiveBundle.Defs	weil-conjectures (inductive in WeilConjectures.AlgebraicGeometry.Morphisms.Projective)
AlgebraicGeometry.IsRegular	AlgebraicGeometry.HironakaIsRegular	Hironaka.Algebra.RegularSmooth.Defs	weil-conjectures (inductive in WeilConjectures.AlgebraicGeometry.Regular)
AlgebraicGeometry.Proj.awayι_map_toSpecZero	AlgebraicGeometry.Proj.hironaka_awayι_map_toSpecZero	Hironaka.Scheme.BlowUp.Rees.Map	Stacks extract (theorem in StacksFrontier.AlgebraicGeometry.Blowup.RelativeProj)
AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective	AlgebraicGeometry.Proj.hironaka_isClosedImmersion_map_of_surjective	Hironaka.Scheme.ProjectiveBundle.Affine.Properties	Stacks extract (theorem in StacksFrontier.AlgebraicGeometry.ProjClosedImmersion.Basic)
AlgebraicGeometry.Proj.isPullback_awayι_map	AlgebraicGeometry.Proj.hironaka_isPullback_awayι_map	Hironaka.Scheme.ProjectiveBundle.Affine.Properties	weil-conjectures (theorem in WeilConjectures.AlgebraicGeometry.RelativeProj.Affine)
AlgebraicGeometry.Proj.map_toSpecZero	AlgebraicGeometry.Proj.hironaka_map_toSpecZero	Hironaka.Scheme.BlowUp.Rees.Map	weil-conjectures (theorem in WeilConjectures.Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor)
AlgebraicGeometry.Proj.map_toSpecZero_assoc	AlgebraicGeometry.Proj.hironaka_map_toSpecZero_assoc	Hironaka.Scheme.BlowUp.Rees.Map	generated with AlgebraicGeometry.Proj.map_toSpecZero (written at its definition: nothing recorded)
AlgebraicGeometry.Scheme.Hom.germ_appLE_apply	AlgebraicGeometry.Scheme.Hom.hironaka_germ_appLE_apply	Hironaka.Scheme.IdealSheaf.StalkIdeal	weil-conjectures (theorem in WeilConjectures.TraceFormula.Specialization.ContractingIdeals)
AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible	AlgebraicGeometry.Scheme.IdealSheafData.HironakaIsInvertible	Hironaka.Scheme.IdealSheaf.Defs	weil-conjectures (def in WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Invertible)
AlgebraicGeometry.Scheme.IdealSheafData.colon	AlgebraicGeometry.Scheme.IdealSheafData.hironakaColon	Hironaka.Scheme.IdealSheaf.Defs	weil-conjectures (def in WeilConjectures.AlgebraicGeometry.Hilbert.Curve)
AlgebraicGeometry.Scheme.IdealSheafData.comap_mul	AlgebraicGeometry.Scheme.IdealSheafData.hironaka_comap_mul	Hironaka.Scheme.BlowUp.Transform.StrictTransform	weil-conjectures (theorem in WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Functorial)
AlgebraicGeometry.Scheme.IdealSheafData.comap_pow	AlgebraicGeometry.Scheme.IdealSheafData.hironaka_comap_pow	Hironaka.Scheme.BlowUp.Transform.StrictTransform	weil-conjectures (theorem in WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Functorial)
AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_le	AlgebraicGeometry.Scheme.IdealSheafData.hironaka_ideal_comap_of_le	Hironaka.Scheme.BlowUp.InverseImage	Library scan (Langlands/AnthropicFLT/Theorems/Thm_AlgebraicGeometry_Scheme_IdealSheafData_ideal_comap_of_le.lean)
AlgebraicGeometry.Scheme.IdealSheafData.isInvertible_top	AlgebraicGeometry.Scheme.IdealSheafData.hironaka_isInvertible_top	Hironaka.Scheme.BlowUp.InvertibleSheaf	weil-conjectures (theorem in WeilConjectures.AlgebraicGeometry.EffectiveCartierSum)
AlgebraicGeometry.Scheme.IdealSheafData.mul_le_self_left	AlgebraicGeometry.Scheme.IdealSheafData.hironaka_mul_le_self_left	Hironaka.Scheme.BlowUp.Transform	weil-conjectures (theorem in WeilConjectures.Compactification.BoundarySeparationData)
AlgebraicGeometry.Scheme.IdealSheafData.strictTransform	AlgebraicGeometry.Scheme.IdealSheafData.hironakaStrictTransform	Hironaka.Scheme.BlowUp.Transform.Defs	weil-conjectures (def in WeilConjectures.Compactification.StrictTransform)
AlgebraicGeometry.Scheme.IdealSheafData.toModules	AlgebraicGeometry.Scheme.IdealSheafData.hironakaToModules	Hironaka.Scheme.Modules.IdealSheaf	weil-conjectures (def in WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module)
AlgebraicGeometry.Scheme.Modules.presentationOverOfRestrict	AlgebraicGeometry.Scheme.Modules.hironakaPresentationOverOfRestrict	Hironaka.Scheme.Modules.AffineLocal	weil-conjectures (def in WeilConjectures.Mathlib.AlgebraicGeometry.Modules.Tilde)
AlgebraicGeometry.flat_fromSpecStalk	AlgebraicGeometry.hironaka_flat_fromSpecStalk	Hironaka.Scheme.Smooth.LocalBlowUp	Stacks extract (theorem in StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk); Library scan (StacksFrontier/AlgebraicGeometry/Pullback/StalkFromSpecStalk.lean)
AlgebraicGeometry.isRegularLocalRing_stalk_blowUp	AlgebraicGeometry.hironaka_isRegularLocalRing_stalk_blowUp	Hironaka.Scheme.Smooth.StandardChart	Stacks extract (theorem in StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.RegularLocalRingRational)
AlgebraicGeometry.isRegular_iff	AlgebraicGeometry.hironaka_isRegular_iff	Hironaka.Algebra.RegularSmooth.Regular	weil-conjectures (theorem in WeilConjectures.AlgebraicGeometry.Regular)
AlgebraicGeometry.mem_basicOpen_iff_notMem_primeIdealOf	AlgebraicGeometry.hironaka_mem_basicOpen_iff_notMem_primeIdealOf	Hironaka.Scheme.Smooth.EtaleCoordinates	Stacks extract (theorem in StacksFrontier.AlgebraicGeometry.Descent.LocalOnTarget.RegularImmersion)
AlgebraicGeometry.res_res	AlgebraicGeometry.hironaka_res_res	Hironaka.Scheme.Snc.SpreadSnc	Stacks extract (theorem in StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularIdealSheaves)
Derivation.adicCompletion	Derivation.hironakaAdicCompletion	Hironaka.Algebra.Local.Completion	weil-conjectures (def in WeilConjectures.RingTheory.Derivation.AdicCompletion)
Derivation.adicCompletion_algebraMap	Derivation.hironaka_adicCompletion_algebraMap	Hironaka.Algebra.Local.Completion	weil-conjectures (theorem in WeilConjectures.RingTheory.Derivation.AdicCompletion)
Derivation.adicCompletion_val	Derivation.hironaka_adicCompletion_val	Hironaka.Algebra.Local.Completion	weil-conjectures (theorem in WeilConjectures.RingTheory.Derivation.AdicCompletion)
Derivation.localization	Derivation.hironakaLocalization	Hironaka.Algebra.DerivationLocalization	weil-conjectures (def in WeilConjectures.RingTheory.Derivation.AdicCompletion)
Derivation.localization_algebraMap	Derivation.hironaka_localization_algebraMap	Hironaka.Algebra.DerivationLocalization	weil-conjectures (theorem in WeilConjectures.RingTheory.Derivation.AdicCompletion)
HomogeneousLocalization.Away.map_surjective	HomogeneousLocalization.Away.hironaka_map_surjective	Hironaka.Scheme.ProjectiveBundle.Affine.Properties	weil-conjectures (theorem in WeilConjectures.Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization)
IsLocalRing.IsRegularSystemOfParameters	IsLocalRing.HironakaIsRegularSystemOfParameters	Hironaka.Algebra.Local.Defs	weil-conjectures (def in WeilConjectures.RingTheory.IsRegularSystemOfParameters)
IsRegularLocalRing.quotient_span_singleton	IsRegularLocalRing.hironaka_quotient_span_singleton	Hironaka.Algebra.Local.Regular	weil-conjectures (theorem in WeilConjectures.Mathlib.RingTheory.RegularLocalRing.Defs)
MvPowerSeries.maximalIdeal_eq_span_range_X	MvPowerSeries.hironaka_maximalIdeal_eq_span_range_X	Hironaka.Algebra.Local.PowerSeries	Stacks extract (theorem in StacksFrontier.RingTheory.CompleteLocalRing.Regular)
SymmetricAlgebra.algebraOfRingHom	SymmetricAlgebra.hironakaAlgebraOfRingHom	Hironaka.Algebra.SymmetricAlgebra.Defs	Stacks extract (def in StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerSheafification)
SymmetricAlgebra.gradedAlgebra	SymmetricAlgebra.hironakaGradedAlgebra	Hironaka.Algebra.SymmetricAlgebra.Defs	Stacks extract (def in StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraGrading)
SymmetricAlgebra.grading	SymmetricAlgebra.hironakaGrading	Hironaka.Algebra.SymmetricAlgebra.Defs	Stacks extract (def in StacksFrontier.AlgebraicGeometry.ProjectiveBundle.AffineTwistSections)
SymmetricAlgebra.ringHom_ext	SymmetricAlgebra.hironaka_ringHom_ext	Hironaka.Algebra.SymmetricAlgebra.Away	weil-conjectures (theorem in WeilConjectures.AlgebraicGeometry.SymmetricAlgebraSheaf)
```
