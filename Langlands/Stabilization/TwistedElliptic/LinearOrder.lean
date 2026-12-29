import Langlands.Stabilization.TwistedElliptic.GeometricOrder
import Langlands.GroupScheme.Derived.GeneralLinearDerived
import Langlands.GroupScheme.SpecialLinearSimplyConnected
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.GroupScheme.CentralIsogeny.ProjectionCentralIsogeny
import Langlands.GroupScheme.Reductive.GeneralLinear

/-! # The determinant and the localization orders of forms of GL -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Singular Elliptic Coefficient Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable (F : Type) [Field F] (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

local notation "R" => CommRingCat.of F
local notation "K" => AlgebraicClosure F

/-- The determinant is an fppf quotient by the full special-linear subgroup. -/
theorem determinant_fppf :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (SpecialLinear.inclusion n R))
      (GeneralLinear.determinantCharacter n R).toMul := by
  let q := (GeneralLinear.determinantCharacter n R).toMul
  let i := Classical.arbitrary n
  let s := GeneralLinear.coordinateDiagonalHom n R i
  have h : s ≫ q = 𝟙 _ := GeneralLinear.characterRestrict_coordinate_determinant i
  have he : s.hom.hom.left ≫ q.hom.hom.left = 𝟙 _ :=
    congrArg (fun f => f.hom.hom.left) h
  have : Surjective (s.hom.hom.left ≫ q.hom.hom.left) := by rw [he]; infer_instance
  have : Surjective q.hom.hom.left := Surjective.of_comp s.hom.hom.left _
  let := (isConnectedReductive_generalLinear F n).smooth
  let := (isConnectedReductive_generalLinear F n).isAffineHom
  let := (isSplitTorus_gm (S := Spec R)).isConnectedReductive.smooth
  have : LocallyOfFinitePresentation (q.hom.hom.left ≫ (Gm (Spec R)).X.hom) := by
    rw [Over.w]
    infer_instance
  exact ⟨flat_of_surjective q, inferInstance,
    Langlands.AlgebraicGeometry.locallyOfFinitePresentation_of_comp _ (Gm (Spec R)).X.hom,
    (SpecialLinear.range_inclusion_eq_range_kernelι n R).symm⟩

variable [NumberField F]

/-- Integral coordinates on the fundamental group given by the determinant. -/
def determinantFundamental :
    fundamentalGroup F (GeneralLinear.groupScheme n R) K
      (isConnectedReductive_generalLinear F n) ≃ₗ[ℤ] ℤ := by
  let T := Gm (Spec R)
  let hT : IsTorus T.toGrp := isSplitTorus_gm.isTorus
  let hG := isConnectedReductive_generalLinear F n
  let q := (GeneralLinear.determinantCharacter n R).toMul
  have hb := (cocenterClasses torusFundamental F K _ _ hG _
    (SpecialLinear.isDerivedSubgroup_inclusion n F) (SpecialLinear.isSimplyConnected n F)
    T hT q (determinant_fppf F n)).1
  let v := LinearEquiv.ofBijective (fundamentalGroupMap F K _ _ hG
    hT.isConnectedReductive_of_fieldSplitting q) hb
  let w := LinearEquiv.ofBijective (torusToFundamental F K T hT).toLinearMap
    (torusFundamental F K T hT).1
  let u := cocharacterLattice.congr (Gm.commBaseChangeIso (algebraBaseMap F K))
  exact (v.trans w.symm).trans ((u.trans (gmEndEquiv K)).toIntLinearEquiv)

variable {F n} {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G)

/-- A geometric identification with GL suffices, including for outer forms. -/
theorem shaOrder_of_generalLinearForm
    (φ : overClosure G ≅ GeneralLinear.groupScheme n (CommRingCat.of K)) :
    HasShaOrder hG ∧ Subsingleton (NumberFieldHasseKernel F G) :=
  shaOrder_of_geometricLine hG (isConnectedReductive_generalLinear F n)
    (φ ≪≫ (GeneralLinear.baseChangeIso n (toAlgebraicClosure F)).symm)
    (SpecialLinear.isDerivedSubgroup_inclusion n F) (SpecialLinear.isSimplyConnected n F)
    (determinantFundamental F n)

theorem shaOrder_generalLinear (F : Type) [Field F] [NumberField F]
    (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] :
    HasShaOrder (isConnectedReductive_generalLinear F n) :=
  (shaOrder_of_generalLinearForm (isConnectedReductive_generalLinear F n)
    (GeneralLinear.baseChangeIso n (toAlgebraicClosure F))).1

end Langlands.Stabilization.TwistedElliptic
