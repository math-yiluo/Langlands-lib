import Langlands.Stabilization.TwistedElliptic.PeriodIntegral
import Langlands.GroupScheme.SimplyConnected.CenterCharacterQuotient
import Langlands.GroupScheme.HomDescent

/-! # Geometric restriction of integral forms to the full torus kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry Representation
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusClass Elliptic GeometricRoot AlgebraicFundamentalGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace TorusClass

variable {S V : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Geometric characters of a torus as integral forms on geometric cocharacters. -/
def characterFormEquiv (hS : IsTorus S.toGrp) : Ch S ≃ₗ[ℤ] Module.Dual ℤ (Adelic.X S) :=
  let _ : (latticePairing (geometric S)).IsPerfPair :=
    CocharacterUniformizer.latticePairing_isPerfPair (AlgebraicClosure F) _
      (isSplitTorus_baseChange_of_isSepClosure S hS)
  LinearEquiv.ofBijective _ (LinearMap.IsPerfPair.bijective_left (latticePairing (geometric S)))

theorem characterFormEquiv_comp (hS : IsTorus S.toGrp) (hV : IsTorus V.toGrp)
    (v : S.toGrp ⟶ V.toGrp) (ψ : Ch V) :
    characterFormEquiv hS (geomTorusMap v ≫ ψ) =
      (characterFormEquiv hV ψ).comp (cocharacterMap v).toLinearMap := by
  apply LinearMap.ext
  intro x
  change latticePairing _ _ x = latticePairing _ _ (cocharacterMap v x)
  rw [latticePairing_apply, latticePairing_apply, ← Category.assoc]
  rfl

end TorusClass

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

/-- The scheme kernel of the quotient, retaining the finite components. -/
abbrev fixedPart : CommGroupScheme (Spec (CommRingCat.of F)) :=
  CommGroupScheme.kernel (Additive.ofMul T.R.v : T.R.T ⟶ T.R.V)

/-- Inclusion of the full kernel into the marked torus. -/
def fixedPartι : T.fixedPart ⟶ T.R.T :=
  CommGroupScheme.kernelι (Additive.ofMul T.R.v : T.R.T ⟶ T.R.V)

omit [NumberField F] in
theorem fixedPart_affine : IsAffineHom T.fixedPart.X.hom := by
  have : IsAffineHom T.R.T.toGrp.X.hom := T.R.maxT.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffineHom T.R.V.toGrp.X.hom := T.R.torusV.isConnectedReductive_of_fieldSplitting.isAffineHom
  change IsAffineHom (GroupScheme.kernel T.R.v).X.hom
  rw [← Over.w (GroupScheme.kernelι T.R.v).hom.hom]
  infer_instance

theorem fixedPartι_surjective : Function.Surjective
    (characterLattice.precompose (geomTorusMap (CommGroupScheme.groupHom T.fixedPartι))) := by
  have : IsAffineHom T.R.V.toGrp.X.hom := T.R.torusV.isConnectedReductive_of_fieldSplitting.isAffineHom
  apply characterLattice.precompose_surjective_of_closedSubgroup_splitTorus _
    (isSplitTorus_baseChange_of_isSepClosure T.R.T T.R.maxT.1)
  change IsClosedImmersion (((GroupScheme.baseChange (toAlgebraicClosure F)).map
    (GroupScheme.kernelι T.R.v)).hom.hom.left)
  exact MorphismProperty.of_isPullback (baseChange_map_isPullback _ _).flip inferInstance

omit [NumberField F] in
/-- An absolute character trivial on the full kernel descends through the
quotient. The argument uses the base-changed quotient as an fpqc cover. -/
theorem fixedPartι_zero (χ : Ch T.R.T) :
    geomTorusMap (CommGroupScheme.groupHom T.fixedPartι) ≫ χ = 0 ↔
      ∃ ψ : Ch T.R.V, geomTorusMap T.R.v ≫ ψ = χ := by
  let b := toAlgebraicClosure F
  let v : T.R.T ⟶ T.R.V := Additive.ofMul T.R.v
  let q := (CommGroupScheme.baseChange b).map v
  let e := CommGroupScheme.kernelBaseChangeIso b v
  have he : geomTorusMap (CommGroupScheme.groupHom T.fixedPartι) =
      e.hom ≫ CommGroupScheme.kernelι q := (CommGroupScheme.kernelBaseChangeIso_hom_ι b v).symm
  rw [he, Category.assoc, Limits.comp_eq_zero_iff_of_epi]
  constructor
  · intro h
    have : IsAffineHom T.R.T.toGrp.X.hom := T.R.maxT.1.isConnectedReductive_of_fieldSplitting.isAffineHom
    have : IsAffineHom T.R.V.toGrp.X.hom := T.R.torusV.isConnectedReductive_of_fieldSplitting.isAffineHom
    have : IsAffineHom T.R.v.hom.hom.left := by
      have : IsAffineHom (T.R.v.hom.hom.left ≫ T.R.V.toGrp.X.hom) := by rw [Over.w]; infer_instance
      exact IsAffineHom.of_comp _ T.R.V.toGrp.X.hom
    let f := CommGroupScheme.groupHom q
    have : QuasiCompact f.hom.hom.left := MorphismProperty.of_isPullback
      (baseChange_map_isPullback b T.R.v).flip inferInstance
    have : Flat f.hom.hom.left := MorphismProperty.of_isPullback
      (baseChange_map_isPullback b T.R.v).flip T.R.quotient.1
    have : Surjective f.hom.hom.left := MorphismProperty.of_isPullback
      (baseChange_map_isPullback b T.R.v).flip T.R.quotient.2.1
    have hk : GroupScheme.kernelι f ≫ CommGroupScheme.groupHom χ = 0 :=
      congrArg Additive.toMul h
    exact ⟨Additive.ofMul (FpqcHomDescent.hom f (CommGroupScheme.groupHom χ) hk),
      congrArg Additive.ofMul (FpqcHomDescent.fac f (CommGroupScheme.groupHom χ) hk)⟩
  · rintro ⟨ψ, rfl⟩
    change CommGroupScheme.kernelι q ≫ q ≫ ψ = 0
    rw [← Category.assoc, CommGroupScheme.kernelι_comp, Limits.zero_comp]

/-- Restrict the character dual to an integral form to the full geometric kernel. -/
def geometricRestriction : Module.Dual ℤ (Adelic.X T.R.T) →+ Ch T.fixedPart :=
  (characterLattice.precompose (geomTorusMap (CommGroupScheme.groupHom T.fixedPartι))).comp
    (characterFormEquiv T.R.maxT.1).symm.toAddEquiv.toAddMonoidHom

theorem geometricRestriction_surjective : Function.Surjective T.geometricRestriction :=
  T.fixedPartι_surjective.comp (characterFormEquiv T.R.maxT.1).symm.surjective

theorem geometricRestriction_zero (φ : Module.Dual ℤ (Adelic.X T.R.T)) :
    T.geometricRestriction φ = 0 ↔ T.integralClass φ = 0 := by
  change geomTorusMap (CommGroupScheme.groupHom T.fixedPartι) ≫
    (characterFormEquiv T.R.maxT.1).symm φ = 0 ↔ _
  rw [T.fixedPartι_zero, T.integralClass_zero]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨characterFormEquiv T.R.torusV ψ, ?_⟩
    rw [← characterFormEquiv_comp T.R.maxT.1, hψ, LinearEquiv.apply_symm_apply]
  · rintro ⟨ψ, hψ⟩
    refine ⟨(characterFormEquiv T.R.torusV).symm ψ, (characterFormEquiv T.R.maxT.1).injective ?_⟩
    rw [characterFormEquiv_comp T.R.maxT.1 T.R.torusV, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, hψ]

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic
