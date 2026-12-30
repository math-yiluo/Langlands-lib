import Langlands.Stabilization.TwistedElliptic.FixedTateGeometry
import Langlands.Endoscopy.Data.CorootRestriction
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.HomDescent
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Local constancy and descent for endoscopic corrections -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.WeylCorrection

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic
open FixedTate (conjugate)

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Over an algebraically closed field of characteristic zero the full scheme kernel
of a torus homomorphism is reduced. Thus testing its points suffices for descent. -/
private theorem factor_of_kernel_points {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {G H B : GroupScheme (Spec (CommRingCat.of k))}
    (q : G ⟶ H) (f : G ⟶ B) (hG : IsSplitTorus G) (hH : IsSplitTorus H)
    (hB : IsSplitTorus B) (hflat : Flat q.hom.hom.left) (hsurj : Surjective q.hom.hom.left)
    (hf : ∀ x : rationalPoints G, rationalPoints.map q x = 1 → rationalPoints.map f x = 1) :
    ∃ b, q ≫ b = f := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hH.isAffineHom
  have := hB.isAffineHom
  have : IsAffineHom q.hom.hom.left := by
    have : IsAffineHom (q.hom.hom.left ≫ H.X.hom) := by rw [Over.w]; exact hG.isAffineHom
    exact IsAffineHom.of_comp _ H.X.hom
  have ha : IsAffineHom (kernel q).X.hom := by
    rw [← Over.w (kernelι q).hom.hom]
    infer_instance
  have ht : LocallyOfFiniteType (kernel q).X.hom := by
    rw [← Over.w (kernelι q).hom.hom]
    infer_instance
  have : Smooth (kernel q).X.hom := affineCartierSmooth k (kernel q) ha ht
  have : IsReduced (kernel q).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      k _ (kernel q).X.hom
  have hk : kernelι q ≫ f = 0 := by
    apply Grp.hom_ext
    apply hom_ext_rationalPoints
    intro z
    have hz : (z ≫ (kernelι q).hom.hom) ≫ f.hom.hom = 1 :=
      hf (z ≫ (kernelι q).hom.hom) (kernelPointsEquiv q _ z).property
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact hz.trans (MonObj.comp_one (M := B.X) z).symm
  exact ⟨FpqcHomDescent.hom q f hk, FpqcHomDescent.fac q f hk⟩

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {S U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Galois conjugation of a geometric torus map depends only on the two actions
on cocharacters, each of which varies locally constantly. -/
theorem lc_conjugate (hS : IsTorus S.toGrp) (hU : IsTorus U.toGrp)
    (f : geometric S ⟶ geometric U) : IsLocallyConstant (fun σ : Gal F => conjugate σ f) := by
  have hs : IsLocallyConstant (latticeAction S) :=
    Endoscopy.LocalDuality.isLocallyConstant_torusAction F (AlgebraicClosure F) S hS
  have hu : IsLocallyConstant (latticeAction U) :=
    Endoscopy.LocalDuality.isLocallyConstant_torusAction F (AlgebraicClosure F) U hU
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  filter_upwards [hs.eventually_eq σ, hu.eventually_eq σ] with τ h₁ h₂
  apply (FixedTate.split hS).hom_ext_of_cocharacters_over_field
  intro x
  let y := latticeAction S σ⁻¹ x
  have hy : latticeAction S σ y = x := (latticeAction S).self_inv_apply σ x
  calc
    x ≫ conjugate τ f = latticeAction S τ y ≫ conjugate τ f := by rw [h₁, hy]
    _ = latticeAction U τ (y ≫ f) := (FixedTate.action_comp τ y f).symm
    _ = latticeAction U σ (y ≫ f) := by rw [h₂]
    _ = x ≫ conjugate σ f := by rw [FixedTate.action_comp, hy]

/-- A geometric torus map killing every point in the kernel of the quotient
`v` factors through that quotient. -/
theorem factor_v (T : EndoscopicTorus L) (hS : IsTorus S.toGrp)
    (f : geometric T.R.T ⟶ geometric S)
    (hf : ∀ z, onPoints T.R.v z = 1 → atGeom (CommGroupScheme.groupHom f) z = 1) :
    ∃ k, geomTorusMap T.R.v ≫ k = f := by
  let q := CommGroupScheme.groupHom (geomTorusMap T.R.v)
  have hv := T.R.quotient.baseChange (toAlgebraicClosure F)
  have hk (x : rationalPoints (overClosure T.R.T.toGrp)) (hx : rationalPoints.map q x = 1) :
      rationalPoints.map (CommGroupScheme.groupHom f) x = 1 := by
    have he : onPoints T.R.v (geomEquiv T.R.T.toGrp x) = 1 := by
      rw [← FixedTate.at_base, atGeom, MulEquiv.symm_apply_apply]
      exact (congrArg (geomEquiv T.R.V.toGrp) hx).trans (map_one _)
    have h := hf _ he
    rw [atGeom, MulEquiv.symm_apply_apply] at h
    exact (map_eq_one_iff (geomEquiv S.toGrp) (geomEquiv S.toGrp).injective).mp h
  obtain ⟨b, hb⟩ := factor_of_kernel_points q (CommGroupScheme.groupHom f)
    (FixedTate.split T.R.maxT.1) (FixedTate.split T.R.torusV) (FixedTate.split hS)
    hv.1 hv.2.1 hk
  exact ⟨Additive.ofMul b, congrArg Additive.ofMul hb⟩

/-- Choose witnesses as a function of the value of a locally constant map. -/
theorem choose_lc {X Y B : Type*} [TopologicalSpace X] {f : X → Y} (hf : IsLocallyConstant f)
    (P : Y → B → Prop) (h : ∀ x, ∃ b, P (f x) b) :
    ∃ g : X → B, IsLocallyConstant g ∧ ∀ x, P (f x) (g x) := by
  have hh : ∀ y : Set.range f, ∃ b, P y.val b := by
    rintro ⟨_, x, rfl⟩
    exact h x
  choose a ha using hh
  have hl : IsLocallyConstant (Set.rangeFactorization f) :=
    IsLocallyConstant.desc (Set.rangeFactorization f) Subtype.val hf Subtype.val_injective
  exact ⟨a ∘ Set.rangeFactorization f, hl.comp a, fun x => ha (Set.rangeFactorization f x)⟩

end Langlands.Stabilization.TwistedElliptic.WeylCorrection
