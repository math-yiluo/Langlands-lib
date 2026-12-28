import Langlands.Stabilization.TwistedElliptic.EndoscopicIndex
import Langlands.Stabilization.TwistedElliptic.StableGroupTransport

/-! # Transport of rational components -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration

universe u

set_option autoImplicit false

namespace ComponentCount

/-- Classes are carried along a group isomorphism matching the subgroups and the conditions. -/
theorem classesEquiv {U U' : Type*} [Group U] [Group U'] (f : U ≃* U') {I : Subgroup U}
    {I' : Subgroup U'} (hI : ∀ t, t ∈ I ↔ f t ∈ I') {P : U → Prop} {P' : U' → Prop}
    (hP : ∀ y, P y ↔ P' (f y)) : Nonempty (Classes I P ≃ Classes I' P') := by
  let q : Quotient (QuotientGroup.rightRel I) ≃ Quotient (QuotientGroup.rightRel I') :=
    Quotient.congr f.toEquiv (fun a b => by
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, hI]
      simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, map_mul, map_inv])
  have hq (y : U) : q (Quotient.mk _ y) = Quotient.mk _ (f y) := Quotient.congr_mk _ _ _
  refine ⟨q.subtypeEquiv fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨f y, (hP y).mp hy, (hq y).symm⟩
  · rintro ⟨y, hy, hc⟩
    refine ⟨f.symm y, (hP _).mpr (by rwa [MulEquiv.apply_symm_apply]), ?_⟩
    apply q.injective
    rw [hq, MulEquiv.apply_symm_apply, hc]

end ComponentCount

namespace EllipticEndoscopy

open GaloisH1

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

omit [NumberField F] in
theorem geomEquiv_map {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (y : rationalPoints (overClosure G)) :
    geomEquiv H (rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map f) y) =
      onPoints f (geomEquiv G y) :=
  GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) f y

/-- Isomorphisms over the base field carry the rational component sets. -/
theorem components_iso (A B : EllipticEndoscopy L) (e : A.M.group ≅ B.M.group)
    (p : Geom A.M.group) : Nonempty (A.Components p ≃ B.Components (onPoints e.hom p)) := by
  let f : Geom A.M.group ≃* Geom B.M.group :=
    geomIso ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso e)
  have hf : ∀ z, f z = onPoints e.hom z := fun z =>
    (geomEquiv_map e.hom _).trans (congrArg _ (MulEquiv.apply_symm_apply _ z))
  have hI : ∀ t, t ∈ A.stableGroup p ↔ f t ∈ B.stableGroup (f p) := fun t => by
    rw [hf, hf]
    exact A.mem_stableGroup_iso B e t p
  have hs : ∀ (σ : Gal F) z, σ • f z = f (σ • z) := fun σ z => by
    rw [hf, hf, onPoints_smul]
  rw [← hf p]
  refine ComponentCount.classesEquiv f hI (fun y => ?_)
  rw [← map_inv, ← map_mul, ← map_mul, f.injective.eq_iff]
  refine and_congr_right fun _ => forall_congr' fun σ => ?_
  rw [hs, ← map_inv, ← map_mul, ← hI]

/-- Stable conjugacy carries the rational component sets. -/
theorem components_stable (A : EllipticEndoscopy L) {p q : Geom A.M.group} (h : A.Stable p q) :
    Nonempty (A.Components p ≃ A.Components q) := by
  obtain ⟨x, rfl, hx⟩ := h
  let f : Geom A.M.group ≃* Geom A.M.group := MulAut.conj x⁻¹
  have hf : ∀ z, f z = x⁻¹ * z * x := fun z => by
    simp only [f, MulAut.conj_apply, inv_inv]
  have hI : ∀ t, t ∈ A.stableGroup p ↔ f t ∈ A.stableGroup (x⁻¹ * p * x) := fun t => by
    rw [hf, A.mem_stableGroup_conj, ← mul_assoc x, mul_inv_cancel_left, mul_inv_cancel_right]
  refine ComponentCount.classesEquiv f hI (fun y => ?_)
  rw [hf]
  have hc : (x⁻¹ * y * x)⁻¹ * (x⁻¹ * p * x) * (x⁻¹ * y * x) = x⁻¹ * p * x ↔
      y⁻¹ * p * y = p := by
    rw [show (x⁻¹ * y * x)⁻¹ * (x⁻¹ * p * x) * (x⁻¹ * y * x) = x⁻¹ * (y⁻¹ * p * y) * x by group,
      mul_left_inj, mul_right_inj]
  have key : y⁻¹ * p * y = p → ∀ σ : Gal F, (y * (σ • y)⁻¹ ∈ A.stableGroup p ↔
      x⁻¹ * y * x * (σ • (x⁻¹ * y * x))⁻¹ ∈ A.stableGroup (x⁻¹ * p * x)) := by
    intro hy σ
    have hn : y * (x * (σ • x)⁻¹) * y⁻¹ ∈ A.stableGroup p := by
      apply (A.mem_stableGroup_conj y _ p).mp
      rw [hy]
      exact hx σ
    have hw : x⁻¹ * y * x * (σ • (x⁻¹ * y * x))⁻¹ =
        f (y * (x * (σ • x)⁻¹) * y⁻¹ * (y * (σ • y)⁻¹) * (x * (σ • x)⁻¹)⁻¹) := by
      rw [hf, smul_mul', smul_mul', smul_inv']
      group
    rw [hw, ← hI, Subgroup.mul_mem_cancel_right _ (inv_mem (hx σ)),
      Subgroup.mul_mem_cancel_left _ hn]
  exact ⟨fun ⟨hy, hr⟩ => ⟨hc.mpr hy, fun σ => (key hy σ).mp (hr σ)⟩,
    fun ⟨hy, hr⟩ => ⟨hc.mp hy, fun σ => (key (hc.mp hy) σ).mpr (hr σ)⟩⟩

end EllipticEndoscopy

namespace AdmissibleTriple

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

/-- The inclusion of IV.3.5, from the normalizer description of the endoscopic Weyl group. -/
theorem centralAt_le (hw : EndoscopicWeylStatement.{u}) (U : AdmissibleTriple D) :
    U.centralAt ≤ U.innerAt := by
  intro w hw'
  have h := ((hw U.A.I.T U.A.geometric U.A.orbits).2 U.A.D.κ U.A.system).2.2 U.A.H
  obtain ⟨z, -, hz⟩ := hw'
  exact (h w.val.val).mpr ⟨z, hz⟩

end AdmissibleTriple

end Langlands.Stabilization.TwistedElliptic
