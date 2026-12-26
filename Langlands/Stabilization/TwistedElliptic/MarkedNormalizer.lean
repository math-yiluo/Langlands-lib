import Langlands.Stabilization.TwistedElliptic.MatrixPairing
import Langlands.Stabilization.TwistedElliptic.TamagawaComparison
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylFaithful
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylRealization
import Langlands.Stabilization.Elliptic.RegularTransferUnique
import Langlands.Endoscopy.Data.Out

/-! # Automorphisms on the marked endoscopic torus and its dual -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Elliptic GeometricRoot WeylPoints
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient CoefficientConversion

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L)

/-- Keep the marked torus of the endoscopic realization and choose a derived cover. -/
def markedChoice : Choice F A.M.group :=
  { chosenChoice F A.M.group A.M.reductive with
    torus := A.E.torus.coinv
    inclusion := A.H.i
    isMaximal := A.H.maximal }

abbrev Mark := GeometricRoot.geometric A.E.torus.coinv

theorem weyl_iff_comparison (e : A.Mark ≅ A.Mark) :
    torusMulAut e ∈ A.I.Weyl ↔
      ∃ y, A.markedChoice.IsConjugationComparison (AlgebraicClosure F) A.markedChoice y e := by
  rw [show A.I.Weyl = A.E.torus.endoWeyl A.D.κ from rfl, A.H.mem_endoWeyl_iff]
  constructor
  · rintro ⟨y, hy⟩
    let n : normalizerPoints A.H.geomI := ⟨_, A.H.mem_normalizerPoints_of_acts hy⟩
    let f := normalizingAut A.H.geomI n
    have hf : IsNormalizingPoint A.H.geomI n.val f := isNormalizingPoint_normalizingAut _ n
    have hfe : f.hom = e.hom := by
      apply hom_ext_atGeom A.H.isSplitTorus A.H.isSplitTorus
      intro a
      have : Mono A.H.i.hom.hom := A.H.maximal.2.1.mono_overHom
      apply StableIndexCount.onPoints_injective A.H.i
      have h := conj_onPoints_of_isNormalizingPoint A.H.i n.val f hf a
      change geomEquiv A.H.group ((geomEquiv A.H.group).symm y) * _ *
        (geomEquiv A.H.group ((geomEquiv A.H.group).symm y))⁻¹ = _ at h
      rw [MulEquiv.apply_symm_apply] at h
      exact h.symm.trans (hy a)
    have h' : f = e := Iso.ext hfe
    rw [h'] at hf
    exact ⟨n.val, hf⟩
  · rintro ⟨y, hy⟩
    exact ⟨geomEquiv A.H.group y, conj_onPoints_of_isNormalizingPoint A.H.i y e hy⟩

end EllipticEndoscopy

namespace MatrixPairing

variable {A : EllipticEndoscopy L} (P : MatrixPairing A.E.torus A.M.group U)

/-- The torus embedding in the endoscopic dual model. -/
abbrev mark := P.target.model.embed A.markedChoice

theorem mark_le : P.mark.range ≤ U.dual := by
  have h := (P.target.model.isDual A.markedChoice).2.1
  rw [P.target.dual_eq] at h
  exact h

/-- Contravariance accounts for the use of the inverse on geometric points. -/
def Realizes (e : A.Mark ≅ A.Mark) (x : ComplexGL B.n) : Prop :=
  ∀ z, x * P.mark z * x⁻¹ = P.mark (dualPullback A.markedChoice A.markedChoice e.hom z)

theorem weyl_iff (e : A.Mark ≅ A.Mark) :
    torusMulAut e.symm ∈ A.I.Weyl ↔ ∃ y ∈ U.dual, P.Realizes e y := by
  have he : torusMulAut e.symm = (torusMulAut e)⁻¹ := rfl
  rw [he, Subgroup.inv_mem_iff, A.weyl_iff_comparison]
  have h := P.target.model.compare A.markedChoice A.markedChoice e
  rw [P.target.dual_eq] at h
  exact h

/-- The two normalizer properties in `HasDiagonalCartan`, at the specified torus. -/
structure Cartan : Prop where
  adjust : ∀ x ∈ Subgroup.normalizer (U.dual : Set (ComplexGL B.n)), ∃ y ∈ U.dual,
    y * x ∈ Subgroup.normalizer (P.mark.range : Set (ComplexGL B.n))
  centralizer : ∀ x ∈ Subgroup.normalizer (U.dual : Set (ComplexGL B.n)),
    x ∈ Subgroup.centralizer (P.mark.range : Set (ComplexGL B.n)) →
    ∃ y ∈ U.dual, ∀ g ∈ U.dual, x * g * x⁻¹ = y * g * y⁻¹

theorem diagonal (h : P.Cartan) : HasDiagonalCartan U.dual := by
  obtain ⟨q,w,hw⟩ := (P.target.model.isDual A.markedChoice).2.2.1
  refine ⟨P.mark.range, P.mark_le, ⟨q, ?_⟩, h.adjust, h.centralizer⟩
  rintro _ ⟨z,rfl⟩
  rw [hw]
  exact Matrix.isDiag_diagonal _

theorem normalizes (x : U.aut) : x.val ∈ Subgroup.normalizer (U.dual : Set (ComplexGL B.n)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  refine ⟨fun hg => EndoscopicDatum.conj_mem_dual x.property hg, fun hg => ?_⟩
  have h := EndoscopicDatum.conj_mem_dual (U.aut.inv_mem x.property) hg
  simpa [mul_assoc] using h

theorem inner_iff (h : P.Cartan) {e : A.Mark ≅ A.Mark} (x : U.aut) (hx : P.Realizes e x.val) :
    torusMulAut e.symm ∈ A.I.Weyl ↔ x.val ∈ U.outKernel := by
  rw [P.weyl_iff]
  constructor
  · rintro ⟨y,hy,he⟩
    have hn : y⁻¹ * x.val ∈ Subgroup.normalizer (U.dual : Set (ComplexGL B.n)) :=
      Subgroup.mul_mem _ (Subgroup.le_normalizer (U.dual.inv_mem hy)) (normalizes x)
    have hc : y⁻¹ * x.val ∈ Subgroup.centralizer (P.mark.range : Set (ComplexGL B.n)) := by
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨z,rfl⟩
      change P.mark z * (y⁻¹ * x.val) = y⁻¹ * x.val * P.mark z
      calc P.mark z * (y⁻¹ * x.val) = y⁻¹ * (y * P.mark z * y⁻¹) * x.val := by group
        _ = y⁻¹ * x.val * P.mark z := by rw [he z, ← hx z]; group
    have hyx : y⁻¹ * x.val ∈ U.outKernel :=
      ⟨U.aut.mul_mem (U.aut.inv_mem (U.dual_le_aut hy)) x.property, h.centralizer _ hn hc⟩
    simpa only [mul_inv_cancel_left] using U.outKernel.mul_mem (U.dual_le_outKernel hy) hyx
  · rintro ⟨_,y,hy,he⟩
    exact ⟨y,hy,fun z => (he _ (P.mark_le ⟨z,rfl⟩)).symm.trans (hx z)⟩

/-- Two actions coincide under duality of the marked tori. -/
def Paired (w : MulAut A.I.T.Target) (x : ComplexGL B.n) : Prop :=
  ∃ e : A.Mark ≅ A.Mark, w = torusMulAut e.symm ∧ P.Realizes e x

private theorem pull_id (z : TorusDualPoints A.markedChoice) :
    dualPullback A.markedChoice A.markedChoice (𝟙 A.Mark) z = z :=
  dualPullback_id _ _

theorem paired_one : P.Paired 1 1 := by
  refine ⟨Iso.refl _, torusMulAut_refl.symm, fun z => ?_⟩
  rw [Iso.refl_hom, pull_id, one_mul, inv_one, mul_one]

variable {P}

theorem Paired.mul {w v : MulAut A.I.T.Target} {x y : ComplexGL B.n}
    (hw : P.Paired w x) (hv : P.Paired v y) : P.Paired (w * v) (x * y) := by
  obtain ⟨e, rfl, he⟩ := hw
  obtain ⟨f, rfl, hf⟩ := hv
  refine ⟨e ≪≫ f, (torusMulAut_trans f.symm e.symm).symm, fun z => ?_⟩
  calc x * y * P.mark z * (x * y)⁻¹ = x * (y * P.mark z * y⁻¹) * x⁻¹ := by group
    _ = _ := by rw [hf, he, dualPullback_comp, Iso.trans_hom]

theorem Paired.inv {w : MulAut A.I.T.Target} {x : ComplexGL B.n}
    (hw : P.Paired w x) : P.Paired w⁻¹ x⁻¹ := by
  obtain ⟨e, rfl, he⟩ := hw
  refine ⟨e.symm, rfl, fun z => ?_⟩
  have h := he (dualPullback A.markedChoice A.markedChoice e.inv z)
  rw [dualPullback_comp, e.hom_inv_id, pull_id] at h
  rw [← h, Iso.symm_hom]
  group

variable (P)

/-- The subgroup of pairs of automorphisms inducing dual actions on the marking. -/
def lifts : Subgroup (A.Aut × U.aut) where
  carrier := {p | P.Paired p.1.val p.2.val}
  one_mem' := P.paired_one
  mul_mem' := fun {_ _} h k => Paired.mul h k
  inv_mem' := fun {_} h => Paired.inv h

def geometricMap : P.lifts →* A.Aut := (MonoidHom.fst _ _).comp P.lifts.subtype

def matrixMap : P.lifts →* U.aut := (MonoidHom.snd _ _).comp P.lifts.subtype

/-- Compare the character-preserving transports with the equivalences of the
matrix datum that preserve the marked torus. -/
structure Transports : Prop where
  forward : ∀ w, A.Carries A w → ∃ x ∈ U.aut, P.Paired w x
  backward : ∀ x ∈ U.aut, x ∈ Subgroup.normalizer (P.mark.range : Set (ComplexGL B.n)) →
    ∃ w, A.Carries A w ∧ P.Paired w x

theorem onto (h : P.Transports) : Function.Surjective P.geometricMap := by
  have hi : A.Aut ≤ (A.Aut.subtype.comp P.geometricMap).range := by
    apply (Subgroup.closure_le _).mpr
    intro w hw
    obtain ⟨x,hx,hp⟩ := h.forward w hw
    exact ⟨⟨(⟨w,Subgroup.subset_closure hw⟩,⟨x,hx⟩),hp⟩, rfl⟩
  intro w
  obtain ⟨p,hp⟩ := hi w.property
  exact ⟨p,Subtype.ext hp⟩

theorem generate (c : P.Cartan) (h : P.Transports) :
    P.matrixMap.range ⊔ U.outKernel.subgroupOf U.aut = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,hy,hn⟩ := c.adjust _ (normalizes x)
  let z : U.aut := ⟨y,U.dual_le_aut hy⟩
  obtain ⟨w,hw,hp⟩ := h.backward _ (z * x).property hn
  have hz : z ∈ U.outKernel.subgroupOf U.aut := U.dual_le_outKernel hy
  have hm : z * x ∈ P.matrixMap.range :=
    ⟨⟨(⟨w,Subgroup.subset_closure hw⟩,z * x),hp⟩,rfl⟩
  rw [← inv_mul_cancel_left z x]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_sup_right hz))
    (Subgroup.mem_sup_left hm)

/-- The two projections supply common lifts, with the same preimage of the inner subgroup. -/
def automorphismLifts (c : P.Cartan) (h : P.Transports) : AutomorphismLifts A U P.lifts where
  geometric := P.geometricMap
  matrix := P.matrixMap
  onto := P.onto h
  generate := P.generate c h
  inner p := by
    obtain ⟨e, he, hx⟩ := (show P.Paired (P.geometricMap p).val (P.matrixMap p).val from p.property)
    rw [he]
    exact P.inner_iff c (P.matrixMap p) hx

theorem outerIndex_eq (c : P.Cartan) (h : P.Transports) : A.outerIndex = Nat.card U.Out :=
  (P.automorphismLifts c h).outer

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
