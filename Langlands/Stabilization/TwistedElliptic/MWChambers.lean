import Langlands.Stabilization.TwistedElliptic.MWParameters
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport

/-! # Transport of chambers on the geometric twisted torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme GaloisH1 Centralizer
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

namespace EndoscopicTorus
variable {T : EndoscopicTorus L} {n : Geom L.group} {w : MulAut T.Target}

theorem Moves.galois_conj (h : T.Moves T n w) (σ : Gal F) :
    T.Moves T (σ • n) (T.gal σ * w * (T.gal σ)⁻¹) := by
  intro x
  obtain ⟨a, rfl⟩ := (MulAction.surjective σ : Function.Surjective (fun y : T.Points => σ • y)) x
  obtain ⟨b, hb, ht, he⟩ := h a
  refine ⟨σ • b, ?_, ?_, ?_⟩
  · rw [T.incl_smul, T.incl_smul, ← hb, smul_mul', smul_mul', smul_inv']
  · have htw (c : T.Points) : T.twist (σ • c) = σ • T.twist c :=
      (InnerFormTransport.smul_geomAut T.twistT σ c).symm
    rw [htw, htw, T.incl_smul, T.incl_smul, ← ht, smul_mul', smul_mul', smul_inv']
  · rw [T.conorm_smul, T.conorm_smul, ← he]
    change (T.gal σ) (w ((T.gal σ).symm (T.gal σ (T.conorm a)))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl

theorem Carries.galois_conj (h : T.Carries T n w) (σ : Gal F) :
    T.Carries T (σ • n) (T.gal σ * w * (T.gal σ)⁻¹) := by
  refine ⟨h.1.galois_conj σ, ?_⟩
  change T.Moves T (σ • n)⁻¹ (T.gal σ * w * (T.gal σ)⁻¹)⁻¹
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, ← smul_inv']
  exact Moves.galois_conj (w := w⁻¹) h.2 σ

theorem Represents.galois {q : Geom L.group} {a : T.Target} (h : T.Represents q a) (σ : Gal F) :
    T.Represents (σ • q) (σ • a) := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨_, T.incl_smul σ x, T.conorm_smul σ x⟩
end EndoscopicTorus

namespace MW.Frame
variable [CharZero F] {A : Frame L} {q r s n m : Geom L.group} {v w : MulAut A.T.Target}

/-- Conjugation by `n` identifies the two neutral centralizers. -/
def Identifies (L : QuasiSplitChart F) (n q r : Geom L.group) : Prop :=
  ∀ g, n * g * n⁻¹ ∈ L.connectedPoints r ↔ g ∈ L.connectedPoints q

/-- Preservation of the induced positive system, tested on the source centralizer. -/
def Preserves (A : Frame L) (n q : Geom L.group) : Prop :=
  ∀ g ∈ L.connectedPoints q, n * g * n⁻¹ ∈ borel A.P ↔ g ∈ borel A.P

/-- The normalizer transports the connected groups and the two chambers. -/
def Aligned (A : Frame L) (q r : Geom L.group) (w : MulAut A.T.Target) : Prop :=
  ∃ n, A.T.Carries A.T n w ∧ Identifies L n q r ∧ A.Preserves n q

/-- The geometric facts used in the chamber argument. -/
structure Geometry (A : Frame L) : Prop where
  conjugation : ∀ {q r n z : Geom L.group}, IsCentralPoint z →
    (geomChart L.twist).conj n⁻¹ q = z * r → Identifies L n q r
  galois : ∀ (σ : Gal F) (q g : Geom L.group),
    σ • g ∈ L.connectedPoints (σ • q) ↔ g ∈ L.connectedPoints q
  fixed : ∀ {q n : Geom L.group}, n ∈ L.connectedPoints q →
    (geomChart L.twist).conj n⁻¹ q = q
  adjust : ∀ {q r n : Geom L.group} {w : MulAut A.T.Target}, q ∈ A.T.incl.range →
    r ∈ A.T.incl.range → A.T.Carries A.T n w → Identifies L n q r →
    ∃ x ∈ L.connectedPoints r, ∃ v, A.T.Carries A.T x v ∧ A.Preserves (x * n) q
  rigid : ∀ {q n : Geom L.group} {w : MulAut A.T.Target}, q ∈ A.T.incl.range →
    n ∈ L.connectedPoints q → A.T.Carries A.T n w → A.Preserves n q → w = 1

omit [CharZero F] in
theorem torus_le_borel (A : Frame L) : A.T.incl.range ≤ borel A.P := by
  rw [A.torus]
  apply Subgroup.map_mono
  obtain ⟨f, hf⟩ := A.P.pair.2.2
  rintro _ ⟨x, rfl⟩
  exact ⟨rationalPoints.map f x, by rw [← hf]; exact Category.assoc x f.hom.hom _⟩

omit [CharZero F] in
theorem diff_mem_torus (hn : A.T.Carries A.T n w) (hm : A.T.Carries A.T m w) :
    m * n⁻¹ ∈ A.T.incl.range := by
  apply (A.faithful.2 _).mp
  have h : A.T.Carries A.T (m * n⁻¹) (w * w⁻¹) := hn.symm.trans hm
  rwa [mul_inv_cancel] at h

theorem Preserves.change_lift (h : A.Preserves n q) (hn : A.T.Carries A.T n w)
    (hm : A.T.Carries A.T m w) : A.Preserves m q := by
  intro g hg
  have ht := A.torus_le_borel (diff_mem_torus hn hm)
  have e : m * g * m⁻¹ = (m * n⁻¹) * (n * g * n⁻¹) * (m * n⁻¹)⁻¹ := by group
  rw [e, (borel A.P).mul_mem_cancel_right ((borel A.P).inv_mem ht),
    (borel A.P).mul_mem_cancel_left ht, h g hg]

theorem Identifies.trans (h : Identifies L n q r) (k : Identifies L m r s) :
    Identifies L (m * n) q s := by
  intro g
  rw [show m * n * g * (m * n)⁻¹ = m * (n * g * n⁻¹) * m⁻¹ by group, k, h]

theorem Identifies.symm (h : Identifies L n q r) : Identifies L n⁻¹ r q := by
  intro g
  rw [← h, show n * (n⁻¹ * g * n⁻¹⁻¹) * n⁻¹ = g by group]

theorem Identifies.conj_local (h : Identifies L n q r) (hn : A.T.Carries A.T n w)
    (hv : v ∈ A.localWeyl q) : w * v * w⁻¹ ∈ A.localWeyl r := by
  obtain ⟨x, hx, hxv⟩ := hv
  exact ⟨_, (h x).mpr hx, hn.symm.trans (hxv.trans hn)⟩

theorem Aligned.trans (h : A.Aligned q r w) (k : A.Aligned r s v) : A.Aligned q s (v * w) := by
  obtain ⟨n, hn, hi, hb⟩ := h
  obtain ⟨m, hm, hj, hc⟩ := k
  refine ⟨_, hn.trans hm, hi.trans hj, fun g hg => ?_⟩
  rw [show m * n * g * (m * n)⁻¹ = m * (n * g * n⁻¹) * m⁻¹ by group,
    hc _ ((hi g).mpr hg), hb g hg]

theorem Aligned.symm (h : A.Aligned q r w) : A.Aligned r q w⁻¹ := by
  obtain ⟨n, hn, hi, hb⟩ := h
  refine ⟨_, hn.symm, hi.symm, fun g hg => ?_⟩
  rw [← hb _ ((hi.symm g).mpr hg), show n * (n⁻¹ * g * n⁻¹⁻¹) * n⁻¹ = g by group]

theorem Aligned.galois (h : A.Aligned q r w) (H : A.Geometry) (σ : Gal F) :
    A.Aligned (σ • q) (σ • r) (A.T.gal σ * w * (A.T.gal σ)⁻¹) := by
  obtain ⟨n, hn, hi, hb⟩ := h
  refine ⟨_, hn.galois_conj σ, ?_, ?_⟩
  · intro g
    obtain ⟨y, rfl⟩ := MulAction.surjective σ g
    rw [← smul_inv', ← smul_mul', ← smul_mul', H.galois, H.galois, hi]
  · intro g hg
    obtain ⟨y, rfl⟩ := MulAction.surjective σ g
    rw [← smul_inv', ← smul_mul', ← smul_mul', A.rational, A.rational,
      hb y ((H.galois σ _ _).mp hg)]

theorem Aligned.unique (h : A.Aligned q r w) (k : A.Aligned q r v) (H : A.Geometry)
    (hr : r ∈ A.T.incl.range) (e : v * w⁻¹ ∈ A.localWeyl r) : v = w := by
  obtain ⟨n, hn, _, hb⟩ := h.symm.trans k
  obtain ⟨x, hx, hc⟩ := e
  exact mul_inv_eq_one.mp (H.rigid hr hx hc (hb.change_lift hn hc))

theorem Aligned.conj_local (h : A.Aligned q r w) (hv : v ∈ A.localWeyl q) :
    w * v * w⁻¹ ∈ A.localWeyl r := by
  obtain ⟨_, hn, hi, _⟩ := h
  exact hi.conj_local hn hv

theorem Geometry.galois_local (H : A.Geometry) (σ : Gal F) (hv : v ∈ A.localWeyl q) :
    A.T.gal σ * v * (A.T.gal σ)⁻¹ ∈ A.localWeyl (σ • q) := by
  obtain ⟨x, hx, hc⟩ := hv
  exact ⟨_, (H.galois σ q x).mpr hx, hc.galois_conj σ⟩

variable {a b : A.T.Target}

omit [CharZero F] in
theorem mem_of_represents (hq : A.T.Represents q a) : q ∈ A.T.incl.range := by
  obtain ⟨x, hx, _⟩ := hq
  exact ⟨_, hx⟩

omit [CharZero F] in
theorem has_representative (A : Frame L) (a : A.T.Target) : ∃ q, A.T.Represents q a := by
  obtain ⟨x, hx⟩ := A.geometric.2.2.2.2.1 a
  exact ⟨_, x, rfl, hx⟩

theorem Geometry.same (H : A.Geometry) (hq : A.T.Represents q a) (hr : A.T.Represents r a) :
    A.Aligned q r 1 := by
  obtain ⟨n, hn, he⟩ := A.lift hq hr A.T.weyl.one_mem rfl
  have h1 : A.Preserves 1 q := by intro g _; simp
  exact ⟨n, hn, H.conjugation (z := 1) (Subgroup.one_mem _) (he.trans (one_mul r).symm),
    h1.change_lift A.T.carries_one hn⟩

theorem Geometry.local_eq (H : A.Geometry) (hq : A.T.Represents q a) (hr : A.T.Represents r a) :
    A.localWeyl q = A.localWeyl r := by
  apply le_antisymm
  · intro w hw
    simpa using (H.same hq hr).conj_local hw
  · intro w hw
    simpa using (H.same hr hq).conj_local hw

theorem Aligned.change_points (h : A.Aligned q r w) (H : A.Geometry)
    {q' r' : Geom L.group} (hq : A.T.Represents q a) (hr : A.T.Represents r b)
    (hq' : A.T.Represents q' a) (hr' : A.T.Represents r' b) : A.Aligned q' r' w := by
  simpa only [one_mul, mul_one] using ((H.same hq' hq).trans h).trans (H.same hr hr')

theorem Geometry.local_fixes (H : A.Geometry) (hq : A.T.Represents q a)
    (hw : w ∈ A.localWeyl q) : w a = a := by
  obtain ⟨x, hx, hc⟩ := hw
  obtain ⟨y, hy, ht⟩ := A.lifts w ⟨x, hc⟩
  obtain ⟨t, he⟩ := diff_mem_torus hc hy
  obtain ⟨b, hb, hb'⟩ := hy.represents hq
  obtain ⟨c, hc', hc''⟩ := hq
  rw [← hb', ← hc'']
  apply (A.T.conorm_eq_iff A.geometric _ _).mpr
  refine ⟨t, ?_⟩
  change (A.T.incl t)⁻¹ * A.T.incl b * geomAut L.twist (A.T.incl t) = A.T.incl c
  have hf := H.fixed hx
  change x⁻¹⁻¹ * q * geomAut L.twist x⁻¹ = q at hf
  rw [he, hb, hc', mul_inv_rev, map_mul, ht]
  exact Eq.trans (by group) hf

theorem Geometry.correct (H : A.Geometry) (hq : q ∈ A.T.incl.range) (hr : r ∈ A.T.incl.range)
    (hn : A.T.Carries A.T n w) (hi : Identifies L n q r) :
    ∃ v, A.Aligned q r v ∧ v * w⁻¹ ∈ A.localWeyl r := by
  obtain ⟨x, hx, v, hc, hb⟩ := H.adjust hq hr hn hi
  have hx' : Identifies L x r r :=
    H.conjugation (z := 1) (Subgroup.one_mem _) ((H.fixed hx).trans (one_mul r).symm)
  refine ⟨v * w, ⟨_, hn.trans hc, hi.trans hx', hb⟩, ?_⟩
  rw [mul_inv_cancel_right]
  exact ⟨x, hx, hc⟩

theorem Aligned.weyl (h : A.Aligned q r w) : w ∈ A.T.weyl := by
  obtain ⟨n, hn, _⟩ := h
  exact ⟨_, hn⟩

theorem Aligned.based (h : A.Aligned q r w) (hq : A.T.Represents q a) (hr : A.T.Represents r b)
    (he : w a = b) : ∃ n, A.T.Carries A.T n w ∧ A.Based n 1 q r := by
  obtain ⟨m, hm, hf⟩ := A.lift hq hr h.weyl he
  obtain ⟨n, hn, _, hb⟩ := h
  refine ⟨m, hm, by rwa [one_smul], fun g hg => ?_⟩
  rw [one_smul]
  exact hb.change_lift hn hm g hg

end MW.Frame
end Langlands.Stabilization.TwistedElliptic
