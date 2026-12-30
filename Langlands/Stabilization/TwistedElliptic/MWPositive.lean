import Langlands.Stabilization.TwistedElliptic.MWChambers
import Langlands.Stabilization.TwistedElliptic.StableIndexCount

/-! # The unique positive representative and the three tests for conjugacy -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.TwistedElliptic.MW
open GroupScheme GaloisH1 Centralizer MW.Frame
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : Frame L} {D : TwistedInnerForm θ L}
  {q r : Geom L.group} {v w z : MulAut A.T.Target}

theorem Frame.Aligned.unique_coset (h : A.Aligned q r w) (k : A.Aligned q r v)
    (H : A.Geometry) (hr : r ∈ A.T.incl.range)
    (hw : w * z⁻¹ ∈ A.localWeyl r) (hv : v * z⁻¹ ∈ A.localWeyl r) : v = w := by
  apply h.unique k H hr
  simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using
    (A.localWeyl r).mul_mem hv ((A.localWeyl r).inv_mem hw)

namespace Raw
variable {p s t : Raw A D}

omit [CharZero F] in
theorem eq_of_data (h : p.mu = s.mu) (k : ∀ σ, p.ω σ = s.ω σ) : p = s := by
  have e : p.ω = s.ω := funext k
  cases p
  cases s
  cases h
  cases e
  rfl

/-- The geometric positive system can be tested at one lift of the coinvariant. -/
theorem positive_iff (H : A.Geometry) (hq : A.T.Represents q p.mu) :
    p.Positive ↔ ∀ σ : Gal F, A.Aligned (σ • q) q (p.ω σ) := by
  constructor
  · intro h σ
    obtain ⟨n, hn, he, hb⟩ := h q hq σ
    refine ⟨n, hn, H.conjugation (D.z_central σ) he, ?_⟩
    intro g hg
    obtain ⟨x, rfl⟩ := MulAction.surjective σ g
    rw [hb x ((H.galois σ q x).mp hg), A.rational]
  · intro h r hr σ
    obtain ⟨n, hn, he⟩ := p.transport r hr σ
    obtain ⟨m, hm, _, hb⟩ := (h σ).change_points H (hq.galois σ) hq (hr.galois σ) hr
    refine ⟨n, hn, he, fun g hg => ?_⟩
    exact (hb.change_lift hm hn _ ((H.galois σ r g).mpr hg)).trans (A.rational σ g)

variable (p) in
theorem corrected_exists (H : A.Geometry) (hq : A.T.Represents q p.mu) (σ : Gal F) :
    ∃ w, A.Aligned (σ • q) q w ∧ w * (p.ω σ)⁻¹ ∈ A.localWeyl q := by
  obtain ⟨n, hn, he⟩ := p.transport q hq σ
  exact H.correct (mem_of_represents (hq.galois σ)) (mem_of_represents hq) hn
    (H.conjugation (D.z_central σ) he)

section Correction
variable {c : Gal F → MulAut A.T.Target}
  (hc : ∀ σ : Gal F, A.Aligned (σ • q) q (c σ) ∧ c σ * (p.ω σ)⁻¹ ∈ A.localWeyl q)
include hc

theorem corrected_locallyConstant (H : A.Geometry) (hq : A.T.Represents q p.mu) :
    IsLocallyConstant c := by
  have hL := L.quasiSplit.isConnectedReductive
  let := hL.smooth
  let := hL.isAffineHom
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  filter_upwards [p.continuous.eventually_eq σ,
    (StableIndexCount.smul_locallyConstant L.group q).eventually_eq σ] with τ hw he
  obtain ⟨hτ, hτ'⟩ := hc τ
  change τ • q = σ • q at he
  rw [he] at hτ
  rw [hw] at hτ'
  exact (hc σ).1.unique_coset hτ H (mem_of_represents hq) (hc σ).2 hτ'

theorem corrected_cocycle (H : A.Geometry) (hq : A.T.Represents q p.mu) (σ τ : Gal F) :
    c (σ * τ) = c σ * A.T.gal σ * c τ * (A.T.gal σ)⁻¹ := by
  have ha := ((hc τ).1.galois H σ).trans (hc σ).1
  rw [← mul_smul, ← mul_assoc, ← mul_assoc] at ha
  apply ha.unique_coset (hc (σ * τ)).1 H (mem_of_represents hq) _ (hc (σ * τ)).2
  have hd := (hc σ).1.conj_local (H.galois_local σ (hc τ).2)
  rw [p.cocycle]
  convert (A.localWeyl q).mul_mem hd (hc σ).2 using 1; group

theorem corrected_fixes (H : A.Geometry) (hq : A.T.Represents q p.mu) (σ : Gal F) :
    c σ (σ • p.mu) = A.T.centralTwist D σ * p.mu := by
  have hd := hc σ
  have hw := A.localWeyl_le q hd.2
  obtain ⟨n, hn⟩ := hw
  have hz := hn.centralTwist D A.geometric A.geometric σ
  have e : c σ = (c σ * (p.ω σ)⁻¹) * p.ω σ := by group
  calc
    _ = (c σ * (p.ω σ)⁻¹) (p.ω σ (σ • p.mu)) :=
      congrArg (fun f : MulAut A.T.Target => f (σ • p.mu)) e
    _ = _ := by rw [p.fixes, map_mul, hz, H.local_fixes hq hd.2]
end Correction

/-- A raw cocycle admits a unique positive representative in its pointwise local cosets. -/
theorem unique_positive (H : A.Geometry) (p : Raw A D) :
    ∃! t : Parameter A D, p.SameCosets t.val := by
  obtain ⟨q, hq⟩ := A.has_representative p.mu
  choose c hc using p.corrected_exists H hq
  let t : Raw A D := ⟨p.mu, c, fun σ => (hc σ).1.weyl,
    corrected_locallyConstant hc H hq, corrected_cocycle hc H hq, corrected_fixes hc H hq⟩
  have ht : t.Positive := (positive_iff (p := t) H hq).mpr fun σ => (hc σ).1
  refine ⟨⟨t, ht⟩, ⟨rfl, fun r hr σ => ?_⟩, ?_⟩
  · rw [H.local_eq hr hq]
    exact (hc σ).2
  · intro s hs
    apply Subtype.ext
    refine eq_of_data (p := s.val) (s := t) hs.1.symm ?_
    intro σ
    have hqs : A.T.Represents q s.val.mu := hs.1 ▸ hq
    have ha := (positive_iff H hqs).mp s.property σ
    exact (hc σ).1.unique_coset ha H (mem_of_represents hq) (hc σ).2 (hs.2 q hq σ)

/-- Intertwining after the chamber correction follows by comparing both composites
in the same local coset at the target. -/
theorem intertwines (H : A.Geometry) (hp : p.Positive) (ht : t.Positive)
    (hq : A.T.Represents q p.mu) (hr : A.T.Represents r t.mu)
    (hw : p.Carries s w) (hs : s.SameCosets t)
    (hv : A.Aligned q r v) (hd : v * w⁻¹ ∈ A.localWeyl r) (σ : Gal F) :
    v * p.action σ = t.action σ * v := by
  have hq' := (positive_iff H hq).mp hp σ
  have hr' := (positive_iff H hr).mp ht σ
  have h1 := hq'.trans hv
  have h2 := (hv.galois H σ).trans hr'
  have hsr : A.T.Represents r s.mu := hs.1.symm ▸ hr
  have hd' := hr'.conj_local (H.galois_local σ hd)
  have hσ := ((A.localWeyl r).mul_mem hd' (hs.2 r hsr σ))
  have e : t.ω σ * (A.T.gal σ * v * (A.T.gal σ)⁻¹) * (v * p.ω σ)⁻¹ ∈ A.localWeyl r := by
    rw [((p.carries_iff s w).mp hw).2.2 σ] at hσ
    convert (A.localWeyl r).mul_mem hσ ((A.localWeyl r).inv_mem hd) using 1; group
  have eq := h1.unique h2 H (mem_of_represents hr) e
  change v * (p.ω σ * A.T.gal σ) = t.ω σ * A.T.gal σ * v
  rw [← mul_assoc, ← eq]
  group

theorem based_of_modulo (H : A.Geometry) (hp : p.Positive) (ht : t.Positive)
    (h : p.ConjugateModulo t) : p.BasedConjugate t := by
  obtain ⟨s, ⟨w, hw⟩, hs⟩ := h
  obtain ⟨q, hq⟩ := A.has_representative p.mu
  obtain ⟨r, hr⟩ := A.has_representative t.mu
  have he := hw.2.1.trans hs.1
  obtain ⟨n, hn, hnr⟩ := A.lift hq hr hw.1 he
  have hi := H.conjugation (z := 1) (Subgroup.one_mem _) (hnr.trans (one_mul r).symm)
  obtain ⟨v, hv, hd⟩ := H.correct (mem_of_represents hq) (mem_of_represents hr) hn hi
  have he' : v p.mu = t.mu := by
    have h0 := H.local_fixes hr hd
    rw [← he] at h0
    change v (w.symm (w p.mu)) = _ at h0
    rwa [MulEquiv.symm_apply_apply, he] at h0
  refine ⟨v, ⟨hv.weyl, he', intertwines H hp ht hq hr hw hs hv hd⟩, ?_⟩
  intro q' r' hq' hr'
  exact (hv.change_points H hq hr hq' hr').based hq' hr' he'

theorem modulo_of_conjugate (h : p.Conjugate t) : p.ConjugateModulo t := by
  refine ⟨t, h, rfl, fun r _ σ => ?_⟩
  rw [mul_inv_cancel]
  exact (A.localWeyl r).one_mem

theorem criteria (H : A.Geometry) (p t : Parameter A D) :
    (p.val.Conjugate t.val ↔ p.val.BasedConjugate t.val) ∧
    (p.val.Conjugate t.val ↔ p.val.ConjugateModulo t.val) := by
  have h := based_of_modulo H p.property t.property
  have k : p.val.BasedConjugate t.val → p.val.Conjugate t.val := by
    rintro ⟨v, hv, _⟩
    exact ⟨v, hv⟩
  exact ⟨⟨fun e => h (modulo_of_conjugate e), k⟩, ⟨modulo_of_conjugate, fun e => k (h e)⟩⟩

end Raw
end Langlands.Stabilization.TwistedElliptic.MW
