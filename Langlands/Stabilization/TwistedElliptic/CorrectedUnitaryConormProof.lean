import Langlands.Stabilization.TwistedElliptic.CorrectedUnitaryConorm
import Langlands.Stabilization.TwistedElliptic.CorrectedOrbitIsolationProof
import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleReduction
import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleMarkedTorus
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.Stabilization.TwistedElliptic.AmbientToriProof
import Langlands.Stabilization.TwistedElliptic.SpecialIndexReductionProof

/-! # Comparison of geometric conorms and source orbits -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Endoscopy GaloisH1 Corrected Corrected.Unitary
open Langlands.Stabilization.Descent.UnitaryOrbit (Chart)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

universe u

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable {T S : EndoscopicTorus L} {p q : TwistedElliptic.Geom L.group} {c : T.Target} {d : S.Target}

/-- The argument of `AdmissibleTriple.conj_of_conorm` needs only the two
geometric tori and the representatives of their marks. -/
theorem conj_of_carries (hT : T.Geometric) (hS : S.Geometric)
    (hp : T.Represents p c) (hq : S.Represents q d) {x : TwistedElliptic.Geom L.group}
    {w : T.Target ≃* S.Target} (hx : T.Carries S x w) (hc : w c = d) :
    ∃ y : TwistedElliptic.Geom L.group, (geomChart L.twist).conj y p = q ∧ T.Carries S y⁻¹ w := by
  obtain ⟨b, hb⟩ := (ambientTori T S hT hS).2 x w hx
  have hu := hx.incl_mul b
  generalize S.incl b * x = z at hb hu
  obtain ⟨s, hs, hsc⟩ := hu.represents hp
  obtain ⟨t, ht, htc⟩ := hq
  obtain ⟨a, ha⟩ := (S.conorm_eq_iff hS s t).mp (by rw [hsc, htc, hc])
  refine ⟨z⁻¹ * S.incl a, ?_, ?_⟩
  · change (S.incl a)⁻¹ * S.incl s * geomAut L.twist (S.incl a) = S.incl t at ha
    change (z⁻¹ * S.incl a)⁻¹ * p * geomAut L.twist (z⁻¹ * S.incl a) = q
    rw [hs, ht] at ha
    rw [← ha, map_mul, map_inv, hb]
    group
  · have h := hu.incl_mul a⁻¹
    rw [map_inv] at h
    rw [mul_inv_rev, inv_inv]
    exact h

/-- A transporter of two toral points can be adjusted to give a map of
quotient tori sending the first mark to the second. -/
theorem carries_of_conj (hT : T.Geometric) (hS : S.Geometric)
    (hp : T.Represents p c) (hq : S.Represents q d) {y : TwistedElliptic.Geom L.group}
    (hy : (geomChart L.twist).conj y p = q) :
    ∃ (w : T.Target ≃* S.Target) (x : TwistedElliptic.Geom L.group), T.Carries S x w ∧ w c = d := by
  obtain ⟨g, hg, w, hx⟩ := (ambientTori T S hT hS).1 p q y
    ⟨hp.choose, hp.choose_spec.1⟩ ⟨hq.choose, hq.choose_spec.1⟩ hy
  refine ⟨w, _, hx, ?_⟩
  have he : (geomChart L.twist).conj (y * g) p = q := by
    rw [TwistedSpace.conj_mul, hy, SpecialIndexProof.conj_of_mem_I L hg]
  generalize y * g = z at he hx
  obtain ⟨b, hb⟩ := (ambientTori T S hT hS).2 z⁻¹ w hx
  obtain ⟨s, hs, hsc⟩ := (hx.incl_mul b).represents hp
  obtain ⟨t, ht, htc⟩ := hq
  rw [← hsc, ← htc]
  refine (S.conorm_eq_iff hS s t).mpr ⟨b, ?_⟩
  change (S.incl b)⁻¹ * S.incl s * geomAut L.twist (S.incl b) = S.incl t
  change z⁻¹ * p * geomAut L.twist z = q at he
  rw [hs, ht]
  nth_rw 2 [← hb]
  rw [map_mul, map_inv]
  calc
    _ = z⁻¹ * p * geomAut L.twist z := by group
    _ = _ := he

end EndoscopicTorus

namespace EllipticEndoscopy

/-- Move a conjugator of toral points into the normalizer by left
multiplication within the stable centralizer. -/
theorem adjust_mark (B : EllipticEndoscopy L) (c d : B.I.T.Target)
    (m : Geom B.M.group) (hm : m * B.M.incl c * m⁻¹ = B.M.incl d) :
    ∃ h ∈ B.stableGroup (B.M.incl d), ∃ r ∈ B.I.Weyl, r c = d ∧
      ∀ a, h * m * B.M.incl a * (h * m)⁻¹ = B.M.incl (r a) := by
  have ht := AdmissibleTriple.markedTorus B
  obtain ⟨h, hh, r, hr⟩ := ht.2.2.2.2.2 d c m hm
  have hw := ((endoscopicWeyl B.I.T B.geometric B.orbits).2 B.D.κ B.system).2.2 B.H r
  refine ⟨h, hh, r, hw.mpr ⟨_, hr⟩, ?_, hr⟩
  apply B.M.incl_injective
  have he : h * m * B.M.incl c * (h * m)⁻¹ = h * (m * B.M.incl c * m⁻¹) * h⁻¹ := by group
  rw [← hr, he, hm, ht.2.2.1 _ h hh, mul_inv_cancel_right]

end EllipticEndoscopy

namespace Corrected.Unitary

variable (C : Chart) (B : EllipticEndoscopy C.L)

/-- All the marks are in one orbit under the finite ambient Weyl group. -/
theorem finite_identityMarks : (identityMarks C B).Finite := by
  by_cases h : (identityMarks C B).Nonempty
  · obtain ⟨c, x, hx⟩ := h
    have : Finite B.I.T.weyl := (endoscopicWeyl B.I.T B.geometric B.orbits).1.1
    refine (Set.finite_range fun w : B.I.T.weyl => w.val c).subset ?_
    rintro d ⟨y, hy⟩
    have he : (geomChart C.L.twist).conj (x * y⁻¹) (C.D.translate x (geometricPoint 1)) =
        C.D.translate y (geometricPoint 1) := by
      rw [TwistedInnerForm.translate, ← TwistedSpace.conj_mul, inv_mul_cancel_left]
      rfl
    obtain ⟨w, z, hz, hw⟩ := EndoscopicTorus.carries_of_conj B.geometric B.geometric hx hy he
    exact ⟨⟨w, z, hz⟩, hw⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.finite_empty

/-- A link transports the condition of lying over the unitary identity.
Geometric conjugacy alone suffices on the endoscopic side. -/
theorem link_over_iff {A : EllipticEndoscopy C.L} {a : A.M.FPoints C.D}
    {p : B.M.FPoints C.D} {q : Geom C.L.group} {c : A.I.T.Target}
    (hq : A.I.T.Represents q c) (ha : a.val = A.M.incl c) (hl : A.Links B C.D a p) :
    OverIdentity C B p ↔ ∃ x, C.D.translate x (geometricPoint 1) = q := by
  obtain ⟨w, hw, e, ⟨y, hy⟩, z, hz, _⟩ := hl
  obtain ⟨t, ht⟩ := hw.geometric
  rw [ha, hy] at hz
  have he : (z * y) * B.M.incl (w c) * (z * y)⁻¹ = p.val := by
    calc
      _ = z * (y * B.M.incl (w c) * y⁻¹) * z⁻¹ := by group
      _ = _ := by rw [← hz]; group
  constructor
  · rintro ⟨d, ⟨x, hx⟩, u, hu⟩
    have hm : (u * (z * y)) * B.M.incl (w c) * (u * (z * y))⁻¹ = B.M.incl d := by
      calc
        _ = u * ((z * y) * B.M.incl (w c) * (z * y)⁻¹) * u⁻¹ := by group
        _ = _ := by rw [he, ← hu]; group
    obtain ⟨_, _, r, hr, hc, _⟩ := B.adjust_mark _ _ _ hm
    have hr' := ((endoscopicWeyl B.I.T B.geometric B.orbits).2 B.D.κ B.system).2.1 hr
    obtain ⟨l, hl⟩ := hr'
    obtain ⟨s, hs, _⟩ := EndoscopicTorus.conj_of_carries A.geometric B.geometric hq hx
      (w := w.trans r) (ht.trans hl) hc
    refine ⟨s * x, ?_⟩
    rw [TwistedInnerForm.translate, mul_inv_rev, TwistedSpace.conj_mul, ← TwistedInnerForm.translate,
      ← hs, ← TwistedSpace.conj_mul, mul_inv_cancel, SpecialIndexProof.conj_one]
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs, _⟩ := EndoscopicTorus.conj_of_carries A.geometric B.geometric hq
      (ht.represents hq) ht rfl
    refine ⟨w c, ⟨s⁻¹ * x, ?_⟩, (z * y)⁻¹, by rw [inv_inv, he]⟩
    rw [TwistedInnerForm.translate, mul_inv_rev, inv_inv, TwistedSpace.conj_mul,
      ← TwistedInnerForm.translate, hx, hs]
    exact ht.represents hq

/-- Geometric translation in the quasi-split chart gives stable conjugacy at
this source because its stable centralizer is full. -/
theorem lift_over_iff (v : Lift (hG := C.hG) C.D 1) :
    (∃ y, C.D.translate y (geometricPoint 1) = v.a.X.point) ↔
      StablyConjugate C.hG C.θ 1 v.p.val := by
  rw [← v.a.point]
  constructor
  · rintro ⟨y, hy⟩
    have he : (geomChart C.L.twist).conj (y⁻¹ * v.a.x) (C.D.phi (geometricPoint 1)) =
        C.D.phi (geometricPoint v.p.val) := by
      rw [TwistedSpace.conj_mul, ← TwistedInnerForm.translate, hy, TwistedInnerForm.translate,
        ← TwistedSpace.conj_mul, inv_mul_cancel, SpecialIndexProof.conj_one]
    obtain ⟨x, hx⟩ := (geomIso C.D.groupIso).surjective (y⁻¹ * v.a.x)
    apply stablyConjugate_of_full (x := x) C.geomStable_eq_full
    apply PrenormTransport.phi_injective C.D
    rw [PrenormTransport.phi_endpoint, hx, he]
  · rintro ⟨x, hx, _⟩
    refine ⟨v.a.x * (geomIso C.D.groupIso x)⁻¹, ?_⟩
    rw [TwistedInnerForm.translate, mul_inv_rev, inv_inv, TwistedSpace.conj_mul,
      ← PrenormTransport.phi_endpoint, hx]
    rfl

end Corrected.Unitary

theorem correctedUnitaryConorm : CorrectedUnitaryConormStatement := by
  intro C B
  refine ⟨finite_identityMarks C B, fun p => ⟨?_, ?_⟩⟩
  · intro U hu hp
    obtain ⟨x, hx⟩ := (link_over_iff C B U.represents rfl hu).mp hp
    exact C.missed _ U.pair.base.special x hx
  · intro v hv
    exact (link_over_iff C B v.a.represents rfl hv).trans (lift_over_iff C v)

end Langlands.Stabilization.TwistedElliptic
