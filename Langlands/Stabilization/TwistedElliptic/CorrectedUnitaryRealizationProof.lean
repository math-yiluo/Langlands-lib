import Langlands.Stabilization.TwistedElliptic.CorrectedUnitaryRealization
import Langlands.Stabilization.TwistedElliptic.CorrectedUnitaryDetectionProof
import Langlands.Stabilization.TwistedElliptic.CorrectedMeasuresProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportProof
import Langlands.Stabilization.TwistedElliptic.MWFrame

/-! # The trivial orbital character and the additional class -/

noncomputable section
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open Global Corrected Corrected.Unitary
open Langlands.Stabilization.Descent.UnitaryOrbit (Chart)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Corrected.Unitary

variable {C : Chart} {J : MW.Frame C.L} {Q : Set (EllipticEndoscopy C.L)}
  {ha : EndoscopicAutomorphismStatement.{0}}

/-- Realize the link without changing any supplied measure or the signed trial. -/
theorem Trial.realize {s : Trial C} (hs : s.Signed) (H : Indexing C.hG C.D 1 J Q ha)
    (N : StableMeasures C.hG C.θ) (m : (B : Q) → Measures C.hG C.D 1 J B.val ha) :
    ∃ e : Realization s, e.J = J ∧ e.Q = Q ∧ e.N = N ∧ HEq e.m m := by
  obtain ⟨R, _, _, h⟩ := H.realize (one C)
  let κ : Kappa.Matching (one C) R 1 := ⟨1, fun _ _ _ => rfl⟩
  obtain ⟨A, a, hr, hm, B, z, hl⟩ := h κ
  let v := Lift.mk (one C) R κ A a hr hm
  let y : Extra C.hG C.D 1 J B.val ha := ⟨z, v, uncovered C J a.X a.prenorm, hl⟩
  have hp := (correctedMeasures C.hG C.D C.regular 1 J Q ha H).2 s.M N m
  let e : Realization s := ⟨ha, J, Q, H, N, m, hp, v, rfl, rfl, B, y, hl,
    (hs N R).1, (hs N R).2⟩
  exact ⟨e, rfl, rfl, rfl, HEq.rfl⟩

/-- A comparison on a specified matched family gives a test case for that
very choice of source and target measures. -/
theorem Trial.testCase {s : Trial C} (hs : s.Signed) (H : Indexing C.hG C.D 1 J Q ha)
    {N : StableMeasures C.hG C.θ} {m : (B : Q) → Measures C.hG C.D 1 J B.val ha}
    {g : (B : Q) → B.val.FunctionSpace C.D} (hm : Matched N m s.f g)
    (hc : Comparison s.M N m s.f g s.Γ) : ∃ e : Realization s, e.TestCase := by
  obtain ⟨e, rfl, rfl, rfl, h⟩ := Trial.realize hs H N m
  obtain rfl := eq_of_heq h
  exact ⟨e, e.testCase_of_comparison g hm hc⟩

end Corrected.Unitary

theorem correctedUnitaryRealization : CorrectedUnitaryRealizationStatement := by
  intro C
  refine ⟨MW.Splitting.frame C.L, EndoscopicPartition.exists_system endoscopicTransport C.D 1, ?_⟩
  intro J Q ha H V hV
  obtain ⟨⟨N⟩, h⟩ := correctedUnitaryDetection C
  obtain ⟨s, hu, hd, hs⟩ := h V hV
  obtain ⟨m⟩ := (correctedMeasures C.hG C.D C.regular 1 J Q ha H).1
  obtain ⟨e, hj, hq, -⟩ := Trial.realize hs H N m
  exact ⟨s, e, hu, hd, hs, hj, hq, e.indices.disjoint e.B e.z, e.zero_fails⟩

end Langlands.Stabilization.TwistedElliptic
