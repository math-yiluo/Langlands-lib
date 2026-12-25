import Langlands.Stabilization.StandardModel.LiftedPacket

/-! # From relative labels to the two lifted expansions -/

noncomputable section
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel

open Langlands.Stabilization.Global

universe t r p y

namespace LiftedPacket

variable {H : Type} [Group H] [TopologicalSpace H]
    {M : HaarData H} {Q : Submodule ℂ (H → ℂ)} (P : LiftedPacket.{t,r,p,y} M Q)

/-- The chosen lift lies in the central subgroup exactly when its R-coordinate
is trivial: the central subgroup is the kernel of `project`, and an element
conjugate to `1` equals `1`. -/
private theorem trivial (π : P.Pi) (r : P.R) :
    (P.basis (P.triple π r)).lift ∈ (P.basis (P.triple π r)).Z ↔ r = 1 := by
  rw [← P.kernel, MonoidHom.mem_ker]
  have h := P.orbit π r
  constructor
  · intro e
    rw [e] at h
    exact isConj_one_right.mp h
  · intro e
    rw [e] at h ⊢
    exact isConj_one_left.mp h

/-- On each Levi fibre, the base label divided by the pairing is trivial on the
kernel of `image`, so it descends to a character `ε` of the R-group, and every
label factors as `ε ∘ image` times the pairing times the R-eigencharacter. -/
private theorem descend (h : P.RelativeLabels) (π : P.Pi) :
    ∃ ε : P.R →* ℂˣ, ∀ j s,
      P.label π j s = ε (P.image s) * P.pair π s * P.eigen π j (P.image s) := by
  obtain ⟨j₀, hker, he⟩ := h π
  let δ := P.label π j₀ / P.pair π
  have hk : P.image.ker ≤ δ.ker := by
    intro s hs
    change P.label π j₀ s / P.pair π s = 1
    exact div_eq_one.mpr (hker s hs)
  refine ⟨P.image.liftOfSurjective P.onto ⟨δ, hk⟩, ?_⟩
  intro j s
  rw [he j s, MonoidHom.liftOfRightInverse_comp_apply]
  change _ = P.label π j₀ s / P.pair π s * P.pair π s * _
  rw [div_mul_cancel]

/-- The scalar `phase` factors out of the trace of the normalized intertwiner,
by the scalar clause of `OperatorTraceLinearityStatement` and the trace class
property of the lifted operator. -/
private theorem twist_value (h : OperatorTraceLinearityStatement.{y}) (π : P.Pi)
    (r : P.R) (f : Q) : P.twisted π r f = (P.phase π r).val * P.theta π r f := by
  unfold twisted theta LiftedTrace.value
  dsimp only
  rw [ContinuousLinearMap.smul_comp]
  exact (h _).2.2 _ _ ((P.basis (P.triple π r)).traceClass f)

/-- A complex character of the R-group takes only the values `1` and `-1`,
since every element of the R-group squares to `1`. -/
private theorem sign (ε : P.R →* ℂˣ) (r : P.R) : ε r = 1 ∨ ε r = -1 := by
  have e : (ε r).val ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, P.square, map_one, Units.val_one]
  exact (sq_eq_one_iff.mp e).imp (fun h => Units.ext h) (fun h => Units.ext h)

end LiftedPacket

/-- Proof of `LiftedPacketStatement`: the central lift criterion, and the
operator and endoscopic expansions in the lifted traces with a sign character
on each Levi fibre. -/
theorem liftedPacket : LiftedPacketStatement.{t,r,p,y} := by
  intro h H _ _ M Q P
  refine ⟨P.trivial, ?_⟩
  intro hspec hlab
  choose ε he using P.descend hlab
  refine ⟨ε, fun π => P.sign (ε π), ?_⟩
  intro s f
  constructor
  · apply Finset.sum_congr rfl
    intro π _
    rw [P.twist_value h, LiftedPacket.coeff, mul_assoc]
  · apply Finset.sum_congr rfl
    intro π _
    rw [LiftedPacket.coeff, mul_assoc, mul_assoc, ← P.twist_value h, hspec,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [he π j s, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc]

end Langlands.Stabilization.StandardModel
