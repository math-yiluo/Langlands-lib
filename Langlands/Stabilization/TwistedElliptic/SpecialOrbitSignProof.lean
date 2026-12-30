import Langlands.Stabilization.TwistedElliptic.SpecialOrbitNeutral
import Langlands.Stabilization.TwistedElliptic.OrbitalSignReduction
import Langlands.Stabilization.TwistedElliptic.NeutralReductiveProof
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelUniqueProof

/-! # Local signs on a special orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer GaloisPointComparison OrbitalSign

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- Both kinds of local sign are constant along the enlarged inner group orbit. -/
theorem specialOrbitSign : SpecialOrbitSignStatement.{u} := by
  intro F _ _ G hG θ L D q M R P _ _ _ hD Y x hx c d
  obtain ⟨g, rfl⟩ := Quotient.exists_rep c
  obtain ⟨h, rfl⟩ := Quotient.exists_rep d
  let a (g : AdelicGroupPoints F Y.B) := Y.orbitSpace hD.1 hx (Y.orbitMap x g)
  have ht (g : AdelicGroupPoints F Y.B) : P.IsTransporter D (P.endpoint D (a g)) (Y.acts x g) :=
    (((hD.2.2 (a g)).2 (Y.acts x g) rfl).1 _).mpr rfl
  have hb : P.IsTransporter D (P.endpoint D (a h)) (Y.acts (Y.acts x g) (g⁻¹ * h)) := by
    rw [Y.acts_acts, mul_inv_cancel_left]
    exact ht h
  constructor
  · intro v e he
    let : CharZero (FiniteCompletion F v) :=
      charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
    obtain ⟨hp, hi⟩ := SpecialOrbit.projected_neutral (K := FiniteCompletion F v)
      hG (g⁻¹ * h) (ht g) hb (adeleProjection F (.inr v))
    unfold finite at he
    obtain ⟨e', he'⟩ := exists_hasFiniteSign neutralReductive
      (hG.baseChange_fieldPoint (baseMap F (FiniteCompletion F v))) (hp he.choose_spec.1)
    have hh := HasFiniteSign.eq_of_iso quasiSplitInnerFormModelUnique he he' (fun _ _ => hi)
    rw [hh]
    exact he'
  · intro w e he
    let : CharZero w.val.Completion :=
      charZero_of_injective_algebraMap (algebraMap F w.val.Completion).injective
    obtain ⟨hp, hi⟩ := SpecialOrbit.projected_neutral (K := w.val.Completion)
      hG (g⁻¹ * h) (ht g) hb (adeleProjection F (.inl w.val))
    unfold real at he
    obtain ⟨e', he'⟩ := exists_hasRealSign neutralReductive
      (hG.baseChange_fieldPoint (baseMap F w.val.Completion)) (hp he.choose_spec.1)
      (InfinitePlace.Completion.ringEquivRealOfIsReal w.property)
    have hh := HasRealSign.eq_of_iso quasiSplitInnerFormModelUnique he he' (fun _ _ => hi)
    rw [hh]
    exact he'

end Langlands.Stabilization.TwistedElliptic
