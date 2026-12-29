import Langlands.TraceFormula.Local.ConstantTerm.OrbitalProof

/-! # Pointwise comparison of two normalized constant terms -/

namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer

universe u v w z

/-- At a point with matching orbital data, both constant terms give the same Levi
orbital integral, even if the radicals and compact subgroups differ. -/
theorem constantTermIndependence : ConstantTermIndependenceStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C P Q hi hj dg _ dm _ p A H l r
    e he hp hl hr a b hP hQ heq ω hω hU hV f hf hs hint
  have heQ : ∀ x : A, (e x).val = Q.i x.val := hi ▸ he
  have hrQ : H ≤ B.centralizer (Q.j p) := hj ▸ hr
  have horbit : weightedOrbit B (Q.j p) hrQ ω f = weightedOrbit B (P.j p) hr ω f := by
    revert hrQ
    rw [← hj]
    exact fun _ => rfl
  let d : ℂ := (NNReal.sqrt (P.modulus p) : ℂ) * (a : ℂ)
  have hd : d = 1 * (NNReal.sqrt (Q.modulus p) : ℂ) * (b : ℂ) := by
    rw [one_mul]
    unfold d
    exact_mod_cast heq
  have hleft := constantTermOrbital P dg dm p A H l r e he hp hl hr a d 1 hP
    (by rw [one_mul]) ω hω hU f hf hs hint
  have hright := constantTermOrbital Q dg dm p A H l r e heQ hp hl hrQ b d 1 hQ
    hd ω hω hV f hf hs (by rw [horbit]; exact hint)
  rw [one_mul] at hleft
  rw [one_mul, ← hi] at hright
  refine hleft.trans (Eq.trans ?_ hright.symm)
  unfold orbital
  rw [horbit]

end Langlands.TraceFormula.Local.ConstantTerm
