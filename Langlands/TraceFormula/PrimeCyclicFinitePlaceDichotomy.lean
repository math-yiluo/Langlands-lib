import Langlands.TraceFormula.LocalCyclicProductCoordinates
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison

/-! # Local types in a cyclic number-field extension of prime degree -/

noncomputable section

universe u

open NumberField IsDedekindDomain
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField FiniteExtension

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 1400000

/-- At a finite place of a prime-degree cyclic extension, the local algebra is
cyclically split with degree-one factors, or there is a unique upper place of
the full degree. -/
def PrimeCyclicFinitePlaceDichotomyStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l : ℕ), l.Prime →
    IsCyclicAlgebra σ l → ∀ v : Langlands.Global.FinitePlace K,
      (IsCyclicShiftSplit K L (v.adicCompletion K) σ l ∧
        ∀ q : FinitePlacesAbove L v, Module.finrank (v.adicCompletion K) (q.1.adicCompletion L) = 1) ∨
      (∃ q : FinitePlacesAbove L v, (∀ q', q' = q) ∧
        Module.finrank (v.adicCompletion K) (q.1.adicCompletion L) = l)

theorem primeCyclicFinitePlaceDichotomy : PrimeCyclicFinitePlaceDichotomyStatement.{u} := by
  intro K L _ _ _ _ _ _ σ l hl hσ v
  let : Algebra (v.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr v)) :=
    LocalBaseChangeAlgebra.algebra K L (.inr v)
  obtain ⟨q, m, d, τ, c, hlen, hτ, _, _, hstep, hlast, _⟩ :=
    exists_localCyclicProductCoordinates K L v σ l hσ
  have hdvd : d ∣ l := ⟨m + 1, hlen.trans (Nat.mul_comm _ _)⟩
  rcases hl.eq_one_or_self_of_dvd d hdvd with hd | hd
  · have hfin : Module.finrank (v.adicCompletion K) (q.1.adicCompletion L) = 1 := hτ.2.1.trans hd
    have hτ₁ : τ = 1 := orderOf_eq_one_iff.mp (hτ.2.2.2.1.trans hd)
    rw [hd, mul_one] at hlen
    subst l
    let e := degreeOneCompletionEquiv v q hfin
    let s := c.trans (AlgEquiv.piCongrRight fun _ => e.symm)
    have hsplit : IsCyclicShiftSplit K L (v.adicCompletion K) σ (m + 1) := by
      refine ⟨s, fun x => funext fun i => ?_⟩
      change e.symm (c (localGalois K L σ (.inr v) x) i) = e.symm (c x (finRotate (m + 1) i))
      apply congrArg e.symm
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [finRotate_last, hlast, hτ₁, AlgEquiv.one_apply]
      · have hj : finRotate (m + 1) j.castSucc = j.succ :=
          Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last j))
        rw [hj, hstep]
    refine Or.inl ⟨hsplit, fun w => Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ?_⟩
    exact completionMap_bijective_of_cyclicShiftSplit v σ (m + 1) hsplit w
  · rw [hd] at hlen
    have hm : m + 1 = 1 := Nat.eq_of_mul_eq_mul_right hl.pos (hlen.symm.trans (one_mul l).symm)
    have hm₀ : m = 0 := by omega
    subst m
    let e := c.toRingEquiv.trans (RingEquiv.piUnique (fun _ : Fin 1 => q.1.adicCompletion L))
    let : Subsingleton (FinitePlacesAbove L v) := subsingleton_finitePlacesAbove_of_tensorField v e
    exact Or.inr ⟨q, fun w => Subsingleton.elim w q, hτ.2.1.trans hd⟩

end Langlands.TraceFormula
