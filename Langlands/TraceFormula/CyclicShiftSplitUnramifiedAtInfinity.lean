import Langlands.TraceFormula.CyclicFieldGlobalizationStatement
import Langlands.Global.AdelicFunctoriality.Norm
import Mathlib.NumberTheory.NumberField.Completion.Ramification

/-! # Split extensions at the infinite places are unramified there

If a finite extension `L/K` of number fields splits completely over the completion `K_u` at
every infinite place `u` of `K` (`IsCyclicShiftSplit K L u.Completion σ l`), then no infinite
place of `L` is ramified over `K` (`IsUnramifiedAtInfinitePlaces K L`). See the paired
Markdown. -/

noncomputable section

open NumberField
open scoped TensorProduct NumberField.LiesOver

namespace Langlands.TraceFormula

open Langlands.Global.AdelicFunctoriality

universe u v

/-- A finite extension of number fields that splits completely over the completion at every
infinite place of the base, with any generator acting as a cyclic shift, is unramified at
the infinite places. -/
def CyclicShiftSplitUnramifiedAtInfinityStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (σ : L ≃ₐ[K] L) (l : ℕ),
    (∀ w : InfinitePlace K, IsCyclicShiftSplit K L w.Completion σ l) →
    IsUnramifiedAtInfinitePlaces K L

/-- An algebra homomorphism from a finite product of copies of a field `A` onto a field `B`
has image `A`: it sends the coordinate idempotents to idempotents of `B`, that is to `0` or
`1`. -/
theorem range_algebraMap_eq_of_surjective_pi {A B : Type*} [Field A] [Field B] [Algebra A B]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : (ι → A) →ₐ[A] B)
    (hψ : Function.Surjective ψ) (y : B) : y ∈ Set.range (algebraMap A B) := by
  obtain ⟨x, rfl⟩ := hψ y
  have hidem (i : ι) : ψ (Pi.single i 1) = 0 ∨ ψ (Pi.single i 1) = 1 := by
    have h : IsIdempotentElem (ψ (Pi.single i 1)) := by
      change ψ (Pi.single i 1) * ψ (Pi.single i 1) = ψ (Pi.single i 1)
      rw [← map_mul, ← Pi.single_mul, mul_one]
    exact IsIdempotentElem.iff_eq_zero_or_one.mp h
  have hc (i : ι) : ∃ c : A, ψ (Pi.single i 1) = algebraMap A B c := by
    rcases hidem i with h | h
    · exact ⟨0, by rw [h, map_zero]⟩
    · exact ⟨1, by rw [h, map_one]⟩
  choose c hc using hc
  have hx : ∑ i, x i • (Pi.single i 1 : ι → A) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨∑ i, x i * c i, ?_⟩
  calc algebraMap A B (∑ i, x i * c i) = ∑ i, x i • ψ (Pi.single i 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc i, Algebra.smul_def, map_mul]
    _ = ψ (∑ i, x i • (Pi.single i 1 : ι → A)) := by
        rw [map_sum]
        simp only [map_smul]
    _ = ψ x := by rw [hx]

/-- At a complex place `w` above a real place `u`, the projection of `u.Completion ⊗[K] L`
onto `w.Completion` composed with the inverse of the splitting would make `w.Completion` of
dimension one over `u.Completion`, while a ramified place has dimension two. -/
theorem cyclicShiftSplitUnramifiedAtInfinity :
    CyclicShiftSplitUnramifiedAtInfinityStatement.{u, v} := by
  intro K L _ _ _ _ _ σ l hsplit
  classical
  refine ⟨fun w => ?_⟩
  rcases w.isUnramified_or_isRamified K with h | hram
  · exact h
  exfalso
  let u : InfinitePlace K := w.comap (algebraMap K L)
  have hlies : w.LiesOver u := ⟨rfl⟩
  obtain ⟨e, -⟩ := hsplit u
  let q : InfinitePlacesAbove L u := ⟨w, hlies⟩
  let π : u.Completion ⊗[K] L →ₐ[u.Completion] w.Completion :=
    (Pi.evalAlgHom u.Completion (fun q : InfinitePlacesAbove L u => q.1.Completion) q).comp
      (infiniteTensorMap u)
  have hπ : Function.Surjective π :=
    (Function.surjective_eval q).comp (infiniteTensorMap_bijective (L := L) u).2
  let ψ : (Fin l → u.Completion) →ₐ[u.Completion] w.Completion := π.comp e.symm.toAlgHom
  have hψ : Function.Surjective ψ := hπ.comp e.symm.surjective
  have hrange : LinearMap.range (Algebra.linearMap u.Completion w.Completion) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨c, hc⟩ := range_algebraMap_eq_of_surjective_pi ψ hψ y
    exact ⟨c, hc⟩
  have hle : Module.finrank u.Completion w.Completion ≤ 1 := by
    rw [← finrank_top u.Completion w.Completion, ← hrange]
    exact (LinearMap.finrank_range_le _).trans (Module.finrank_self u.Completion).le
  have h2 := InfinitePlace.IsRamified.finrank_eq_two u hram
  omega

end Langlands.TraceFormula
