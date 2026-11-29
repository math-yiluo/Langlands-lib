import Langlands.TraceFormula.LocalCyclicProductCoordinates

/-! # Completion coordinates for a cyclic finite-place algebra -/

noncomputable section

open scoped BigOperators

namespace Langlands.TraceFormula

section Product

variable {F I J : Type*} [Field F] [Fintype I]
  {U : I → Type*} {V : J → Type*} [∀ i, Field (U i)] [∀ j, Field (V j)]
  [∀ i, Algebra F (U i)] [∀ j, Algebra F (V j)]

/-- An algebra isomorphism between finite products of fields is a reindexing
followed by isomorphisms in the corresponding coordinates. -/
theorem exists_piAlgEquiv_coordinates (c : (∀ i, U i) ≃ₐ[F] ∀ j, V j) :
    ∃ (e : J ≃ I) (a : ∀ j, U (e j) ≃ₐ[F] V j), ∀ x j, c x j = a j (x (e j)) := by
  classical
  have h (j : J) : ∃ (i : I) (a : U i ≃ₐ[F] V j), ∀ x, c x j = a (x i) :=
    Langlands.BaseChange.exists_algEquiv_factor_of_surjective ((Pi.evalAlgHom F V j).comp c.toAlgHom)
      ((Function.surjective_eval j).comp c.surjective)
  choose e a ha using h
  have he_inj : Function.Injective e := by
    intro j k hjk
    by_contra hne
    obtain ⟨x, hx⟩ := c.surjective (Pi.single j (1 : V j))
    have hk : x (e k) = 0 := (a k).injective (by
      rw [← ha k x, hx, Pi.single_eq_of_ne (Ne.symm hne), map_zero])
    have hj₀ : x (e j) = 0 := by rw [hjk, hk]
    have hj : c x j = 0 := by rw [ha j x, hj₀, map_zero]
    rw [hx, Pi.single_eq_same] at hj
    exact one_ne_zero hj
  have he_surj : Function.Surjective e := by
    intro i
    by_contra! hi
    have heq : c (Pi.single i (1 : U i)) = c 0 := by
      funext j
      rw [ha, ha, Pi.single_eq_of_ne (hi j)]
      rfl
    have hz := congrFun (c.injective heq) i
    rw [Pi.single_eq_same, Pi.zero_apply] at hz
    exact one_ne_zero hz
  exact ⟨Equiv.ofBijective e ⟨he_inj, he_surj⟩, a, fun x j => ha j x⟩

end Product

section Completion

open NumberField
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

/-- Cyclic coordinates in copies of one completion are obtained from the actual
completion coordinates by a permutation and individual field isomorphisms. -/
def LocalCyclicProductCompletionCoordinatesStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (v : Langlands.Global.FinitePlace K)
    (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    let B := LocalBaseChangeAlgebra K L (.inr v)
    letI : Algebra (v.adicCompletion K) B := LocalBaseChangeAlgebra.algebra K L (.inr v)
    ∃ (q : FinitePlacesAbove L v) (m d : ℕ)
      (τ : q.1.adicCompletion L ≃ₐ[v.adicCompletion K] q.1.adicCompletion L)
      (c : B ≃ₐ[v.adicCompletion K] (Fin (m + 1) → q.1.adicCompletion L))
      (e : Fin (m + 1) ≃ FinitePlacesAbove L v)
      (a : ∀ j, (e j).1.adicCompletion L ≃ₐ[v.adicCompletion K] q.1.adicCompletion L),
      l = (m + 1) * d ∧ IsCyclicAlgebra τ d ∧ Continuous c ∧ Continuous c.symm ∧
      (∀ (x : B) (j : Fin m), c (localGalois K L σ (.inr v) x) j.castSucc = c x j.succ) ∧
      (∀ x : B, c (localGalois K L σ (.inr v) x) (Fin.last m) = τ (c x 0)) ∧
      (∀ x : B, x ∈ localIntegers K L v ↔
        ∀ j, c x j ∈ (q.1.adicCompletionIntegers L : Set (q.1.adicCompletion L))) ∧
      ∀ x j, c x j = a j (finiteTensorMap (L := L) v x (e j))

/-- Compare the cyclic product chart with the completed tensor chart. -/
theorem localCyclicProductCompletionCoordinates : LocalCyclicProductCompletionCoordinatesStatement.{u} := by
  intro K L _ _ _ _ _ _ v σ l hσ
  let B := LocalBaseChangeAlgebra K L (.inr v)
  let : Algebra (v.adicCompletion K) B := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let c₀ : B ≃ₐ[v.adicCompletion K] (p : FinitePlacesAbove L v) → p.1.adicCompletion L :=
    AlgEquiv.ofBijective (finiteTensorMap (L := L) v) ((completedTensorComparison K L).1 v)
  obtain ⟨q, m, d, τ, c, hl, hτ, hc, hc', hshift, hwrap, hint⟩ :=
    exists_localCyclicProductCoordinates K L v σ l hσ
  obtain ⟨e, a, h⟩ := exists_piAlgEquiv_coordinates (c₀.symm.trans c)
  refine ⟨q, m, d, τ, c, e, a, hl, hτ, hc, hc', hshift, hwrap, hint, fun x j => ?_⟩
  have hx := h (c₀ x) j
  change c (c₀.symm (c₀ x)) j = _ at hx
  change c x j = a j (c₀ x (e j))
  simpa only [c₀.symm_apply_apply] using hx

end Completion

end Langlands.TraceFormula
