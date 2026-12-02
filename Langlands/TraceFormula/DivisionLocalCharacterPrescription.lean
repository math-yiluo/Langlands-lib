import Langlands.Global.Arithmetic.CharacterPrescriptionProof

/-! # Finite-order scalar prescriptions for the division occurrence theorem -/

noncomputable section

open NumberField Langlands.Global
open scoped BigOperators

namespace Langlands.TraceFormula

universe u

/-- A finite collection of local characters of individually finite order
extends simultaneously to a finite-order Hecke character. -/
theorem exists_finiteOrder_heckeCharacter_prescription
    (K : Type u) [Field K] [NumberField K] (S : Finset (Langlands.Global.FinitePlace K))
    (localChar : ∀ v : S, (FiniteCompletion K v.val)ˣ →ₜ* ℂˣ)
    (hChar : ∀ v, ∃ m : ℕ, 0 < m ∧ localChar v ^ m = 1) :
    ∃ ω : HeckeCharacter K, ω.HasFiniteOrder ∧ ω.HasPrescribedFiniteComponents S localChar := by
  classical
  choose m hm₀ hm using hChar
  let N := ∏ v : S, m v
  have hN : 0 < N := Finset.prod_pos (fun v _ => hm₀ v)
  have hp (v : S) : localChar v ^ N = 1 := by
    obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ v)
    change N = m v * j at hj
    rw [hj, pow_mul, hm]
    apply ContinuousMonoidHom.ext
    intro t
    simp only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun, one_pow]
  have hinf : (1 : (InfiniteAdeles K)ˣ →ₜ* ℂˣ) ^ N = 1 := by
    apply ContinuousMonoidHom.ext
    intro t
    simp only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun, one_pow]
  obtain ⟨ω, hω, hloc, -⟩ := finiteOrderCharacterPrescription_proof K S N hN localChar 1 hp
    hinf
  exact ⟨ω, ⟨2 * N, Nat.mul_pos (by decide) hN, hω⟩, hloc⟩


end Langlands.TraceFormula
