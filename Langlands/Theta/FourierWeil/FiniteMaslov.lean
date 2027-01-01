import Langlands.Theta.FourierWeil.FiniteUnitary
import Langlands.Theta.WeilIndex.WittGauss

/-! # The Maslov scalar of finite Fourier intertwiners -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup WittGauss
open scoped ComplexConjugate

universe u

variable {k V : Type u} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {ψ : AddChar k ℂ} {L M N : Submodule k V}

/-- The vector supported on the distinguished coset of the inducing subspace. -/
def originVector (ψ : AddChar k ℂ) (hL : IsLagrangian η L) :
    lagrangianEquivariantSubmodule η ψ L :=
  ⟨(L : Set V).indicator (fun _ => 1), by
    intro a ha z
    by_cases hz : z ∈ L
    · rw [Set.indicator_of_mem (L.add_mem ha hz), Set.indicator_of_mem hz,
        hL.pair_eq_zero hz ha, mul_zero, AddChar.map_zero_eq_one, one_mul]
    · have hn : a + z ∉ L := fun h => hz ((L.add_mem_iff_right ha).mp h)
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hz, mul_zero]⟩

@[simp] theorem originVector_zero (ψ : AddChar k ℂ) (hL : IsLagrangian η L) :
    (originVector ψ hL).val 0 = 1 := Set.indicator_of_mem L.zero_mem (fun _ => (1 : ℂ))

theorem originVector_ne_zero (ψ : AddChar k ℂ) (hL : IsLagrangian η L) :
    originVector ψ hL ≠ 0 := by
  intro h
  have h0 := originVector_zero ψ hL
  rw [h] at h0
  exact zero_ne_one h0

variable [Finite V]

theorem norm_eq_one_of_modelPair (hL : IsLagrangian η L) {z : ℂ}
    (hz : ∀ f : lagrangianEquivariantSubmodule η ψ L, modelPair (z • f) (z • f) = modelPair f f) :
    ‖z‖ = 1 := by
  let f := originVector ψ hL
  have hp : modelPair f f ≠ 0 := by
    intro he
    have ht := modelPair_self_pos f (originVector_ne_zero ψ hL)
    rw [he, Complex.zero_re] at ht
    exact lt_irrefl 0 ht
  have he := hz f
  change (Nat.card L : ℂ)⁻¹ * ambientPair (z • f.val) (z • f.val) = modelPair f f at he
  rw [ambientPair_smul_left, ambientPair_smul_right] at he
  have hm : z * conj z = 1 := by
    apply mul_right_cancel₀ hp
    rw [one_mul]
    calc
      _ = (Nat.card L : ℂ)⁻¹ * (z * (conj z * ambientPair f.val f.val)) := by
        rw [modelPair]
        ring
      _ = _ := he
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hm
  have hs : ‖z‖ ^ 2 = 1 := by exact_mod_cast hm
  rw [← Real.sqrt_sq (norm_nonneg z), hs, Real.sqrt_one]

variable [Finite k]

/-- Renormalized Weil character of the cyclic quadratic form. -/
def maslovPhase (η : LinearMap.BilinForm k V) (hψ : ψ ≠ 1) (L M N : Submodule k V) : Circle :=
  gammaTilde hψ (.ofAdd (maslov η L M N))

theorem maslovPhase_eq (η : LinearMap.BilinForm k V) (hψ : ψ ≠ 1) (L M N : Submodule k V) :
    (maslovPhase η hψ L M N : ℂ) = tripleSum η ψ L M N / ‖tripleSum η ψ L M N‖ := by
  let _ := Fintype.ofFinite (L × M × N)
  rw [maslovPhase, gammaTilde, maslov, gamma_classOf, total_eq, tripleSum_apply]
  rfl

theorem weighted_tripleSum (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) (hN : IsLagrangian η N) :
    (weight L M : ℂ) * weight M N * weight N L * tripleSum η ψ L M N =
      (maslovPhase η hψ L M N : ℂ) := by
  let c := weight L M * weight M N * weight N L
  have hc : 0 < c := mul_pos (mul_pos (weight_pos L M) (weight_pos M N)) (weight_pos N L)
  have hn : ‖(c : ℂ) * tripleSum η ψ L M N‖ = 1 := by
    apply norm_eq_one_of_modelPair (ψ := ψ) hL
    intro f
    simp only [c, Complex.ofReal_mul]
    rw [← fourier_triple ha hψ hL hM hN, fourier_unitary ha hψ hM hL,
      fourier_unitary ha hψ hN hM, fourier_unitary ha hψ hL hN]
  have h := phase_of_pos hc (tripleSum η ψ L M N)
  rw [hn, Complex.ofReal_one, div_one] at h
  rw [maslovPhase_eq]
  simpa only [c, Complex.ofReal_mul] using h

/-- Finite counting version of Fintzen–Kaletha, Theorem A.8.3. -/
theorem fourier_maslov (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) (hN : IsLagrangian η N)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    fourier ha ψ hL M (fourier ha ψ hM N (fourier ha ψ hN L f)) =
      (maslovPhase η hψ L M N : ℂ) • f := by
  rw [fourier_triple ha hψ hL hM hN, weighted_tripleSum ha hψ hL hM hN]

theorem fourier_comp (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) (hN : IsLagrangian η N)
    (f : lagrangianEquivariantSubmodule η ψ N) :
    fourier ha ψ hL M (fourier ha ψ hM N f) =
      (maslovPhase η hψ L M N : ℂ) • fourier ha ψ hL N f := by
  simpa only [fourier_inverse ha hψ hN hL] using
    fourier_maslov ha hψ hL hM hN (fourier ha ψ hL N f)

end Langlands.Theta.FourierWeil
