import Langlands.TraceFormula.Ordinary.LocalTrace.Kernel
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Convex.Segment

/-! # Arthur's local truncation for `SL₂` over a nonarchimedean local field

The data of Arthur, *A local trace formula* (1991), §3, for `G = SL₂` over a field `F` with an
ultrametric absolute value. We use `K = SL₂(𝒪_F)` (maximal compact for local `F`), the diagonal torus
`M₀`, the map `H₀`, the Weyl group `W₀ = {±1}` acting on `𝔞₀ = ℝ`, the lattice `𝔞_{M₀,F}` of
truncation parameters and the simple root of the upper triangular Borel subgroup. -/

noncomputable section
set_option autoImplicit false

open Matrix
open scoped Classical

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable (F : Type u) [NormedField F] [IsUltrametricDist F]

/-- The matrices whose entries have absolute value at most `1`. For nonarchimedean
local `F` this is the standard maximal compact subgroup `K = SL₂(𝒪_F)`. -/
def integral : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {g | ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1}
  one_mem' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  mul_mem' := by
    intro g h hg hh i j
    rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;>
      rw [norm_mul] <;>
      exact (mul_le_mul (hg _ _) (hh _ _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  inv_mem' := by
    intro g hg i j
    rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp <;> exact hg _ _

/-- The diagonal torus `M₀(F) = {diag(a, a⁻¹)}`. -/
def diagonal : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg₁, hg₂⟩ ⟨hh₁, hh₂⟩
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg₁, hg₂, hh₁, hh₂]
  inv_mem' := by
    rintro g ⟨hg₁, hg₂⟩
    simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, hg₁, hg₂]

/-- `H₀(diag(a, a⁻¹)) = log ‖a‖`: the coordinate of `H₀(m)` along the character
`diag(a, a⁻¹) ↦ a`, which identifies `𝔞₀` with `ℝ`. -/
def height (m : diagonal F) : ℝ :=
  Real.log ‖((m : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0‖

/-- The truncation data of `SL₂(F)`: `K = SL₂(𝒪_F)`, the diagonal torus, `H₀`, and the Weyl
group `W₀ = {1, -1}` acting on `𝔞₀ = ℝ` (here `𝔞_G = 0`). -/
def truncationData : TruncationData (SpecialLinearGroup (Fin 2) F) ℝ where
  K := integral F
  M₀ := diagonal F
  height := height F
  weyl := {LinearMap.id, -LinearMap.id}

/-- The lattice `𝔞_{M₀,F} = H₀(M₀(F))` of truncation parameters: the subgroup of `ℝ` generated
by the numbers `log ‖a‖`, `a ∈ Fˣ`. -/
def lattice : AddSubgroup ℝ :=
  AddSubgroup.closure (Set.range fun a : Fˣ => Real.log ‖(a : F)‖)

/-- The simple root `α(H) = 2H` of the upper triangular Borel subgroup, on `𝔞₀ = ℝ`. -/
def root : Unit → ℝ →ₗ[ℝ] ℝ :=
  fun _ => (2 : ℝ) • LinearMap.id

/-- The convex hull of `W₀ T = {T, -T}` is the interval `[-|T|, |T|]`. -/
theorem mem_hull_iff (T x : ℝ) : x ∈ (truncationData F).hull T ↔ |x| ≤ |T| := by
  have himg : ((fun w : ℝ →ₗ[ℝ] ℝ => w T) ''
      (((truncationData F).weyl : Finset (ℝ →ₗ[ℝ] ℝ)) : Set (ℝ →ₗ[ℝ] ℝ))) = {T, -T} := by
    simp [truncationData, Set.image_insert_eq]
  rw [TruncationData.hull, himg, convexHull_pair, segment_eq_uIcc, Set.mem_uIcc, abs_le]
  rcases le_total 0 T with h | h
  · rw [abs_of_nonneg h]
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      exact Or.inr ⟨h₁, h₂⟩
  · rw [abs_of_nonpos h]
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      exact Or.inl ⟨by linarith, by linarith⟩

/-- `u(x, T) = 1` exactly when `x = k₁ diag(a, a⁻¹) k₂` with `k₁, k₂ ∈ SL₂(𝒪_F)` and
`|log ‖a‖| ≤ |T|`. -/
theorem mem_truncationSet_iff (T : ℝ) (x : SpecialLinearGroup (Fin 2) F) :
    x ∈ (truncationData F).truncationSet T ↔
      ∃ k₁ ∈ integral F, ∃ k₂ ∈ integral F, ∃ m : diagonal F, x = k₁ * m * k₂ ∧
        |Real.log ‖((m : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0‖| ≤ |T| := by
  simp only [TruncationData.truncationSet, Set.mem_ofPred_eq, mem_hull_iff]
  rfl

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
