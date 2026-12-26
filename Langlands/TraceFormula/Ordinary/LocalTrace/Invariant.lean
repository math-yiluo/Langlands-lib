import Langlands.TraceFormula.Ordinary.LeviDescent
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The two invariant expansions of the local trace formula

Arthur, *A stable trace formula III*, §6, pp. 74–77, (6.1)–(6.4), and
*On elliptic tempered characters*, §4, pp. 100–104. The recursive invariantization of the
noninvariant local distribution and the two expansions it inherits from (6.3) and (6.4). -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped Classical

universe u v w z

namespace Langlands.TraceFormula.Ordinary.LocalTrace

open LeviSystem

variable {F : Type u} [Field F]

/-- Tests on two copies of every Levi subgroup, the noninvariant distributions of the local
trace formulas of these Levi subgroups and tests representing the weighted invariant images. -/
structure Tests (S : LeviSystem F) where
  /-- The dimension of `𝔞_M`, that is of the split component `A_M`. -/
  rank : S.Levi → ℕ
  /-- The tests `f₁ × f̄₂` on `L(F) × L(F)`. -/
  Test : S.Levi → Type v
  /-- The noninvariant distribution `J^L` of the local trace formula for `L`. -/
  J : ∀ L, Test L → ℂ
  /-- A test on `M(F) × M(F)` whose invariant image is `φ^L_M(f)`. -/
  lift : ∀ L M : S.Levi, M < L → Test L → Test M

namespace Tests

variable {S : LeviSystem F} (D : Tests.{u, v} S)

/-- The sign `(-1)^{dim(A_M/A_L)}`, written with the sum of the two dimensions. -/
def sign (L M : S.Levi) : ℂ := (-1) ^ (D.rank M + D.rank L)

/-- The coefficient `|W_0^M| |W_0^L|⁻¹ (-1)^{dim(A_M/A_L)}`. -/
def coeff (L M : S.Levi) : ℂ := S.weight L M * D.sign L M

theorem sign_mul (L N M : S.Levi) : D.sign L N * D.sign N M = D.sign L M := by
  unfold sign
  rw [← pow_add]
  have h : D.rank N + D.rank L + (D.rank M + D.rank N) =
      (D.rank M + D.rank L) + 2 * D.rank N := by ring
  rw [h, pow_add, pow_mul]
  simp

@[simp] theorem sign_self (L : S.Levi) : D.sign L L = 1 := by
  unfold sign
  rw [← two_mul, pow_mul]
  simp

theorem coeff_mul (L N M : S.Levi) : D.coeff L N * D.coeff N M = D.coeff L M := by
  unfold coeff
  rw [← S.weight_mul L N M, ← D.sign_mul L N M]
  ring

@[simp] theorem coeff_self (L : S.Levi) : D.coeff L L = 1 := by
  simp [coeff]

/-- The invariant distributions `I^L`, defined by
`J^L(f) = ∑_{M ≤ L} |W_0^M| |W_0^L|⁻¹ (-1)^{dim(A_M/A_L)} I^M(φ^L_M(f))`. -/
def invariant : ∀ L, D.Test L → ℂ := subtractProper D.coeff D.lift D.J

theorem invariant_eq (L : S.Levi) (f : D.Test L) :
    D.invariant L f = D.J L f - ∑ M : S.Levi,
      if h : M < L then D.coeff L M * D.invariant M (D.lift L M h f) else 0 :=
  subtractProper_eq _ _ _ L f

/-- The recursion `K_L(f) = ∑_{M ≤ N ≤ L} I_N(φ^L_N(f))` attached to a Levi subgroup `M` and
noninvariant functionals `K_L`, which only enter for `M ≤ L`. -/
def invariantAt (M : S.Levi) (K : ∀ L, D.Test L → ℂ) : ∀ L, D.Test L → ℂ :=
  subtractProper (fun _ _ => 1) D.lift fun L f => if M ≤ L then K L f else 0

theorem invariantAt_eq (M : S.Levi) (K : ∀ L, D.Test L → ℂ) (L : S.Levi) (f : D.Test L) :
    D.invariantAt M K L f = (if M ≤ L then K L f else 0) - ∑ N : S.Levi,
      if h : N < L then D.invariantAt M K N (D.lift L N h f) else 0 := by
  rw [invariantAt, subtractProper_eq]
  simp only [one_mul]

theorem invariantAt_of_not_le (M : S.Levi) (K : ∀ L, D.Test L → ℂ) :
    ∀ L : S.Levi, ¬ M ≤ L → ∀ f : D.Test L, D.invariantAt M K L f = 0 := by
  intro L
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    intro hML f
    rw [invariantAt_eq, ite_eq_right hML, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun N _ => ?_
    split
    · next hNL => exact ih N hNL (fun hMN => hML (hMN.trans hNL.le)) _
    · rfl

theorem apply_eq_invariantAt_add (M : S.Levi) (K : ∀ L, D.Test L → ℂ) (L : S.Levi)
    (hML : M ≤ L) (f : D.Test L) :
    K L f = D.invariantAt M K L f + ∑ N : S.Levi,
      if h : N < L then D.invariantAt M K N (D.lift L N h f) else 0 := by
  rw [invariantAt_eq, ite_eq_left hML]
  ring

end Tests

/-- The geometric data: the diagonal elliptic classes of each Levi subgroup `M` with their
measures, and the weighted orbital integrals `J^L_M(γ, f)` for `M ≤ L`. -/
structure Geometric {S : LeviSystem F} (D : Tests.{u, v} S) where
  /-- The diagonal strongly regular elliptic classes `(γ, γ)` in `M(F) × M(F)`. -/
  Class : S.Levi → Type w
  [meas : ∀ M, MeasurableSpace (Class M)]
  /-- The measure `dγ`. -/
  μ : ∀ M, Measure (Class M)
  /-- The weighted orbital integral `J^L_M(γ, f)`, used for `M ≤ L`. -/
  orbital : ∀ L M : S.Levi, Class M → D.Test L → ℂ

attribute [instance] Geometric.meas

namespace Geometric

variable {S : LeviSystem F} {D : Tests.{u, v} S} (G : Geometric.{u, v, w} D)

/-- The invariant distributions `I^L_M(γ, f)`, defined by
`J^L_M(γ, f) = ∑_{M ≤ N ≤ L} I^N_M(γ, φ^L_N(f))`. -/
def invariantOrbital (M : S.Levi) (γ : G.Class M) : ∀ L, D.Test L → ℂ :=
  D.invariantAt M fun L f => G.orbital L M γ f

/-- The right side of (6.3) for the local trace formula of `L`. -/
def side (L : S.Levi) (f : D.Test L) : ℂ :=
  ∑ M : S.Levi, if M ≤ L then D.coeff L M * ∫ γ, G.orbital L M γ f ∂G.μ M else 0

/-- The right side of (6.1) for `L`. -/
def invariantSide (L : S.Levi) (f : D.Test L) : ℂ :=
  ∑ M : S.Levi, if M ≤ L then D.coeff L M * ∫ γ, G.invariantOrbital M γ L f ∂G.μ M else 0

/-- The geometric expansion (6.3) for every Levi subgroup. -/
def Expansion : Prop := ∀ L (f : D.Test L), D.J L f = G.side L f

/-- Integrability of every invariant orbital integral against `dγ`. -/
def Integrable : Prop :=
  ∀ (M L : S.Levi) (f : D.Test L), M ≤ L →
    MeasureTheory.Integrable (fun γ => G.invariantOrbital M γ L f) (G.μ M)

theorem invariantOrbital_of_not_le (M : S.Levi) (γ : G.Class M) (L : S.Levi) (h : ¬ M ≤ L)
    (f : D.Test L) : G.invariantOrbital M γ L f = 0 :=
  D.invariantAt_of_not_le M _ L h f

theorem integrable_invariantOrbital (hI : G.Integrable) (M L : S.Levi) (f : D.Test L) :
    MeasureTheory.Integrable (fun γ => G.invariantOrbital M γ L f) (G.μ M) := by
  by_cases h : M ≤ L
  · exact hI M L f h
  · simp only [G.invariantOrbital_of_not_le M _ L h f]
    exact integrable_zero _ _ _

/-- The integral of `J^L_M(γ, f)` splits over the Levi subgroups between `M` and `L`. -/
theorem integral_orbital (hI : G.Integrable) (L M : S.Levi) (hML : M ≤ L) (f : D.Test L) :
    ∫ γ, G.orbital L M γ f ∂G.μ M = ∫ γ, G.invariantOrbital M γ L f ∂G.μ M +
      ∑ N : S.Levi, if h : N < L then
        ∫ γ, G.invariantOrbital M γ N (D.lift L N h f) ∂G.μ M else 0 := by
  have hpt : ∀ γ, G.orbital L M γ f = G.invariantOrbital M γ L f + ∑ N : S.Levi,
      if h : N < L then G.invariantOrbital M γ N (D.lift L N h f) else 0 :=
    fun γ => D.apply_eq_invariantAt_add M (fun L f => G.orbital L M γ f) L hML f
  have hterm : ∀ N : S.Levi, MeasureTheory.Integrable
      (fun γ => if h : N < L then G.invariantOrbital M γ N (D.lift L N h f) else 0) (G.μ M) := by
    intro N
    by_cases h : N < L
    · simp only [dite_eq_left h]
      exact G.integrable_invariantOrbital hI M N _
    · simp only [dite_eq_right h]
      exact integrable_zero _ _ _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (hI M L f hML) (integrable_finsetSum _ fun N _ => hterm N),
    integral_finsetSum _ fun N _ => hterm N]
  congr 1
  refine Finset.sum_congr rfl fun N _ => ?_
  by_cases h : N < L
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h, integral_zero]

/-- The integral of `I^N_M(γ, φ^L_N(f))` over the classes of `M`. -/
def liftIntegral (L : S.Levi) (f : D.Test L) (M N : S.Levi) (h : N < L) : ℂ :=
  ∫ γ, G.invariantOrbital M γ N (D.lift L N h f) ∂G.μ M

theorem liftIntegral_of_not_le (L : S.Levi) (f : D.Test L) (M N : S.Levi) (h : N < L)
    (hMN : ¬ M ≤ N) : G.liftIntegral L f M N h = 0 := by
  simp only [liftIntegral, G.invariantOrbital_of_not_le M _ N hMN, integral_zero]

/-- The double sum over `M ≤ N < L` in the two orders. -/
theorem liftIntegral_comm (L : S.Levi) (f : D.Test L) (M N : S.Levi) :
    (if M ≤ L then D.coeff L M * (if h : N < L then G.liftIntegral L f M N h else 0) else 0) =
      if h : N < L then
        D.coeff L N * (if M ≤ N then D.coeff N M * G.liftIntegral L f M N h else 0)
      else 0 := by
  by_cases hNL : N < L
  · by_cases hMN : M ≤ N
    · rw [ite_eq_left (hMN.trans hNL.le), dite_eq_left hNL, dite_eq_left hNL, ite_eq_left hMN, ← mul_assoc,
        D.coeff_mul]
    · rw [dite_eq_left hNL, dite_eq_left hNL, ite_eq_right hMN, G.liftIntegral_of_not_le L f M N hNL hMN]
      simp
  · simp [hNL]

/-- The right side of (6.3) is the right side of (6.1) plus the proper Levi terms. -/
theorem side_eq (hI : G.Integrable) (L : S.Levi) (f : D.Test L) :
    G.side L f = G.invariantSide L f + ∑ N : S.Levi,
      if h : N < L then D.coeff L N * G.invariantSide N (D.lift L N h f) else 0 := by
  have h1 : G.side L f = G.invariantSide L f + ∑ M : S.Levi, ∑ N : S.Levi,
      (if M ≤ L then D.coeff L M * (if h : N < L then G.liftIntegral L f M N h else 0)
        else 0) := by
    unfold side invariantSide
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hML : M ≤ L
    · simp only [ite_eq_left hML, G.integral_orbital hI L M hML f, mul_add, Finset.mul_sum]
      rfl
    · simp [ite_eq_right hML]
  have h2 : (∑ N : S.Levi,
      if h : N < L then D.coeff L N * G.invariantSide N (D.lift L N h f) else 0) =
      ∑ N : S.Levi, ∑ M : S.Levi, if h : N < L then
        D.coeff L N * (if M ≤ N then D.coeff N M * G.liftIntegral L f M N h else 0)
      else 0 := by
    refine Finset.sum_congr rfl fun N _ => ?_
    by_cases hNL : N < L
    · simp only [dite_eq_left hNL, invariantSide, Finset.mul_sum]
      rfl
    · simp [dite_eq_right hNL]
  rw [h1, h2, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun M _ => G.liftIntegral_comm L f M N

/-- The invariant distribution `I^L` has the geometric expansion (6.1), given (6.3) for every
Levi subgroup and the integrability of the invariant orbital integrals. -/
theorem invariant_eq_invariantSide (hE : G.Expansion) (hI : G.Integrable) :
    ∀ (L : S.Levi) (f : D.Test L), D.invariant L f = G.invariantSide L f := by
  intro L
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    intro f
    rw [D.invariant_eq, hE L f, G.side_eq hI L f]
    have hrec : ∀ N : S.Levi,
        (if h : N < L then D.coeff L N * D.invariant N (D.lift L N h f) else 0) =
          if h : N < L then D.coeff L N * G.invariantSide N (D.lift L N h f) else 0 := by
      intro N
      by_cases h : N < L
      · rw [dite_eq_left h, dite_eq_left h, ih N h]
      · rw [dite_eq_right h, dite_eq_right h]
    rw [Finset.sum_congr rfl fun N _ => hrec N]
    ring

end Geometric

/-- The spectral data: the parameters `τ ∈ T_disc(M)` of each Levi subgroup `M` with the measure
`dτ`, the function `i^M(τ)`, the invariant images `f_M(τ)` of the tests on `M(F) × M(F)` and the
weighted characters `J^L_M(τ, f)` for `M ≤ L`. -/
structure Spectral {S : LeviSystem F} (D : Tests.{u, v} S) where
  /-- The diagonal parameters `(τ, τ^∨)` with `τ ∈ T_disc(M)`. -/
  Param : S.Levi → Type z
  [meas : ∀ M, MeasurableSpace (Param M)]
  /-- The measure `dτ`. -/
  μ : ∀ M, Measure (Param M)
  /-- The function `i^M(τ)`. -/
  index : ∀ M, Param M → ℂ
  /-- The invariant image `f_M(τ) = f₁,M(τ) · conj (f₂,M(τ))` of a test on `M(F) × M(F)`. -/
  trace : ∀ M, D.Test M → Param M → ℂ
  /-- The weighted character `J^L_M(τ, f)`, used for `M ≤ L`. -/
  character : ∀ L M : S.Levi, D.Test L → Param M → ℂ

attribute [instance] Spectral.meas

namespace Spectral

variable {S : LeviSystem F} {D : Tests.{u, v} S} (P : Spectral.{u, v, z} D)

/-- The right side of (6.4) for the local trace formula of `L`. -/
def side (L : S.Levi) (f : D.Test L) : ℂ :=
  ∑ M : S.Levi,
    if M ≤ L then D.coeff L M * ∫ τ, P.index M τ * P.character L M f τ ∂P.μ M else 0

/-- The distribution `I^L_disc(f)` of (6.2). -/
def discrete (L : S.Levi) (f : D.Test L) : ℂ :=
  ∫ τ, P.index L τ * P.trace L f τ ∂P.μ L

/-- The invariant distributions `I^L_M(τ, f)`, defined by
`J^L_M(τ, f) = ∑_{M ≤ N ≤ L} I^N_M(τ, φ^L_N(f))`. -/
def invariantCharacter (M : S.Levi) (τ : P.Param M) : ∀ L, D.Test L → ℂ :=
  D.invariantAt M fun L f => P.character L M f τ

/-- The spectral counterpart of the right side of (6.1), with the invariant distributions
`I^L_M(τ, f)` in place of `I^L_M(γ, f)`. -/
def invariantSide (L : S.Levi) (f : D.Test L) : ℂ :=
  ∑ M : S.Levi,
    if M ≤ L then D.coeff L M * ∫ τ, P.index M τ * P.invariantCharacter M τ L f ∂P.μ M else 0

/-- The spectral expansion (6.4) for every Levi subgroup. -/
def Expansion : Prop := ∀ L (f : D.Test L), D.J L f = P.side L f

/-- The weighted characters are canonically normalized: `J^L_L(τ, f) = f_L(τ)`, and the tests
chosen for the maps `φ^L_M` have the invariant images `φ^L_M(f, τ) = J^L_M(τ, f)`. -/
def Canonical : Prop :=
  (∀ L (f : D.Test L) τ, P.character L L f τ = P.trace L f τ) ∧
    ∀ L M (h : M < L) (f : D.Test L) τ, P.trace M (D.lift L M h f) τ = P.character L M f τ

theorem invariantCharacter_eq (M : S.Levi) (τ : P.Param M) (L : S.Levi) (f : D.Test L) :
    P.invariantCharacter M τ L f = (if M ≤ L then P.character L M f τ else 0) - ∑ N : S.Levi,
      if h : N < L then P.invariantCharacter M τ N (D.lift L N h f) else 0 :=
  D.invariantAt_eq M _ L f

@[simp] theorem invariantCharacter_self (M : S.Levi) (τ : P.Param M) (f : D.Test M) :
    P.invariantCharacter M τ M f = P.character M M f τ := by
  rw [invariantCharacter_eq, ite_eq_left le_rfl]
  have h0 : ∀ N : S.Levi,
      (if h : N < M then P.invariantCharacter M τ N (D.lift M N h f) else 0) = 0 := by
    intro N
    split
    · next h => exact D.invariantAt_of_not_le M _ N (fun hMN => lt_irrefl _ (hMN.trans_lt h)) _
    · rfl
  rw [Finset.sum_congr rfl fun N _ => h0 N, Finset.sum_const_zero, sub_zero]

/-- For canonically normalized weighted characters, `I^L_M(τ, f)` vanishes unless `L = M`. -/
theorem invariantCharacter_of_ne (hC : P.Canonical) (M : S.Levi) (τ : P.Param M) :
    ∀ L : S.Levi, L ≠ M → ∀ f : D.Test L, P.invariantCharacter M τ L f = 0 := by
  intro L
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    intro hLM f
    by_cases hML : M ≤ L
    · have hlt : M < L := lt_of_le_of_ne hML (Ne.symm hLM)
      rw [invariantCharacter_eq, ite_eq_left hML, Finset.sum_eq_single M, dite_eq_left hlt,
        invariantCharacter_self, hC.1, hC.2, sub_self]
      · intro N _ hNM
        split
        · next h => exact ih N h hNM _
        · rfl
      · intro hM
        exact absurd (Finset.mem_univ M) hM
    · exact D.invariantAt_of_not_le M _ L hML f

/-- For canonically normalized weighted characters, the spectral counterpart of (6.1) reduces to
the distribution (6.2). -/
theorem invariantSide_eq_discrete (hC : P.Canonical) (L : S.Levi) (f : D.Test L) :
    P.invariantSide L f = P.discrete L f := by
  rw [invariantSide, Finset.sum_eq_single L, ite_eq_left le_rfl, D.coeff_self, one_mul, discrete]
  · simp only [invariantCharacter_self, hC.1 L f]
  · intro M _ hML
    have h0 : ∀ τ, P.invariantCharacter M τ L f = 0 :=
      fun τ => P.invariantCharacter_of_ne hC M τ L (Ne.symm hML) f
    split
    · simp only [h0, mul_zero, integral_zero]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ L) h

/-- The invariant distribution `I^L` equals `I^L_disc` of (6.2), given (6.4) for every Levi
subgroup and canonically normalized weighted characters. -/
theorem invariant_eq_discrete (hE : P.Expansion) (hC : P.Canonical) :
    ∀ (L : S.Levi) (f : D.Test L), D.invariant L f = P.discrete L f := by
  intro L
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    intro f
    rw [D.invariant_eq, hE L f, side]
    have hrec : ∀ M : S.Levi,
        (if h : M < L then D.coeff L M * D.invariant M (D.lift L M h f) else 0) =
          if M < L then D.coeff L M * ∫ τ, P.index M τ * P.character L M f τ ∂P.μ M
          else 0 := by
      intro M
      by_cases h : M < L
      · rw [dite_eq_left h, ite_eq_left h, ih M h, discrete]
        simp only [hC.2 L M h f]
      · rw [dite_eq_right h, ite_eq_right h]
    have hsplit : ∀ M : S.Levi,
        (if M ≤ L then D.coeff L M * ∫ τ, P.index M τ * P.character L M f τ ∂P.μ M else 0) =
          (if M = L then D.coeff L M * ∫ τ, P.index M τ * P.character L M f τ ∂P.μ M
            else 0) +
          if M < L then D.coeff L M * ∫ τ, P.index M τ * P.character L M f τ ∂P.μ M
          else 0 := by
      intro M
      by_cases hML : M = L
      · subst hML
        simp
      · by_cases h : M < L
        · simp [h, h.le, hML]
        · have hnle : ¬ M ≤ L := fun h' => h (lt_of_le_of_ne h' hML)
          simp [h, hnle, hML]
    rw [Finset.sum_congr rfl fun M _ => hrec M, Finset.sum_congr rfl fun M _ => hsplit M,
      Finset.sum_add_distrib, add_sub_cancel_right, Finset.sum_ite_eq' Finset.univ L,
      ite_eq_left (Finset.mem_univ _), D.coeff_self, one_mul, discrete]
    simp only [hC.1 L f]

/-- Given (6.4) and canonically normalized weighted characters, `I^L(f)` depends only on the
invariant image `f_L`. -/
theorem invariant_congr (hE : P.Expansion) (hC : P.Canonical) (L : S.Levi) (f g : D.Test L)
    (h : P.trace L f = P.trace L g) : D.invariant L f = D.invariant L g := by
  rw [P.invariant_eq_discrete hE hC, P.invariant_eq_discrete hE hC, discrete, discrete, h]

/-- Given (6.4) and canonically normalized weighted characters, the distributions `I^L` do not
depend on the tests chosen to represent the invariant images `φ^L_M(f)`. -/
theorem invariant_lift_eq (hE : P.Expansion) (hC : P.Canonical)
    (ψ : ∀ L M : S.Levi, M < L → D.Test L → D.Test M)
    (hψ : ∀ L M h f, P.trace M (ψ L M h f) = P.trace M (D.lift L M h f)) (L : S.Levi)
    (f : D.Test L) : subtractProper D.coeff ψ D.J L f = D.invariant L f :=
  (subtractProper_lift (Q := fun M => P.Param M → ℂ) D.coeff D.lift ψ D.J P.trace
    (fun L M h f => (hψ L M h f).symm)
    (fun M _ f g h => P.invariant_congr hE hC M f g h) L f).symm

end Spectral

/-- The invariant local trace formula, Proposition 6.1 of *A stable trace formula III*: the right
sides of (6.1) and (6.2) are equal, given the two noninvariant expansions (6.3) and (6.4), the
integrability of the invariant orbital integrals and canonically normalized weighted
characters. -/
theorem invariant_local_trace_formula {S : LeviSystem F} {D : Tests.{u, v} S}
    (G : Geometric.{u, v, w} D) (P : Spectral.{u, v, z} D) (hG : G.Expansion)
    (hI : G.Integrable) (hE : P.Expansion) (hC : P.Canonical) (L : S.Levi) (f : D.Test L) :
    G.invariantSide L f = P.discrete L f := by
  rw [← G.invariant_eq_invariantSide hG hI L f, P.invariant_eq_discrete hE hC L f]

end Langlands.TraceFormula.Ordinary.LocalTrace
