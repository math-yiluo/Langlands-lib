import Langlands.Theta.FourierWeil.FiniteTransport
import Langlands.Theta.Metaplectic.InducedOperator
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Finite measure normalization and comparison with the integral operators -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup MeasureTheory
open Langlands.HarmonicAnalysis
open Langlands.LinearMap.BilinForm (isometryGroup)
open scoped ComplexConjugate

universe u

/-- A finite invariant measure on a finite discrete group is specified by one point mass. -/
theorem invariant_eq_count {G : Type*} [AddGroup G] [Finite G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] :
    μ = ENNReal.ofReal (μ.real {0}) • Measure.count := by
  apply Measure.ext_of_singleton
  intro a
  have e : (fun x => a + x) ⁻¹' ({a} : Set G) = {0} := by ext x; simp
  rw [Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ _), ← measure_preimage_add μ a {a}, e]

private theorem finite_exhaustion (X : Type*) [AddGroup X] [Finite X] [TopologicalSpace X]
    [DiscreteTopology X] : CompactOpenExhaustion X where
  exists_superset _ _ := ⟨⊤, (Set.toFinite _).isCompact, isOpen_discrete _, fun _ _ => trivial⟩
  exists_subset _ h := ⟨⊥, (Set.toFinite _).isCompact, isOpen_discrete _, fun x hx => by
    rw [AddSubgroup.mem_bot.mp hx]
    exact mem_of_mem_nhds h⟩

/-- Point mass of the dual measure, obtained from Fourier inversion at the origin. -/
theorem finite_dual_mass {X Y : Type*} [AddCommGroup X] [Finite X] [TopologicalSpace X]
    [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup Y] [Finite Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {α : X → Y → ℂ} (h : IsPerfectBicharacter α)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    (pairingDualMeasure μ α).real {0} = 1 / ((Nat.card Y : ℝ) * μ.real {0}) := by
  classical
  let _ := finite_exhaustion X
  let _ := finite_exhaustion Y
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let ν := pairingDualMeasure μ α
  have : ν.IsAddHaarMeasure := isAddHaarMeasure_pairingDualMeasure h μ
  let φ : X → ℂ := fun x => if x = 0 then 1 else 0
  have hφ : φ ∈ schwartzBruhatSubmodule X :=
    ⟨fun _ => isOpen_discrete _, (Set.toFinite _).isCompact⟩
  have hx (y : Y) : pairingFourier μ α φ y = (μ.real {0} : ℂ) := by
    rw [pairingFourier_apply, integral_fintype Integrable.of_finite, Fintype.sum_eq_single 0]
    · simp [φ, h.map_zero_left, Complex.real_smul]
    · intro x hx
      simp [φ, hx]
  have e := pairingFourierDual_pairingDualMeasure_pairingFourier h μ hφ 0
  change pairingFourierDual ν α (pairingFourier μ α φ) 0 = φ (-0)
    at e
  rw [pairingFourierDual_apply, invariant_eq_count ν, integral_smul_measure, integral_count,
    ENNReal.toReal_ofReal measureReal_nonneg, Complex.real_smul] at e
  simp only [h.map_zero_left, hx, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    neg_zero, φ, ite_true] at e
  have er : ν.real {0} * ((Nat.card Y : ℝ) * μ.real {0}) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast e
  rw [one_div]
  exact eq_inv_of_mul_eq_one_left er

/-- The scalar remaining from the density in (A.8.1) after integration with point mass `d`.
The two product equations are the measure decompositions along the two flags. -/
theorem density_cancel {v y a b c d n : ℝ} (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < n) (e₁ : y * c * a = v) (e₂ : y * d * b = v) :
    Real.sqrt ((1 / (n * d)) / c) * d = Real.sqrt (a / b) * (Real.sqrt n)⁻¹ := by
  have e : c * a = d * b := mul_left_cancel₀ hy.ne' (by rw [← mul_assoc, ← mul_assoc, e₁, e₂])
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    inv_pow, Real.sq_sqrt hn.le]
  field_simp
  nlinarith

variable {k V : Type u} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {ψ : AddChar k ℂ} {L M N : Submodule k V}

theorem transport_leftActionMap (g : isometryGroup η) (f : lagrangianEquivariantSubmodule η ψ L) :
    (transport ψ g L f).val = leftActionMap g f.val := rfl

variable [Finite V]

/-- Quotient pairing with point mass `a`. -/
def measuredPair (a : ℝ) (f g : lagrangianEquivariantSubmodule η ψ L) : ℂ :=
  (a : ℂ) * modelPair f g

/-- Fourier operator with point masses `a` on the source quotient and `b` on the target. -/
def measuredFourier (ha : η.IsAlt) (ψ : AddChar k ℂ) (hM : IsLagrangian η M)
    (L : Submodule k V) (a b : ℝ) := (Real.sqrt (a / b) : ℂ) • fourier ha ψ hM L

section Integral

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

local instance finiteQuotient {W : Type u} [AddCommGroup W] [Module k W] [Finite W]
    (S : Submodule k W) : Finite (W ⧸ S) :=
  Finite.of_surjective S.mkQ S.mkQ_surjective

theorem measuredPair_integral [Finite k] {a : ℝ} (ha : 0 < a) (r : V ⧸ L → V)
    (hr : ∀ q, Submodule.Quotient.mk (r q) = q) (f g : lagrangianEquivariantSubmodule η ψ L) :
    measuredPair a f g = ∫ q, f.val (r q) * conj (g.val (r q)) ∂(ENNReal.ofReal a • Measure.count) := by
  let _ := Fintype.ofFinite (V ⧸ L)
  rw [measuredPair, modelPair_quotient r hr, integral_smul_measure, ENNReal.toReal_ofReal ha.le,
    integral_count, Complex.real_smul]

theorem fourier_integrable (ha : η.IsAlt) (hM : IsLagrangian η M)
    (μ : Measure (M ⧸ L.comap M.subtype)) [IsFiniteMeasure μ]
    (f : lagrangianEquivariantSubmodule η ψ L) (z : V) :
    Integrable (lagrangianIntegrandQ ha (fun _ hx _ hy => hM.pair_eq_zero hx hy) f z) μ :=
  Integrable.of_finite

theorem fourier_intertwiner (ha : η.IsAlt) (hM : IsLagrangian η M)
    (f : lagrangianEquivariantSubmodule η ψ L) (z : V) :
    (fourier ha ψ hM L f).val z = (Real.sqrt (Nat.card (M ⧸ L.comap M.subtype)) : ℂ)⁻¹ *
      lagrangianIntertwiner ha (fun _ hx _ hy => hM.pair_eq_zero hx hy) Measure.count f z := by
  let _ := Fintype.ofFinite (M ⧸ L.comap M.subtype)
  rw [fourier_quotient, lagrangianIntertwiner, integral_count]

theorem rotation_inducedOperator (ha : η.IsAlt) (hL : IsLagrangian η L) (g : isometryGroup η)
    (f : lagrangianEquivariantSubmodule η ψ L) (z : V) :
    (rotation ha ψ hL g f).val z = (Real.sqrt (Nat.card (L ⧸ (translate g L).comap L.subtype)) : ℂ)⁻¹ *
      inducedOperator ha (fun _ hx _ hy => hL.pair_eq_zero hx hy) g Measure.count f z := by
  rw [rotation_apply, fourier_intertwiner]
  rfl

/-- The integral with the finite dual density, for arbitrary positive compatible masses. -/
theorem measuredFourier_integral (ha : η.IsAlt) (hM : IsLagrangian η M)
    {v y a b c d : ℝ} (hy : 0 < y) (h₁ : 0 < a) (h₂ : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (e₁ : y * c * a = v) (e₂ : y * d * b = v)
    (f : lagrangianEquivariantSubmodule η ψ L) (z : V) :
    (measuredFourier ha ψ hM L a b f).val z =
      (Real.sqrt ((1 / ((Nat.card (M ⧸ L.comap M.subtype) : ℝ) * d)) / c) : ℂ) *
      lagrangianIntertwiner ha (fun _ hx _ hy => hM.pair_eq_zero hx hy)
        (ENNReal.ofReal d • Measure.count) f z := by
  have hn : 0 < (Nat.card (M ⧸ L.comap M.subtype) : ℝ) := by exact_mod_cast Nat.card_pos
  change (Real.sqrt (a / b) : ℂ) * (fourier ha ψ hM L f).val z = _
  rw [fourier_intertwiner, lagrangianIntertwiner, lagrangianIntertwiner, integral_smul_measure,
    ENNReal.toReal_ofReal hd.le, Complex.real_smul, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, density_cancel hy h₁ h₂ hc hd hn e₁ e₂, Complex.ofReal_mul,
    Complex.ofReal_inv]

end Integral

theorem measuredFourier_rescale (ha : η.IsAlt) (hM : IsLagrangian η M) (L : Submodule k V)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a b : ℝ) :
    measuredFourier ha ψ hM L (s * a) (t * b) =
      (Real.sqrt (s / t) : ℂ) • measuredFourier ha ψ hM L a b := by
  rw [measuredFourier, measuredFourier, mul_div_mul_comm, Real.sqrt_mul (div_pos hs ht).le,
    Complex.ofReal_mul, smul_smul]

theorem measuredFourier_heis (ha : η.IsAlt) (hM : IsLagrangian η M) (a b : ℝ)
    (x : HeisenbergGroup η) (f : lagrangianEquivariantSubmodule η ψ L) :
    measuredFourier ha ψ hM L a b (heis ha ψ L x f) =
      heis ha ψ M x (measuredFourier ha ψ hM L a b f) := by
  rw [measuredFourier, LinearMap.smul_apply, LinearMap.smul_apply, fourier_heis, map_smul]

theorem measuredFourier_inverse (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) {a b : ℝ} (h₁ : 0 < a) (h₂ : 0 < b)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    measuredFourier ha ψ hL M b a (measuredFourier ha ψ hM L a b f) = f := by
  rw [measuredFourier, measuredFourier, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    fourier_inverse ha hψ hL hM, smul_smul, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (div_pos h₂ h₁).le, div_mul_div_cancel₀ h₁.ne', div_self h₂.ne',
    Real.sqrt_one, Complex.ofReal_one, one_smul]

variable [Finite k]

theorem measuredFourier_unitary (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) {a b : ℝ} (h₁ : 0 < a) (h₂ : 0 < b)
    (f g : lagrangianEquivariantSubmodule η ψ L) :
    measuredPair b (measuredFourier ha ψ hM L a b f) (measuredFourier ha ψ hM L a b g) =
      measuredPair a f g := by
  have h (u v : lagrangianEquivariantSubmodule η ψ M) (r : ℝ) :
      modelPair ((r : ℂ) • u) ((r : ℂ) • v) = (r : ℂ) ^ 2 * modelPair u v := by
    change (Nat.card M : ℂ)⁻¹ * ambientPair ((r : ℂ) • u.val) ((r : ℂ) • v.val) = _
    rw [ambientPair_smul_left, ambientPair_smul_right, Complex.conj_ofReal, modelPair]
    ring
  rw [measuredPair, measuredPair, measuredFourier, LinearMap.smul_apply, LinearMap.smul_apply,
    h, fourier_unitary ha hψ hL hM, ← Complex.ofReal_pow, Real.sq_sqrt (div_pos h₁ h₂).le,
    ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ h₂.ne']

theorem measuredFourier_comp (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) (hN : IsLagrangian η N) {a b c : ℝ} (h₂ : 0 < b)
    (h₃ : 0 < c) (f : lagrangianEquivariantSubmodule η ψ N) :
    measuredFourier ha ψ hL M b a (measuredFourier ha ψ hM N c b f) =
      (maslovPhase η hψ L M N : ℂ) • measuredFourier ha ψ hL N c a f := by
  rw [measuredFourier, measuredFourier, measuredFourier, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, fourier_comp ha hψ hL hM hN, smul_smul, ← Complex.ofReal_mul,
    mul_comm (Real.sqrt _), ← Real.sqrt_mul (div_pos h₃ h₂).le, div_mul_div_cancel₀ h₂.ne', smul_comm]

end Langlands.Theta.FourierWeil
