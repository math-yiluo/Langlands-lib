import Langlands.TraceFormula.TwistedDiscrete.RestrictedTestLevel
import Langlands.Analysis.FiniteDimensionalInterpolation
import Langlands.Global.AdelicHilbertCompactProfiles

/-! # From compact profiles to the scalar translate estimate -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis

namespace Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section General

variable {A : Type*} [Group A] {ρ : Representation ℂ A H} {D : Submodule ℂ H}
  {f : A → ℂ} {x : H}

/-- A pointwise dependence between translates also holds in the translate space. -/
theorem translateSpace_relation (hx : x ∈ translateSpace ρ D f) (b : A) {m : ℕ}
    (g : Fin m → A) (c : Fin m → ℂ) (hf : ∀ y, f (b⁻¹ * y) = ∑ i, c i * f ((g i)⁻¹ * y)) :
    ρ b x = ∑ i, c i • ρ (g i) x := by
  have he := hx.2 (m+1) (Fin.cons (-1) c) (Fin.cons b g) (by
    intro y
    rw [Fin.sum_univ_succ]
    simp [hf y])
  rw [Fin.sum_univ_succ] at he
  simpa using (neg_add_eq_zero.mp (show -(ρ b x) + (∑ i, c i • ρ (g i) x) = 0 by
    simpa using he))

theorem translateSpace_fixed (hx : x ∈ translateSpace ρ D f) (b : A)
    (hf : ∀ y, f (b⁻¹ * y) = f y) : ρ b x = x := by
  simpa using translateSpace_relation hx b (m := 1) (fun _ => 1) (fun _ => 1)
    (fun y => by simp [hf y])

/-- Interpolation of the scalar translates transfers to every matrix coefficient. -/
theorem translateSpace_profile (hx : x ∈ translateSpace ρ D f) {K : Type*} (j : K → A)
    (E : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ E]
    (hf : ∀ y, (fun k => f ((j k)⁻¹ * y)) ∈ E) (ℓ : H →L[ℂ] ℂ) :
    (fun k => ℓ (ρ (j k) x)) ∈ E := by
  obtain ⟨m, t, u, hu, hu'⟩ := exists_interpolation E
  have he (k : K) : ρ (j k) x = ∑ i, (u i k) • ρ (j (t i)) x := by
    apply translateSpace_relation hx (j k) (fun i => j (t i)) (fun i => u i k)
    intro y
    exact (hu' _ (hf y) k).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have h : (fun k => ℓ (ρ (j k) x)) = ∑ i, ℓ (ρ (j (t i)) x) • u i := by
    funext k
    rw [he k, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact mul_comm _ _
  rw [h]
  exact E.sum_mem fun i _ => E.smul_mem _ (hu i)

omit [Group A] in
/-- An integrable majorant for the finite factor converts uniform approximation on
one compact set into integrable approximants and an integral error bound. -/
theorem weighted_error [MeasurableSpace A] {P : Type*} [MeasurableSpace P]
    (m : Measure A) (p : A → P) (hp : Measurable p) (w : A → ℂ) (hw : Measurable w)
    (f a : P → ℂ) (hi : Integrable (fun x => f (p x) * w x) m) (ha : Measurable a)
    {S : Set P} {u : A → ℝ} (hu : Integrable u m) (hu0 : ∀ x, 0 ≤ u x)
    (hwu : ∀ x, p x ∈ S → ‖w x‖ ≤ u x) (hout : ∀ y, y ∉ S → f y = a y)
    {ε : ℝ} (he : 0 ≤ ε) (herr : ∀ y, ‖f y - a y‖ ≤ ε) :
    Integrable (fun x => a (p x) * w x) m ∧
    (∫ x, ‖f (p x) * w x - a (p x) * w x‖ ∂m) ≤ ε * ∫ x, u x ∂m := by
  let v (x : A) := f (p x) * w x - a (p x) * w x
  have hv (x : A) : ‖v x‖ ≤ ε * u x := by
    dsimp only [v]
    by_cases hx : p x ∈ S
    · rw [← sub_mul, norm_mul]
      exact mul_le_mul (herr _) (hwu _ hx) (norm_nonneg _) he
    · rw [hout _ hx, sub_self, norm_zero]
      exact mul_nonneg he (hu0 _)
  have huv := hu.const_mul ε
  have hiv : Integrable v m := huv.mono' (hi.aestronglyMeasurable.sub
    ((ha.comp hp).mul hw).aestronglyMeasurable) (Eventually.of_forall hv)
  constructor
  · simpa [v, Pi.sub_def] using hi.sub hiv
  · rw [← integral_const_mul]
    exact integral_mono hiv.norm huv hv

end General

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Place" => Langlands.Global.FinitePlace F
local notation "Gₚ" => fun p : Place => PlaceGroupPoints F G (Sum.inr p)
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "μ" => (Measure.haar : Measure A)

/-- A uniform polynomial bound at each fixed finite level, in terms of the dimension of
an allowed space of scalar compact profiles. -/
def HasPolynomialProfileBound (ρ : Representation ℂ A H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (D : Submodule ℂ H) (K : Subgroup G∞) : Prop :=
  ∀ J : OpenSubgroup Af, ∃ (e : ℕ) (M : ℝ), 0 ≤ M ∧
    ∀ (E : Submodule ℂ (K → ℂ)), FiniteDimensional ℂ E → ∀ (X : Submodule ℂ H), X ≤ D →
      (∀ x ∈ X, ∀ b ∈ J, ρ (ofFinite F G b) x = x) →
      X ≤ hilbertCompactProfileSubspace (boundedAction ρ hρ) K E →
      FiniteDimensional ℂ X ∧ (Module.finrank ℂ X : ℝ) ≤ M * (Module.finrank ℂ E : ℝ)^e

/-- Uniform approximation on a common compact set with polynomially many compact profiles. -/
def HasRapidProfileApproximation {P : Type*} [Group P] [TopologicalSpace P] [MeasurableSpace P]
    (K : Subgroup P) (f : P → ℂ) : Prop :=
  ∃ d : ℕ, ∀ r : ℕ, ∃ (B C : ℝ) (S : Set P) (a : ℕ → P → ℂ) (E : ℕ → Submodule ℂ (K → ℂ)),
    0 ≤ B ∧ 0 ≤ C ∧ IsCompact S ∧ (∀ n, Measurable (a n)) ∧ (∀ n y, y ∉ S → f y = a n y) ∧
    (∀ n y, ‖f y - a n y‖ ≤ C / ((n : ℝ)+1)^r) ∧ (∀ n, FiniteDimensional ℂ (E n)) ∧
    (∀ n, (Module.finrank ℂ (E n) : ℝ) ≤ B * ((n : ℝ)+1)^d) ∧
    (∀ n y, (fun k : K => a n ((k.val)⁻¹ * y)) ∈ E n)


set_option maxHeartbeats 650000 in
/-- The scalar estimate follows from compact approximation and a polynomial profile bound
for the chosen subspace. The approximants keep the entire finite factor. -/
theorem hasTranslateEstimate_of_profiles (ρ : Representation ℂ A H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (D : Submodule ℂ H) (K : Subgroup G∞) (L : ∀ p : Place, OpenSubgroup (Gₚ p))
    (V : Finset Place) (f : G∞ → ℂ) (fs : ∀ p : Place, SchwartzBruhat (Gₚ p))
    (hc : Continuous f) (hi : Integrable (restrictedAdelicTest L V f fs) μ)
    (hp : HasPolynomialProfileBound ρ hρ D K) (ha : HasRapidProfileApproximation K f) :
    HasTranslateEstimate ρ μ D (restrictedAdelicTest L V f fs) := by
  classical
  by_cases hz : restrictedAdelicTest L V f fs =ᵐ[μ] 0
  · exact hasTranslateEstimate_of_ae_zero ρ μ D hz
  obtain ⟨J, w, hw, hwInf, hwJ, htest⟩ := exists_restricted_weight L V f fs hz
  have heq : restrictedAdelicTest L V f fs = fun x => f (infinite F G x) * w x :=
    funext (htest f)
  rw [heq] at hi hz ⊢
  have hn : ∃ t, f t ≠ 0 := by
    by_contra! hall
    exact hz (Eventually.of_forall fun x => by simp [hall])
  obtain ⟨e, M, hM, hdim⟩ := hp J
  obtain ⟨d, h⟩ := ha
  obtain ⟨B, C, S, a, E, hB, hC, hS, ha, hout, herr, hE, hsize, ht⟩ := h (d * e + 2)
  obtain ⟨u, hu, hu0, hwu⟩ := exists_integrable_majorant (infinite F G).toMonoidHom
    (ofInfinite F G) (infinite_ofInfinite F G) μ w hwInf f hc hn hi hS
  let b (n : ℕ) (x : A) := a n (infinite F G x) * w x
  have hweighted (n : ℕ) := weighted_error μ (infinite F G) (infinite F G).continuous.measurable
    w hw.measurable f (a n) hi (ha n) hu hu0 hwu (hout n) (by positivity) (herr n)
  have hX (n : ℕ) : FiniteDimensional ℂ (translateSpace ρ D (b n)) ∧
      (Module.finrank ℂ (translateSpace ρ D (b n)) : ℝ) ≤ M * (Module.finrank ℂ (E n) : ℝ)^e := by
    let := hE n
    refine hdim (E n) (hE n) (translateSpace ρ D (b n)) (fun _ hx => hx.1) ?_ ?_
    · intro x hx t ht'
      apply translateSpace_fixed hx
      intro y
      have hw' := hwJ _ (J.inv_mem ht') y
      rw [map_inv] at hw'
      simp only [b, hw', map_mul, map_inv, infinite_ofFinite, inv_one, one_mul]
    · intro x hx
      rw [mem_hilbertCompactProfileSubspace]
      intro ℓ
      apply translateSpace_profile hx (fun k : K => ofInfinite F G k.val) (E n) _ ℓ
      intro y
      have hw' (k : K) : w ((ofInfinite F G k.val)⁻¹ * y) = w y := by
        rw [← map_inv, hwInf]
      simpa only [b, hw', map_mul, map_inv, infinite_ofInfinite, Pi.smul_def, smul_eq_mul,
        mul_comm (w y)] using (E n).smul_mem (w y) (ht n (infinite F G y))
  refine ⟨b, d * e, M * B ^ e, C * ∫ x, u x ∂μ, by positivity,
    mul_nonneg hC (integral_nonneg hu0), fun n => (hweighted n).1, fun n => (hX n).1, ?_, ?_⟩
  · intro n
    refine (hX n).2.trans ?_
    rw [pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hsize n) e) hM
  · intro n
    exact (hweighted n).2.trans_eq (div_mul_eq_mul_div _ _ _)

end Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
