import Langlands.TraceFormula.SupportedLevelOrbits
import Langlands.TraceFormula.TwistedOrbitalProduct

/-! # Supported orbits for ordinary and twisted conjugation -/

noncomputable section
open Topology TopologicalSpace Function MeasureTheory MeasureTheory.Measure Set
open Langlands.QuotientIntegration
open scoped ENNReal

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.TraceFormula

variable {G P : Type*} [Group G] [Group P] (θ : P →* P) (γ : G) (δ : P)
local notation "A" => twistedCentralizer (MonoidHom.id G) γ
local notation "B" => twistedCentralizer θ δ
local notation "H" => Subgroup.prod A B

/-- The product of the two tests on a pair of conjugators. -/
def ordinaryTwistedTest (f : G → ℂ) (φ : P → ℂ) (x : G × P) : ℂ :=
  f (x.1⁻¹ * γ * x.1) * φ (x.2⁻¹ * δ * θ x.2)

theorem ordinaryTwistedTest_left (f : G → ℂ) (φ : P → ℂ) (h : H) (x : G × P) :
    ordinaryTwistedTest θ γ δ f φ (h.val * x) = ordinaryTwistedTest θ γ δ f φ x := by
  have h₁ := twistedConj_left_mul (MonoidHom.id G) γ ⟨h.val.1, h.property.1⟩ x.1
  have h₂ := twistedConj_left_mul θ δ ⟨h.val.2, h.property.2⟩ x.2
  exact congrArg₂ (· * ·) (congrArg f h₁) (congrArg φ h₂)

variable [TopologicalSpace G] [TopologicalSpace P] [IsTopologicalGroup G] [IsTopologicalGroup P]
  [SecondCountableTopology G] [SecondCountableTopology P]
  [MeasurableSpace (LeftQuotient A)] [BorelSpace (LeftQuotient A)]
  [MeasurableSpace (LeftQuotient B)] [BorelSpace (LeftQuotient B)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  (νA : Measure (LeftQuotient A)) (νB : Measure (LeftQuotient B))

/-- Integrating the descended product with the product quotient normalization
separates the two orbital factors. -/
theorem integral_ordinaryTwistedTest [SigmaFinite νA] [SigmaFinite νB]
    (f : G → ℂ) (φ : P → ℂ) :
    (∫ q, descend H (ordinaryTwistedTest θ γ δ f φ)
      (ordinaryTwistedTest_left θ γ δ f φ) q ∂productQuotientMeasure A B νA νB) =
    orbitalIntegral γ νA f * twistedOrbitalIntegral θ δ νB φ := by
  let : SecondCountableTopology (LeftQuotient A) := (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let : SecondCountableTopology (LeftQuotient B) := (leftQuotient_isOpenQuotientMap B).secondCountableTopology
  let e := (leftQuotientProdHomeomorph A B).symm
  let F := descend H (ordinaryTwistedTest θ γ δ f φ) (ordinaryTwistedTest_left θ γ δ f φ)
  calc
    _ = ∫ p, F (e p) ∂νA.prod νB := integral_map_equiv e.toMeasurableEquiv _
    _ = ∫ p : LeftQuotient A × LeftQuotient B,
        twistedOrbitFunction (MonoidHom.id G) γ f p.1 *
          twistedOrbitFunction θ δ φ p.2 ∂νA.prod νB := by
      refine integral_congr_ae (Filter.Eventually.of_forall ?_)
      rintro ⟨q, r⟩
      change f (q.out⁻¹ * γ * q.out) * φ (r.out⁻¹ * δ * θ r.out) =
        twistedOrbitFunction (MonoidHom.id G) γ f q * twistedOrbitFunction θ δ φ r
      exact congrArg₂ (· * ·)
        (congrArg (twistedOrbitFunction (MonoidHom.id G) γ f) (Quotient.out_eq q))
        (congrArg (twistedOrbitFunction θ δ φ) (Quotient.out_eq r))
    _ = _ := integral_prod_mul (twistedOrbitFunction (MonoidHom.id G) γ f)
      (twistedOrbitFunction θ δ φ)

variable [T2Space G] [T2Space P] [LocallyCompactSpace G] [LocallyCompactSpace P]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace P] [BorelSpace P]
variable (μ : Measure G) (ν : Measure P) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
  (μA : Measure A) (μB : Measure B) [SigmaFinite μA] [SigmaFinite μB]
  [IsMulRightInvariant μA] [IsMulRightInvariant μB]
  [IsFiniteMeasureOnCompacts μA] [IsFiniteMeasureOnCompacts μB]
  {Λ : Subgroup (G × P)} [DiscreteTopology Λ]
  [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)]
  [MeasurableSpace (LeftQuotient (Λ.subgroupOf H))]
  [BorelSpace (LeftQuotient (Λ.subgroupOf H))]
  {νΛ : Measure (LeftQuotient Λ)} {νΛH : Measure (LeftQuotient (Λ.subgroupOf H))}

/-- Count a finite parametrization of the supported free orbits at a
product level via the covolume and the two local orbital integrals. -/
theorem card_ordinaryTwistedTest [SigmaFinite νA] [SigmaFinite νB]
    (hθ : Continuous θ) (hΛ : Λ ≤ H)
    (hcA : IsCompatible A μ μA νA) (hcB : IsCompatible B ν μB νB)
    (hν : IsCompatible Λ (μ.prod ν) Measure.count νΛ)
    (hc : IsCompatible (Λ.subgroupOf H) (productSubgroupMeasure A B μA μB) Measure.count νΛH)
    (hfin : νΛH univ ≠ ∞)
    (K : OpenSubgroup G) (L : OpenSubgroup P)
    (hK : IsCompact (K : Set G)) (hL : IsCompact (L : Set P))
    (hmK : μ (K : Set G) = 1) (hmL : ν (L : Set P) = 1)
    (hLθ : ∀ l ∈ L, θ l ∈ L)
    (f : G → ℂ) (φ : P → ℂ) (hf : Continuous f) (hφ : Continuous φ)
    (hfK : ∀ k ∈ K, ∀ l ∈ K, ∀ x, f (k * x * l) = f x)
    (hφL : ∀ k ∈ L, ∀ l ∈ L, ∀ x, φ (k * x * l) = φ x)
    (hf1 : ∀ x, f x ≠ 0 → f x = 1) (hφ1 : ∀ x, φ x ≠ 0 → φ x = 1)
    (hfree : ∀ x, ordinaryTwistedTest θ γ δ f φ x ≠ 0 →
      ∀ l : Λ, x⁻¹ * l.val * x ∈ K.prod L → l = 1)
    {X : Type*} [Finite X] (e : X ≃ SupportedLevelOrbits Λ (K.prod L)
      (ordinaryTwistedTest θ γ δ f φ)) :
    (Nat.card X : ℂ) = ((νΛH univ).toReal : ℂ) *
      orbitalIntegral γ νA f * twistedOrbitalIntegral θ δ νB φ := by
  have hA : IsClosed (A : Set G) := isClosed_eq
    (show Continuous (fun x : G => x⁻¹ * γ * x) by fun_prop) continuous_const
  have hB : IsClosed (B : Set P) := isClosed_eq
    (show Continuous (fun x : P => x⁻¹ * δ * θ x) by fun_prop) continuous_const
  have hp := productQuotientMeasure_isCompatible A B μA μB hA hB μ ν νA νB hcA hcB
  have hm : μ.prod ν (K.prod L : Set (G × P)) = 1 := by
    change μ.prod ν ((K : Set G) ×ˢ (L : Set P)) = 1
    rw [Measure.prod_prod, hmK, hmL, one_mul]
  have hmeas : Measurable (ordinaryTwistedTest θ γ δ f φ) := by
    apply Continuous.measurable
    unfold ordinaryTwistedTest
    fun_prop
  have hr : ∀ k : K.prod L, ∀ x, ordinaryTwistedTest θ γ δ f φ (x * k.val) =
      ordinaryTwistedTest θ γ δ f φ x := by
    rintro ⟨⟨k, l⟩, hk, hl⟩ ⟨x, y⟩
    simp only [ordinaryTwistedTest, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, map_mul]
    simpa only [mul_assoc] using congrArg₂ (· * ·)
      (hfK _ (K.inv_mem hk) k hk (x⁻¹ * γ * x))
      (hφL _ (L.inv_mem hl) _ (hLθ l hl) (y⁻¹ * δ * θ y))
  have h1 : ∀ x, ordinaryTwistedTest θ γ δ f φ x ≠ 0 → ordinaryTwistedTest θ γ δ f φ x = 1 := by
    intro x hx
    unfold ordinaryTwistedTest at *
    rw [hf1 _ (left_ne_zero_of_mul hx), hφ1 _ (right_ne_zero_of_mul hx), one_mul]
  rw [mul_assoc, ← integral_ordinaryTwistedTest θ γ δ νA νB f φ]
  exact (card_supportedLevelOrbits_eq_covolume_mul_integral (hA.prod hB) hΛ hν hp hc hfin
    (K.prod L) (hK.prod hL) hm _ hmeas (ordinaryTwistedTest_left θ γ δ f φ) hr hfree h1 e).2

end Langlands.TraceFormula
