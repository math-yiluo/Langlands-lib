import Langlands.TraceFormula.Ordinary.OutsideReference

/-! # Reversal of the spectral parameter and conjugation of Euler factors -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology ComplexConjugate RealInnerProductSpace
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate OutsideSplitting

namespace PartialL

/-- The quotient of the opposite normalizing ratio by the original one. -/
def axisRatio (f : PartialL) (t : ℝ) : ℂ := conj (f.ratio t) / f.ratio t

variable {f : PartialL}

theorem FiniteOrder.mero_axisRatio (hf : f.FiniteOrder) :
    MeromorphicOn f.axisRatio Set.univ :=
  hf.opposite.meromorphic f.eventually_domain

theorem FiniteOrder.axisRatio_phase (hf : f.FiniteOrder) :
    AnalyticOnNhd ℝ (phase f.axisRatio) Set.univ ∧ ∀ t, ‖phase f.axisRatio t‖ = 1 := by
  refine analytic_phase hf.mero_axisRatio f.dense_domain ?_
  intro t ht
  rw [axisRatio, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (f.analytic_ratio ht).2)]

theorem reverse_ratio (f : PartialL) (t : ℝ) :
    f.reverse.ratio t = conj (f.ratio (-t)) := by
  rw [← reflect_ratio]
  have he (s : ℂ) : f.reverse.line s t = f.reflect.line s (-t) := by
    simpa using f.reverse_line s (-t)
  unfold ratio
  rw [he, he]
  rfl

theorem axisRatio_reverse (f : PartialL) (t : ℝ) :
    f.reverse.axisRatio t = (f.axisRatio (-t))⁻¹ := by
  rw [axisRatio, reverse_ratio, starRingEnd_self_apply, axisRatio, inv_div]

theorem FiniteOrder.phase_reverse (hf : f.FiniteOrder) :
    phase f.reverse.axisRatio = fun t => (phase f.axisRatio (-t))⁻¹ := by
  funext x
  have ht : Tendsto (fun y : ℝ => -y) (𝓝[≠] x) (𝓝[≠] (-x)) :=
    (hasDerivAt_id x).neg.tendsto_nhdsNE (by simp)
  have hn : phase f.axisRatio (-x) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hf.axisRatio_phase.2]; exact one_ne_zero)
  apply tendsto_nhds_unique ((hf.reverse.axisRatio_phase.1 x trivial).continuousAt.tendsto.mono_left
    (show 𝓝[≠] x ≤ 𝓝 x from nhdsWithin_le_nhds))
  have hl := ((hf.axisRatio_phase.1 (-x) trivial).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).comp ht
  apply (hl.inv₀ hn).congr'
  filter_upwards [ht.eventually (hf.mero_axisRatio.toMeromorphicNFOn_eq_self_on_nhdsNE
    (Set.mem_univ _)), hf.reverse.mero_axisRatio.toMeromorphicNFOn_eq_self_on_nhdsNE
      (Set.mem_univ x)] with y h₁ h₂
  exact ((congrArg Inv.inv h₁).trans (f.axisRatio_reverse y).symm).trans h₂.symm

theorem FiniteOrder.phaseSlope_reverse (hf : f.FiniteOrder) (c : ℂ) (x : ℝ) :
    phaseSlope c f.reverse.axisRatio x = phaseSlope c f.axisRatio (-x) := by
  have hd : DifferentiableAt ℝ (fun t => phase f.axisRatio (-t)) x :=
    (hf.axisRatio_phase.1 (-x) trivial).differentiableAt.comp x (differentiableAt_id.neg)
  have hn : phase f.axisRatio (-x) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hf.axisRatio_phase.2]; exact one_ne_zero)
  unfold phaseSlope
  rw [hf.phase_reverse, deriv_fun_inv'' hd hn, deriv_comp_neg]
  field_simp

end PartialL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P : Finset E}

/-- Simultaneous reversal of every partial product acts by negation on the Levi quotient. -/
theorem partialCoefficient_reverse {f : E → PartialL} (hf : ∀ β ∈ P, (f β).FiniteOrder)
    (x : ↥(a ⊓ Lᗮ)) :
    partialCoefficient R a P (fun β => (f β).reverse) L x =
      partialCoefficient R a P f L (-x) := by
  unfold partialCoefficient polynomial
  refine Finset.sum_congr rfl fun J hJ => congrArg (· * _) (Finset.prod_congr rfl fun β hβ => ?_)
  have hb := (Finset.mem_inter.mp ((Finset.mem_powerset.mp hJ) hβ)).1
  have he : coord a ((-x : ↥(a ⊓ Lᗮ)) : E) β = -coord a x β := by
    simp only [coord, Submodule.coe_neg, inner_neg_right]
  rw [he]
  exact (hf β hb).phaseSlope_reverse _ _

namespace Satake

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {U : HeckeSpectrum F G}
  {V : Finset (FinitePlace F)} {p q : U.Family V} {D : P → Weight U}

/-- Placewise conjugacy of untwisted Euler factors for a common set of weights. -/
def ConjugateFactors (D : P → Weight U) (p q : U.Family V) : Prop :=
  ∀ β : P, ∀ v ∉ V, ∀ z : ℂ,
    (block (D β) q v).factor z 0 = conj ((block (D β) p v).factor (conj z) 0)

theorem Products.reverse {f : E → PartialL} (hf : Products D p f)
    (he : ConjugateFactors D p q) : Products D q (fun β => (f β).reverse) := by
  intro β
  obtain ⟨hk, σ, hσ⟩ := hf β
  refine ⟨hk, σ, fun z hz => ?_⟩
  obtain ⟨hp, hn⟩ := hσ (conj z) hz
  refine ⟨(hp.map (starRingEnd ℂ) Complex.continuous_conj).congr_fun fun v => ?_, ?_⟩
  · by_cases hv : v ∉ V
    · simp [hv, he β v hv]
    · simp [hv]
  · exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hn

theorem FiniteOrder.reverse (hp : FiniteOrder D p) (he : ConjugateFactors D p q) :
    FiniteOrder D q := by
  obtain ⟨f, hf, hg⟩ := hp
  exact ⟨_, hf.reverse he, fun β hβ => (hg β hβ).reverse⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem r_reverse (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hp : FiniteOrder D p) (hq : FiniteOrder D q) (he : ConjugateFactors D p q)
    (hL : L ∈ leviSpaces R a) (x : ↥(a ⊓ Lᗮ)) :
    r R a D q hq L x = r R a D p hp L (-x) := by
  rw [r_eq hR ha hP hq hL (hp.choose_spec.1.reverse he)]
  exact partialCoefficient_reverse hp.choose_spec.2 x

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
