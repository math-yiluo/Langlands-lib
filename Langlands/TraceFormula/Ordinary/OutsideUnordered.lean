import Langlands.TraceFormula.Ordinary.OutsideSymmetry

/-! The slope at the origin depends only on the unordered pair of opposite local factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Filter
open scoped Topology ComplexConjugate
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.Stabilization.Global
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate

namespace PartialL

/-- Pair the value with the conjugate of its value at the conjugate argument. -/
def symmetricValue (f : PartialL) : ℂ → ℂ := f.value * f.reverse.value

/-- The product of the two normalized phases, with the same scale. -/
def symmetricPhase (f : PartialL) : ℝ → ℂ := phase f.axisRatio * phase f.reverse.axisRatio

variable {f g : PartialL}

theorem symmetricValue_mero (f : PartialL) : MeromorphicOn f.symmetricValue Set.univ :=
  f.mero.mul f.reverse.mero

theorem symmetricPhase_eq (hf : f.FiniteOrder) (hg : g.FiniteOrder) (hk : f.scale = g.scale)
    (he : ∀ z, f.symmetricValue =ᶠ[𝓝[≠] z] g.symmetricValue) :
    f.symmetricPhase = g.symmetricPhase := by
  funext t
  have hl (s : ℂ) : ∀ᶠ u in 𝓝[≠] t,
      f.symmetricValue (f.line s u) = g.symmetricValue (g.line s u) := by
    have h := (f.tendsto_line s t).eventually (he _)
    filter_upwards [h] with u hu
    rwa [show g.line s u = f.line s u by simp only [line, hk]]
  have hr : ∀ᶠ u in 𝓝[≠] t, f.ratio u * f.reverse.ratio u = g.ratio u * g.reverse.ratio u := by
    filter_upwards [hl 0, hl 1] with u h₀ h₁
    rw [ratio, ratio, ratio, ratio, div_mul_div_comm, div_mul_div_comm]
    exact congrArg₂ (· / ·) h₀ h₁
  have hc {p : PartialL} (hp : p.FiniteOrder) :
      Tendsto p.symmetricPhase (𝓝[≠] t) (𝓝 (p.symmetricPhase t)) :=
    (((hp.axisRatio_phase.1 t trivial).continuousAt.mul
      (hp.reverse.axisRatio_phase.1 t trivial).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
  apply tendsto_nhds_unique_of_eventuallyEq (hc hf) (hc hg)
  filter_upwards [hr, hf.mero_axisRatio.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ t),
    hf.reverse.mero_axisRatio.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ t),
    hg.mero_axisRatio.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ t),
    hg.reverse.mero_axisRatio.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ t)]
    with u hu h₁ h₂ h₃ h₄
  simp only [symmetricPhase, Pi.mul_apply, phase, h₁, h₂, h₃, h₄, axisRatio,
    div_mul_div_comm, ← map_mul, hu]

theorem FiniteOrder.symmetric_deriv (hf : f.FiniteOrder) :
    deriv f.symmetricPhase 0 / f.symmetricPhase 0 =
      2 * (deriv (phase f.axisRatio) 0 / phase f.axisRatio 0) := by
  have h₁ : phase f.axisRatio 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hf.axisRatio_phase.2]; exact one_ne_zero)
  have h₂ : phase f.reverse.axisRatio 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hf.reverse.axisRatio_phase.2]; exact one_ne_zero)
  have he := hf.phaseSlope_reverse 1 0
  simp only [phaseSlope, neg_zero, one_mul] at he
  rw [symmetricPhase, deriv_mul (hf.axisRatio_phase.1 0 trivial).differentiableAt
    (hf.reverse.axisRatio_phase.1 0 trivial).differentiableAt, Pi.mul_apply, two_mul]
  conv_rhs =>
    rhs
    rw [← he]
  field_simp

theorem slope_eq_of_symmetric (hf : f.FiniteOrder) (hg : g.FiniteOrder) (hk : f.scale = g.scale)
    (he : ∀ z, f.symmetricValue =ᶠ[𝓝[≠] z] g.symmetricValue) (c : ℂ) :
    phaseSlope c f.axisRatio 0 = phaseSlope c g.axisRatio 0 := by
  have h := hf.symmetric_deriv
  rw [symmetricPhase_eq hf hg hk he, hg.symmetric_deriv] at h
  exact congrArg (c * ·) (mul_left_cancel₀ two_ne_zero h.symm)

end PartialL

variable {V : Type*} {A : Set V} {B C : V → EulerBlock} {f g : PartialL}

/-- Pairing a factor at `z` with the conjugate at `conj z` removes the choice
of orientation at each place. -/
def EulerBlock.paired (B : EulerBlock) (z : ℂ) : ℂ :=
  B.factor z 0 * conj (B.factor (conj z) 0)

theorem HasEulerProduct.symmetric_germ (hf : HasEulerProduct A B f.value)
    (hg : HasEulerProduct A C g.value) (he : ∀ v ∈ A, ∀ z, (B v).paired z = (C v).paired z)
    (z : ℂ) : f.symmetricValue =ᶠ[𝓝[≠] z] g.symmetricValue := by
  obtain ⟨σ, hσ⟩ := hf
  obtain ⟨τ, hτ⟩ := hg
  have hright : ∀ᶠ w in 𝓝[≠] ((max σ τ + 1 : ℝ) : ℂ), max σ τ < w.re := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by rw [Set.mem_ofPred, Complex.ofReal_re]; exact lt_add_one _)
  have ho : meromorphicOrderAt (f.symmetricValue - g.symmetricValue)
      ((max σ τ + 1 : ℝ) : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hright] with w hw
    obtain ⟨hw₁, hw₂⟩ := max_lt_iff.mp hw
    have hp := (hσ w hw₁).1.mul ((hσ (conj w) hw₁).1.map (starRingEnd ℂ) Complex.continuous_conj)
    have hq := (hτ w hw₂).1.mul ((hτ (conj w) hw₂).1.map (starRingEnd ℂ) Complex.continuous_conj)
    apply sub_eq_zero.mpr
    apply HasProd.unique hp
    apply hq.congr_fun
    intro v
    by_cases hv : v ∈ A
    · simpa only [Pi.mul_apply, Function.comp_apply, Set.mulIndicator_of_mem hv,
        EulerBlock.paired] using he v hv w
    · simp [hv]
  have h := (f.symmetricValue_mero.sub g.symmetricValue_mero).meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ _) (Set.mem_univ z) ho
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp h] with w hw
  exact sub_eq_zero.mp hw

namespace Satake

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {U : HeckeSpectrum F G} {W : HeckeSpectrum F H}
  {T : Finset (FinitePlace F)} {p : U.Family T} {q : W.Family T}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Finset E} {D : P → Weight U} {D' : P → Weight W}

theorem r_paired_zero (R : Finset E) (a L : Submodule ℝ E)
    (hp : FiniteOrder D p) (hq : FiniteOrder D' q)
    (he : ∀ β : P, (D β).scale = (D' β).scale ∧
      ∀ v ∉ T, ∀ z, (block (D β) p v).paired z = (block (D' β) q v).paired z) :
    r R a D p hp L 0 = r R a D' q hq L 0 := by
  unfold r partialCoefficient OutsideRatios.polynomial
  refine Finset.sum_congr rfl fun J hJ => congrArg (· * _) (Finset.prod_congr rfl fun β hβ => ?_)
  have hb := (Finset.mem_inter.mp ((Finset.mem_powerset.mp hJ) hβ)).1
  obtain ⟨hk, hv⟩ := he ⟨β, hb⟩
  obtain ⟨h₁, h₂⟩ := hp.choose_spec.1 ⟨β, hb⟩
  obtain ⟨h₃, h₄⟩ := hq.choose_spec.1 ⟨β, hb⟩
  rw [show coord a ((0 : ↥(a ⊓ Lᗮ)) : E) β = 0 by simp [coord]]
  exact PartialL.slope_eq_of_symmetric (hp.choose_spec.2 β hb) (hq.choose_spec.2 β hb)
    (h₁.trans (hk.trans h₃.symm)) (h₂.symmetric_germ h₄ hv) _

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
