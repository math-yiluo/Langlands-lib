import Langlands.TraceFormula.Ordinary.OutsideSymmetry

/-! Imaginary translations of partial products and their continued outside coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology ComplexConjugate RealInnerProductSpace
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate OutsideSplitting

namespace PartialL

/-- Translation by the imaginary displacement associated to the root coordinate `u`. -/
def translate (f : PartialL) (u : ℝ) : PartialL where
  scale := f.scale
  hs := f.hs
  value z := f.value (f.line z u)
  mero z _ := (f.mero (f.line z u) trivial).comp_analyticAt
    (g := fun z => f.line z u) (analyticAt_id.add analyticAt_const)
  nontrivial := by
    refine ⟨0, ?_⟩
    have ht : Tendsto (fun z => f.line z u) (𝓝[≠] 0) (𝓝[≠] f.line 0 u) :=
      ((hasDerivAt_id (0 : ℂ)).add_const _).tendsto_nhdsNE one_ne_zero
    exact ht.eventually (f.eventually_ne _)

variable {f : PartialL}

theorem FiniteOrder.translate (hf : f.FiniteOrder) (u : ℝ) : (f.translate u).FiniteOrder := by
  obtain ⟨P, Q, hp, hq, ⟨c, hc⟩, he⟩ := hf
  let b : ℂ := Complex.I * f.scale * u
  refine ⟨fun z => P (z + b), fun z => Q (z + b), ?_, ?_, ⟨c - b, ?_⟩, ?_⟩
  · simpa only [one_mul, add_comm b] using hp.affine b 1
  · simpa only [one_mul, add_comm b] using hq.affine b 1
  · simpa only [sub_add_cancel] using hc
  intro z hz
  apply he (z + b)
  have h : AnalyticAt ℂ (fun w => f.value (w + b)) ((z + b) - b) := by
    rw [add_sub_cancel_right]
    exact hz
  have hi : AnalyticAt ℂ (fun w => w - b) (z + b) := analyticAt_id.sub analyticAt_const
  have h' := h.comp (f := fun w => w - b) (x := z + b) hi
  simpa only [Function.comp_def, sub_add_cancel] using h'

theorem translate_ratio (f : PartialL) (u t : ℝ) :
    (f.translate u).ratio t = f.ratio (t + u) := by
  simp only [ratio, line, translate, Complex.ofReal_add, mul_add, add_assoc]

theorem translate_axisRatio (f : PartialL) (u t : ℝ) :
    (f.translate u).axisRatio t = f.axisRatio (t + u) := by
  rw [axisRatio, translate_ratio, axisRatio]

theorem FiniteOrder.phase_translate (hf : f.FiniteOrder) (u : ℝ) :
    phase (f.translate u).axisRatio = fun t => phase f.axisRatio (t + u) := by
  funext x
  have ht : Tendsto (fun y : ℝ => y + u) (𝓝[≠] x) (𝓝[≠] (x + u)) :=
    ((hasDerivAt_id x).add_const u).tendsto_nhdsNE one_ne_zero
  apply tendsto_nhds_unique (((hf.translate u).axisRatio_phase.1 x trivial).continuousAt.tendsto.mono_left
    (show 𝓝[≠] x ≤ 𝓝 x from nhdsWithin_le_nhds))
  apply (((hf.axisRatio_phase.1 (x + u) trivial).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).comp ht).congr'
  filter_upwards [ht.eventually (hf.mero_axisRatio.toMeromorphicNFOn_eq_self_on_nhdsNE
    (Set.mem_univ _)), (hf.translate u).mero_axisRatio.toMeromorphicNFOn_eq_self_on_nhdsNE
      (Set.mem_univ x)] with y h₁ h₂
  exact (h₁.trans (f.translate_axisRatio u y).symm).trans h₂.symm

theorem FiniteOrder.phaseSlope_translate (hf : f.FiniteOrder) (u : ℝ) (c : ℂ) (x : ℝ) :
    phaseSlope c (f.translate u).axisRatio x = phaseSlope c f.axisRatio (x + u) := by
  rw [phaseSlope, hf.phase_translate, deriv_comp_add_const, phaseSlope]

end PartialL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P : Finset E}

theorem partialCoefficient_translate {f : E → PartialL} (hf : ∀ β ∈ P, (f β).FiniteOrder)
    (hle : L ≤ a) (u : E) (x : ↥(a ⊓ Lᗮ)) :
    partialCoefficient R a P (fun β => (f β).translate (coord a u β)) L x =
      partialCoefficient R a P f L (x + (a ⊓ Lᗮ).orthogonalProjectionOnto u) := by
  unfold partialCoefficient polynomial
  refine Finset.sum_congr rfl fun J hJ => congrArg (· * _) (Finset.prod_congr rfl fun β hβ => ?_)
  obtain ⟨hb, hs⟩ := Finset.mem_inter.mp ((Finset.mem_powerset.mp hJ) hβ)
  have he : coord a ((x + (a ⊓ Lᗮ).orthogonalProjectionOnto u : ↥(a ⊓ Lᗮ)) : E) β =
      coord a x β + coord a u β := by
    rw [← coord_project hle hs u]
    simp only [coord, Submodule.coe_add, inner_add_right]
  rw [he]
  exact (hf β hb).phaseSlope_translate _ _ _

namespace Satake

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {U : HeckeSpectrum F G}
  {V : Finset (FinitePlace F)} {p q : U.Family V} {D : P → Weight U} {u : E}

/-- The local factors of `q` are the factors of `p` twisted in direction `u`. -/
def TranslatedFactors (a : Submodule ℝ E) (D : P → Weight U) (p q : U.Family V) (u : E) : Prop :=
  ∀ β : P, ∀ v ∉ V, ∀ z : ℂ,
    (block (D β) q v).factor z 0 = (block (D β) p v).factor
      (z + Complex.I * (D β).scale * coord a u β) 0

theorem Products.translate {f : E → PartialL} (hf : Products D p f)
    (he : TranslatedFactors a D p q u) :
    Products D q (fun β => (f β).translate (coord a u β)) := by
  intro β
  obtain ⟨hk, σ, hσ⟩ := hf β
  refine ⟨hk, σ, fun z hz => ?_⟩
  obtain ⟨hp, hn⟩ := hσ ((f β).line z (coord a u β)) (by
    simpa [PartialL.line, mul_assoc] using hz)
  refine ⟨hp.congr_fun fun v => ?_, hn⟩
  by_cases hv : v ∉ V
  · simp [hv, he β v hv, PartialL.line, hk]
  · simp [hv]

theorem FiniteOrder.translate (hp : FiniteOrder D p) (he : TranslatedFactors a D p q u) :
    FiniteOrder D q := by
  obtain ⟨f, hf, hg⟩ := hp
  exact ⟨_, hf.translate he, fun β hβ => (hg β hβ).translate _⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem r_translate (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hp : FiniteOrder D p) (hq : FiniteOrder D q) (he : TranslatedFactors a D p q u)
    (hL : L ∈ leviSpaces R a) (x : ↥(a ⊓ Lᗮ)) :
    r R a D q hq L x = r R a D p hp L (x + (a ⊓ Lᗮ).orthogonalProjectionOnto u) := by
  rw [r_eq hR ha hP hq hL (hp.choose_spec.1.translate he)]
  exact partialCoefficient_translate hp.choose_spec.2 ((mem_leviSpaces_iff hR ha L).mp hL).1 u x

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
