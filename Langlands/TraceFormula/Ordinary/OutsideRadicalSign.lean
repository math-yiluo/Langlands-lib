import Langlands.TraceFormula.Ordinary.OutsideFinitePairs

/-! # Swapping the two radical conventions in the chamber ratios -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology ComplexConjugate RealInnerProductSpace
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate OutsideSplitting

theorem EulerBlock.Opposite.symm {B C : EulerBlock} (h : B.Opposite C) : C.Opposite B := by
  refine ⟨h.1.symm, by rw [h.2.1, neg_neg], fun z => ?_⟩
  simpa using (congrArg (starRingEnd ℂ) (h.2.2 (conj z))).symm

namespace PartialL
variable {f : PartialL}

theorem FiniteOrder.phase_reflect (hf : f.FiniteOrder) :
    phase f.reflect.axisRatio = fun t => (phase f.axisRatio t)⁻¹ := by
  funext x
  have hn : phase f.axisRatio x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hf.axisRatio_phase.2]; exact one_ne_zero)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hf.reflect.axisRatio_phase.1 x trivial).continuousAt.tendsto.mono_left
      (show 𝓝[≠] x ≤ 𝓝 x from nhdsWithin_le_nhds))
    (((hf.axisRatio_phase.1 x trivial).continuousAt.tendsto.inv₀ hn).mono_left nhdsWithin_le_nhds)
  filter_upwards [hf.mero_axisRatio.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ x),
    hf.reflect.mero_axisRatio.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ x)] with t h₁ h₂
  simp only [phase, h₁, h₂, axisRatio, reflect_ratio, starRingEnd_self_apply, inv_div]

theorem FiniteOrder.phaseSlope_reflect (hf : f.FiniteOrder) (c : ℂ) (x : ℝ) :
    phaseSlope c f.reflect.axisRatio x = -phaseSlope c f.axisRatio x := by
  have hn : phase f.axisRatio x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hf.axisRatio_phase.2]; exact one_ne_zero)
  unfold phaseSlope
  rw [hf.phase_reflect, deriv_fun_inv'' (hf.axisRatio_phase.1 x trivial).differentiableAt hn]
  field_simp

end PartialL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P : Finset E}

/-- The sign obtained on the relative parameter space by swapping all radicals. -/
def radicalSign (a L : Submodule ℝ E) : ℂ := (-1) ^ Module.finrank ℝ ↥(a ⊓ Lᗮ)

theorem polynomial_scale (hR : IsRootSet R) (ha : IsLeviSpace R a) (hL : L ∈ leviSpaces R a)
    {b d : E → ℝ → ℂ} (c : ℂ) (he : ∀ β ∈ P, ∀ t, d β t = c * b β t)
    (x : ↥(a ⊓ Lᗮ)) :
    polynomial R a P d L x = c ^ Module.finrank ℝ ↥(a ⊓ Lᗮ) * polynomial R a P b L x := by
  obtain ⟨hS, ha', hz⟩ := subsystem_geometry hR ha hL
  unfold polynomial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hs := Finset.mem_powerset.mp hJ
  by_cases h : J.card = Module.finrank ℝ (relativeSpace (subsystem R L) a)
  · rw [relativeSpace, hz] at h
    rw [← h, ← mul_assoc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact congrArg (· * _) (Finset.prod_congr rfl fun β hb =>
      he β (Finset.mem_inter.mp (hs hb)).1 _)
  · rw [wall_degree hS ha' (hs.trans Finset.inter_subset_right) h, mul_zero, mul_zero, mul_zero]

theorem partialCoefficient_opposite (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hL : L ∈ leviSpaces R a) {f g : E → PartialL} (hf : ∀ β ∈ P, (f β).FiniteOrder)
    (he : ∀ β ∈ P, ∀ t, (g β).ratio t = conj ((f β).ratio t)) (x : ↥(a ⊓ Lᗮ)) :
    partialCoefficient R a P g L x = radicalSign a L * partialCoefficient R a P f L x := by
  refine polynomial_scale hR ha hL (-1) (fun β hb t => ?_) x
  change phaseSlope _ (g β).axisRatio _ = -1 * phaseSlope _ (f β).axisRatio _
  have he' : (g β).axisRatio = (f β).reflect.axisRatio := by
    funext u
    simp only [PartialL.axisRatio, he β hb, PartialL.reflect_ratio]
  rw [he', (hf β hb).phaseSlope_reflect, neg_one_mul]

variable [MeasurableSpace E] [BorelSpace E]

theorem finiteCoefficient_opposite {I : Type*} (T : Finset I) (B C : I → E → EulerBlock)
    (k : E → ℝ) (hk : ∀ β, k β ≠ 0) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hL : L ∈ leviSpaces R a)
    (hs : ∀ β ∈ P, ∀ v ∈ T, (B v β).scale = k β)
    (ho : ∀ β ∈ P, ∀ v ∈ T, (B v β).Opposite (C v β)) (x : ↥(a ⊓ Lᗮ)) :
    finiteCoefficient T C R a P L x = radicalSign a L * finiteCoefficient T B R a P L x := by
  have ht (β) (hb : β ∈ P) (v) (hv : v ∈ T) : (C v β).scale = -k β :=
    (ho β hb v hv).2.1.trans (congrArg Neg.neg (hs β hb v hv))
  rw [finiteCoefficient_eq_partial T B k hk hR ha hP hL hs,
    finiteCoefficient_eq_partial T C (fun β => -k β) (fun β => neg_ne_zero.mpr (hk β))
      hR ha hP hL ht]
  refine partialCoefficient_opposite hR ha hL (fun _ _ => PartialL.finiteEuler_order _ _ _ _)
    (fun β hb t => ?_) x
  rw [PartialL.finiteEuler_ratio _ _ _ _ (ht β hb), PartialL.finiteEuler_ratio _ _ _ _ (hs β hb),
    map_prod]
  exact Finset.prod_congr rfl fun v hv => (ho β hb v hv).ratio t

namespace Satake
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}
  {D D' : P → Weight U}

theorem r_opposite (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hL : L ∈ leviSpaces R a) (hp : FiniteOrder D p) (hp' : FiniteOrder D' p)
    (ho : ∀ β : P, ∀ v ∉ V, (block (D β) p v).Opposite (block (D' β) p v))
    (hk : ∀ β : P, (D' β).scale = -(D β).scale) (x : ↥(a ⊓ Lᗮ)) :
    r R a D' p hp' L x = radicalSign a L * r R a D p hp L x := by
  obtain ⟨f, hf, h⟩ := hp
  have hm : Products D' p (fun β => (f β).reflect) := fun β =>
    ⟨(congrArg Neg.neg (hf β).1).trans (hk β).symm,
      HasEulerProduct.reflect (F := f β.val) (hf β).2 (ho β)⟩
  rw [r_eq hR ha hP hp' hL hm, r_eq hR ha hP _ hL hf]
  exact partialCoefficient_opposite hR ha hL h (fun β _ => (f β).reflect_ratio) x

theorem r_inverse (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hL : L ∈ leviSpaces R a) (hp : FiniteOrder D p) (hs : StarCompatible D p)
    (hu : Unitary p) (x : ↥(a ⊓ Lᗮ)) :
    r R a (fun β => (D β).inverse) p (hp.inverse hs hu) L x =
      radicalSign a L * r R a D p hp L x :=
  r_opposite hR ha hP hL hp _ (hs.opposite hu) (fun _ => rfl) x

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
