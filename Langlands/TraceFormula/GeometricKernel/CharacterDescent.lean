import Langlands.Analysis.Local.QuotientOrbitalInStages
import Langlands.Global.LeftCosetWeilMeasure

/-! # Integrating a character-equivariant function through a discrete quotient -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal

namespace Langlands.TraceFormula.GeometricKernel

open Global QuotientIntegration

variable {G : Type*} [Group G] {L C : Subgroup G}

/-- Descend the summand to the centralizer quotient when the multiplier is
trivial. The other summands are set to zero. -/
def characterDescent (C : Subgroup G) (χ : C → ℂ) (u : G → ℂ) (p : LeftQuotient C) : ℂ :=
  if ∀ c, χ c = 1 then u p.out else 0

theorem characterDescent_mk {χ : C → ℂ} {u : G → ℂ}
    (hu : ∀ c : C, ∀ x, u (c.val * x) = χ c * u x) (g : G) :
    characterDescent C χ u (leftQuotientMap C g) = if ∀ c, χ c = 1 then u g else 0 := by
  unfold characterDescent
  split
  · rename_i hχ
    have hi (c : C) (x : G) : u (c.val * x) = u x := by rw [hu,hχ,one_mul]
    exact congrArg (descend C u hi) (Quotient.out_eq (leftQuotientMap C g))
  · rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private theorem integral_zero_of_multiplier {D : Subgroup C}
    [MeasurableSpace (LeftQuotient D)] [BorelSpace (LeftQuotient D)]
    {mC : Measure C} {νD : Measure (LeftQuotient D)} (hνD : IsCompatible D mC Measure.count νD)
    (w : LeftQuotient D → ℂ) (a : C) (z : ℂ) (hz : z ≠ 1)
    (hw : ∀ c : C, w (leftQuotientMap D (c * a)) = w (leftQuotientMap D c) * z) :
    ∫ p, w p ∂νD = 0 := by
  have h : (∫ p, w p ∂νD) * z = ∫ p, w p ∂νD := by
    rw [← integral_mul_const]
    refine Eq.trans ?_ ((hνD.right_invariant a).integral_comp
      (rightTranslate D a).toMeasurableEquiv.measurableEmbedding w)
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    obtain ⟨c,rfl⟩ := Quotient.exists_rep p
    exact (hw c).symm
  exact (mul_eq_zero.mp (show (∫ p, w p ∂νD) * (z - 1) = 0 by
    rw [mul_sub,h,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hz)

set_option maxHeartbeats 800000 in
/-- With compatible counting and Haar normalizations, integration of an
equivariant function over the discrete quotient gives the intermediate
covolume times its character descent. In particular this integral vanishes
for a nontrivial multiplier. -/
theorem integral_characterDescent {D : Subgroup C}
    (hL : IsDiscrete (L : Set G)) (hC : IsClosed (C : Set G)) (hle : L ≤ C)
    (hD : ∀ c : C, c ∈ D ↔ c.val ∈ L)
    [MeasurableSpace (LeftQuotient L)] [BorelSpace (LeftQuotient L)]
    [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
    [MeasurableSpace (LeftQuotient D)] [BorelSpace (LeftQuotient D)]
    {mG : Measure G} [IsFiniteMeasureOnCompacts mG]
    {mC : Measure C} [mC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts mC]
    {νL : Measure (LeftQuotient L)} {νC : Measure (LeftQuotient C)} {νD : Measure (LeftQuotient D)}
    (hνL : IsCompatible L mG Measure.count νL) (hνC : IsCompatible C mG mC νC)
    (hνD : IsCompatible D mC Measure.count νD) (hfin : νD Set.univ ≠ ⊤)
    (χ : C → ℂ) (u : G → ℂ) (hcont : Continuous u)
    (hu : ∀ c : C, ∀ x, u (c.val * x) = χ c * u x)
    (hinv : ∀ a : L, ∀ x, u (a.val * x) = u x)
    (hi : Integrable (fun p : LeftQuotient L => u p.out) νL) :
    Integrable (characterDescent C χ u) νC ∧
    (∫ p : LeftQuotient L, u p.out ∂νL) =
      ((νD Set.univ).toReal : ℂ) * ∫ q, characterDescent C χ u q ∂νC := by
  have : DiscreteTopology L := SetLike.isDiscrete_iff_discreteTopology.mp hL
  have hlift (J : Subgroup G) (h : ∀ a : J, ∀ x, u (a.val * x) = u x) :
      (fun p : LeftQuotient J => u p.out) = descend J u h := by
    funext p
    exact congrArg (descend J u h) (Quotient.out_eq p)
  rw [hlift L hinv] at hi ⊢
  by_cases hχ : ∀ c, χ c = 1
  · have h (c : C) (x : G) : u (c.val * x) = u x := by rw [hu,hχ,one_mul]
    have he : characterDescent C χ u = descend C u h := by
      rw [← hlift C h]
      funext p
      exact ite_eq_left hχ
    rw [he]
    refine ⟨(hνL.integrable_descend_iff_of_le hC hle hD hνC hνD hfin u hcont.measurable h).mp hi,?_⟩
    exact (hνL.integral_descend_eq_smul_of_le hC hle hD hνC hνD hfin u hcont.measurable h).trans
      Complex.real_smul
  have he : characterDescent C χ u = fun _ => 0 := by funext p; exact ite_eq_right hχ
  rw [he, integral_zero,mul_zero]
  refine ⟨integrable_zero _ _ _,?_⟩
  obtain ⟨a,ha⟩ := not_forall.mp hχ
  have hd : D = L.subgroupOf C := Subgroup.ext hD
  subst D
  have : LocallyCompactSpace C := hC.locallyCompactSpace
  have : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set G)
  have := hνC.regular
  have := LeftCosetSpace.isFiniteMeasureOnCompacts_count L hL
  have : (Measure.count : Measure L).IsOpenPosMeasure := ⟨fun _ _ h => Measure.count_ne_zero h⟩
  have hLC : IsDiscrete (L.subgroupOf C : Set C) :=
    hL.preimage continuous_subtype_val.continuousOn Subtype.val_injective
  have := LeftCosetSpace.isFiniteMeasureOnCompacts_count _ hLC
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hle
  have hcount : Measure.map e Measure.count = Measure.count := by
    ext S hS
    rw [Measure.map_apply (show Measurable e from e.continuous.measurable) hS,
      Measure.count_apply (hS.preimage (show Measurable e from e.continuous.measurable)),
      Measure.count_apply hS,← e.injective.encard_image,Set.image_preimage_eq _ e.surjective]
  have hc : Continuous (descend L u hinv) := (LeftCosetSpace.isQuotientMap_mk L).continuous_iff.mpr hcont
  refine Eq.trans (hνL.integral_in_stages (L.isClosed_of_isDiscrete hL) hC hle hcount hνC hνD
    _ hc.stronglyMeasurable hi (fun _ => 0) ?_) (integral_zero _ _)
  intro g
  symm
  refine integral_zero_of_multiplier hνD _ a (χ a) ha fun c => ?_
  change u ((c.val * a.val) * g) = u (c.val * g) * χ a
  rw [mul_assoc,hu,hu,hu]
  ring

end Langlands.TraceFormula.GeometricKernel
