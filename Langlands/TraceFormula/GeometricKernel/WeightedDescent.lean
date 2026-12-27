import Langlands.TraceFormula.GeometricKernel.CharacterDescent

/-! # Weighted descent along a nested quotient -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

namespace Langlands.TraceFormula.GeometricKernel

open Global QuotientIntegration

variable {G : Type*} [Group G] {L C : Subgroup G} {D : Subgroup C}
  [MeasurableSpace (LeftQuotient D)]

/-- The character integral of a varying weight on a centralizer fiber. -/
def fiberWeight (νD : Measure (LeftQuotient D)) (χ : C → ℂ) (w : G → ℂ) (x : G) : ℂ :=
  ∫ p, χ p.out * w (p.out.val * x) ∂νD

/-- Multiply a relatively invariant function by the character integral
of the weight along the fiber. -/
def weightedDescent (νD : Measure (LeftQuotient D)) (χ : C → ℂ) (w u : G → ℂ)
    (p : LeftQuotient C) : ℂ := fiberWeight νD χ w p.out * u p.out

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [BorelSpace (LeftQuotient D)] {mC : Measure C} {νD : Measure (LeftQuotient D)}

/-- The fiber factor compensates the character of the orbital summand. -/
theorem weightedDescent_mk (hνD : IsCompatible D mC Measure.count νD)
    {χ : C → ℂ} {w u : G → ℂ} (hu : ∀ c : C, ∀ x, u (c.val * x) = χ c * u x)
    (hinv : ∀ a : D, ∀ x, w (a.val.val * x) * u (a.val.val * x) = w x * u x) (x : G) :
    weightedDescent νD χ w u (leftQuotientMap C x) = fiberWeight νD χ w x * u x := by
  let W (x : G) := fiberWeight νD χ w x * u x
  have hw (x : G) : W x = ∫ p : LeftQuotient D, w (p.out.val * x) * u (p.out.val * x) ∂νD := by
    unfold W fiberWeight
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [hu p.out x]; ring
  have h (a : C) (g : G) : W (a.val * g) = W g := by
    let F := fun c : C => w (c.val * g) * u (c.val * g)
    have hF : ∀ b : D, ∀ c : C, F (b.val * c) = F c := by
      intro b c
      simp only [F,Subgroup.coe_mul,mul_assoc,hinv b]
    have he (p : LeftQuotient D) : F p.out = descend D F hF p :=
      congrArg (descend D F hF) (Quotient.out_eq p)
    rw [hw,hw]
    refine Eq.trans ?_ ((hνD.right_invariant a).integral_comp
      (rightTranslate D a).toMeasurableEquiv.measurableEmbedding (fun p => F p.out))
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [he (rightTranslate D a p), ← mul_assoc]
    exact congrArg (fun q => descend D F hF (rightTranslate D a q)) (Quotient.out_eq p)
  exact congrArg (descend C W h) (Quotient.out_eq (leftQuotientMap C x))

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

set_option maxHeartbeats 1200000 in
/-- Disintegrate a measurable weighted summand integrable on the discrete
quotient. No finite volume assumption on the centralizer fiber is needed. -/
theorem integral_weightedDescent (hL : IsDiscrete (L : Set G)) (hC : IsClosed (C : Set G))
    (hle : L ≤ C) (hD : ∀ c : C, c ∈ D ↔ c.val ∈ L)
    [MeasurableSpace (LeftQuotient L)] [BorelSpace (LeftQuotient L)]
    [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
    {mG : Measure G} [IsFiniteMeasureOnCompacts mG]
    [mC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts mC]
    {νL : Measure (LeftQuotient L)} {νC : Measure (LeftQuotient C)}
    (hνL : IsCompatible L mG Measure.count νL) (hνC : IsCompatible C mG mC νC)
    (hνD : IsCompatible D mC Measure.count νD)
    (χ : C → ℂ) (w u : G → ℂ) (hm : Measurable (fun x => w x * u x))
    (hu : ∀ c : C, ∀ x, u (c.val * x) = χ c * u x)
    (hinv : ∀ a : L, ∀ x, w (a.val * x) * u (a.val * x) = w x * u x)
    (hi : Integrable (fun p : LeftQuotient L => w p.out * u p.out) νL) :
    Integrable (weightedDescent νD χ w u) νC ∧
    (∫ p : LeftQuotient L, w p.out * u p.out ∂νL) = ∫ q, weightedDescent νD χ w u q ∂νC := by
  have hd : D = L.subgroupOf C := Subgroup.ext hD
  subst D
  have : DiscreteTopology L := SetLike.isDiscrete_iff_discreteTopology.mp hL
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
  let F := descend L (fun x => w x * u x) hinv
  have he : (fun p : LeftQuotient L => w p.out * u p.out) = F :=
    funext fun p => congrArg F (Quotient.out_eq p)
  rw [he] at hi ⊢
  have hclosed := L.isClosed_of_isDiscrete hL
  have hF : StronglyMeasurable F := (measurable_descend (H := L) hclosed _ hm hinv).stronglyMeasurable
  obtain ⟨ρ, -, hρ, -⟩ := exists_continuous_isNormalizingFunction L hclosed Measure.count
  let κ := quotientInStagesKernel (Z := L) (μH := mC) hC ρ
  have hcomp : κ ∘ₘ νC = νL := hνL.quotientInStagesKernel_comp hclosed hC hνC hρ
  have hi' : Integrable F ((κ ∘ₖ Kernel.const Unit νC) ()) := by
    rwa [Kernel.comp_const, Kernel.const_apply,hcomp]
  have heq : weightedDescent νD χ w u = fun p => ∫ q, F q ∂κ p := by
    funext p
    have hk : κ p = νD.map (relativeLeftQuotientMap L C p.out) :=
      (congrArg κ (Quotient.out_eq p)).symm.trans
        (hνD.quotientInStagesKernel_mk hclosed hC hle hcount hρ p.out)
    rw [hk,integral_map_of_stronglyMeasurable
      (continuous_relativeLeftQuotientMap L C p.out).measurable hF,weightedDescent,fiberWeight,
      ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have ht : relativeLeftQuotientMap L C p.out q = leftQuotientMap L (q.out.val * p.out) :=
      (congrArg (relativeLeftQuotientMap L C p.out) (Quotient.out_eq q)).symm
    dsimp only
    rw [ht]
    change _ = w (q.out.val * p.out) * u (q.out.val * p.out)
    rw [hu q.out p.out]; ring
  rw [heq]
  refine ⟨?_,?_⟩
  · simpa only [Kernel.const_apply] using hi'.integral_comp
  · simpa only [Kernel.comp_const,Kernel.const_apply,hcomp] using Kernel.integral_comp hi'

end Langlands.TraceFormula.GeometricKernel
