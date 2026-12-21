import Langlands.TraceFormula.Ordinary.ProperTerm
import Langlands.TraceFormula.Ordinary.InducedCentre
import Langlands.TraceFormula.Ordinary.NormalizedHaar
import Langlands.TraceFormula.TwistedDiscrete.NormalizedSliceTrace

/-! # The ordinary proper term on the zero fibre of the height -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
  Langlands.Global.RestrictionSplitCentre Langlands.Analysis
  Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.Ordinary

universe u v w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  (e : RealCharacterDual F G ≃L[ℝ] A)

local notation "Ad" => AdelicGroupPoints F G
local notation "N" => normOneSubgroup F G
variable [MeasurableSpace A] [BorelSpace A] {f : AdelicGroupPoints F G → ℂ}
  (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))

omit [IsAffineHom G.X.hom] in
/-- Evaluation on the height-zero fibre by integration on the norm-one subgroup. -/
theorem ordinaryDatum.slice_operator_apply (hG : IsConnectedReductive G)
    (hr : (ordinaryDatum.normOneSlice hG e).FourierRegular f)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ρ : Representation ℂ (AdelicGroupPoints F G) E}
    (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
    (hz : ∀ x y, ρ ((ordinaryDatum hG e).lift x) y = y) (x : E) :
    (ordinaryDatum.normOneSlice hG e).operator hf hr hρ hm hz x =
      ∫ n : N, f n.val • ρ n.val x ∂(ordinaryDatum.fibreHaar hG e) := by
  have he : MeasurableEmbedding (Subtype.val : N → Ad) :=
    MeasurableEmbedding.subtype_coe (isClosed_normOneSubgroup F G).measurableSet
  unfold Slice.operator
  rw [integratedOperator_apply]
  change (∫ g : Ad, (ordinaryDatum hG e).splitTest f (g, 0) • ρ g x
    ∂(ordinaryDatum.fibreHaar hG e).map (Subtype.val : N → Ad)) = _
  rw [he.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun n =>
    congrArg (· • ρ n.val x) (ordinaryDatum.splitTest_zero hG e f n.val))

namespace AtZero

variable {D : InductionData F G} {κ : Type w}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G)
    (MulEquiv.refl (AdelicGroupPoints F G))}
  {C : StandardTermsGeometry D (MulEquiv.refl _) 1 1 levi} (R : AtZero C)
local notation "P₀" => R.full Measure.haar

omit [MeasurableSpace A] [BorelSpace A] in
theorem full_lift (l : κ) (x : A) (y : (C.P l).Space) :
    (P₀).ρP l ((ordinaryDatum D.hG e).lift x) y = y :=
  induced_lift (R.source l) e x y

variable (hr : (ordinaryDatum.normOneSlice D.hG e).FourierRegular f)
  (i : Σ l, RegularClass (levi l))

local notation "S₀" => ordinaryDatum.normOneSlice D.hG e
local notation "dn" => ordinaryDatum.fibreHaar D.hG e

/-- The zero-fibre operator before compression to the selected spectral summands. -/
def sliceProper : (C.P i.1).Space →L[ℂ] (C.P i.1).Space :=
  (S₀).operator hf hr ((P₀).norm_ρP i.1) ((P₀).aestronglyMeasurable i.1)
    (R.full_lift e i.1) ∘L ((P₀).twistOp i).toContinuousLinearEquiv.toContinuousLinearMap

theorem sliceProper_apply (x : (C.P i.1).Space) :
    R.sliceProper e hf hr i x = ∫ n : N,
      f n.val • (R.source i.1).ρ n.val (R.standard i (R.transfer i x)) ∂dn := by
  refine (ordinaryDatum.slice_operator_apply e hf D.hG hr ((P₀).norm_ρP i.1)
    ((P₀).aestronglyMeasurable i.1) (R.full_lift e i.1) ((P₀).twistOp i x)).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  exact congrArg (f n.val • ·) (R.action i n (R.standard i (R.transfer i x)))

/-- For a compactly supported continuous restriction, the zero fibre is precisely
the ordinary operator with the Haar measure obtained by disintegration. -/
theorem sliceProper_eq (k : C_c(N, ℂ)) (hk : ∀ᵐ n ∂dn, f n.val = k n) :
    R.sliceProper e hf hr i = (R.properTerm i).operator dn k := by
  exact ContinuousLinearMap.ext fun x => (R.sliceProper_apply e hf hr i x).trans
    ((integral_congr_ae (hk.mono fun n hn =>
      congrArg (· • (R.source i.1).ρ n.val (R.standard i (R.transfer i x))) hn)).trans
      (R.operator_apply i dn k x).symm)

end AtZero

end Langlands.TraceFormula.Ordinary
