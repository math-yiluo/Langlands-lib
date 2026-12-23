import Langlands.TraceFormula.Ordinary.HeightCoefficient
import Langlands.TraceFormula.Ordinary.LabelExpansion
import Langlands.TraceFormula.Ordinary.TraceHaar
import Langlands.TraceFormula.Ordinary.SliceAverage

/-! # The normalized sum at a fixed radius and its central projection -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Stabilization.Spectral
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.DiscreteComponent

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete CentralFibre

universe u w

attribute [local instance] haar measurable borel prob quotientMeasurable CentralDatum.invariant

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (D : DiscreteComponent.{w} F G) (L : AdelicLevels F G)
    (V : Finset (Langlands.Global.FinitePlace F)) {A : Type u} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] (e : RealCharacterDual F G ≃L[ℝ] A)
    [MeasurableSpace A] [BorelSpace A] (b : HeightProfile A) (t : ℝ)

local notation "H" => normOneSubgroup F G
local notation "J" => D.data.family
local notation "S" => D.data.slices L V t
local notation "c" => ((D.fibreFactor e : ℝ) : ℂ)

/-- The untwisted normalized distribution at zero height for a height extension,
with labels and radius taken from the component. -/
def normalizedRadius (k : C_c(H, ℂ)) : ℂ :=
  NormalizedDiscrete.atRadius L.L V (untwistedDatum D.data.induction.hG e)
    (D.data.terms.full Measure.haar) (b.integrable_extend D.data.induction.hG e k)
    (D.data.labels L V) D.data.radius t

theorem normalizedLabel_eq (k : C_c(H, ℂ)) (he : (J).Estimated (D.data.atRadius t) D.dg k)
    (s : D.data.LabelFibre L V t) :
    D.data.terms.heightCoefficient L.L V s.val e b k =
      c * (J).trace ((S).classes s) D.dg k := by
  have hs := (J).estimated_mono D.dg k he ((S).subset s)
  exact (D.data.terms.heightCoefficient_eq_trace L.L V s.val e b k
    (D.estimated_fibre e _ k hs)).trans (D.trace_fibre e _ k hs)

theorem normalizedRadius_eq (k : C_c(H, ℂ)) (he : (J).Estimated (D.data.atRadius t) D.dg k) :
    D.normalizedRadius L V e b t k = c * ∑' s, (J).trace ((S).classes s) D.dg k := by
  change (∑' s : D.data.LabelFibre L V t, D.data.terms.heightCoefficient L.L V s.val e b k) = _
  rw [← tsum_mul_left]
  exact tsum_congr (D.normalizedLabel_eq L V e b t k he)

variable (g : D.A.D.normOne)

theorem normalizedRadius_hasSum (he : D.Estimated t g) (z : kernel D.A.Z) :
    HasSum (fun s : D.data.LabelFibre L V t => D.data.terms.heightCoefficient L.L V s.val e b
      (CentralLift.translate z g.val)) (D.normalizedRadius L V e b t (CentralLift.translate z g.val)) := by
  have ht := (J).estimated_translate _ D.dg g.val he D.A.central_kernel z
  rw [D.normalizedRadius_eq L V e b t _ ht]
  exact (((J).translated_slices D.dg g.val S he D.A.central_kernel z).summable.hasSum.mul_left c).congr_fun
    fun s => D.normalizedLabel_eq L V e b t _ ht s

theorem normalizedRadius_summable_norm (he : D.Estimated t g) (z : kernel D.A.Z) :
    Summable (fun s : D.data.LabelFibre L V t => ‖D.data.terms.heightCoefficient L.L V s.val e b
      (CentralLift.translate z g.val)‖) :=
  (D.normalizedRadius_hasSum L V e b t g he z).summable.norm

/-- Apply the central character to the translated normalized radius sums. -/
def normalizedAverage : ℂ :=
  CentralProjection.average D.A.principal D.dq D.A.onKernel
    (fun z => D.normalizedRadius L V e b t (CentralLift.translate z g.val))

variable (T : D.A.Level)

theorem normalizedAverage_spec (he : D.Estimated t g) (h : T.MatchesOutside L V)
    (hc : OutsideAlgebra.SphericalOff L V) (hg : T.LeftInvariantProjection g.val) :
    Integrable (fun q : LeftQuotient D.A.principal =>
      D.normalizedRadius L V e b t (CentralLift.translate q.out g.val) * (D.A.onKernel q.out : ℂ)) D.dq ∧
    D.normalizedAverage L V e b t g = c * D.projected t g := by
  have hav := (J).average_slices D.dg g.val S D.A.principal D.A.onKernel D.dq D.A.central_kernel
    D.trivialOn D.right D.A.continuous_onKernel D.automorphic he
    (fun π hπ hn => (D.label_of_invariant L V t T h hc g hg π hπ hn).exists)
  have eq (z : kernel D.A.Z) := D.normalizedRadius_eq L V e b t (CentralLift.translate z g.val)
    ((J).estimated_translate _ D.dg g.val he D.A.central_kernel z)
  unfold normalizedAverage CentralProjection.average
  simp only [eq, mul_assoc]
  refine ⟨hav.1.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact congrArg (c * ·) hav.2

theorem normalizedAverage_lift (h : T.MatchesOutside L V) (hc : OutsideAlgebra.SphericalOff L V)
    (f : T.space) (he : D.Estimated t (T.lift f)) (hg : D.Estimated t g)
    (hl : D.A.project g = extend T.V D.A.Z T.K D.A.ζ f.val) :
    D.normalizedAverage L V e b t g = c * D.discreteAt t T f := by
  rw [D.discreteAt_eq t T f he g hg hl]
  exact (D.normalizedAverage_spec L V e b t g T hg h hc
    (T.leftInvariantProjection_of_project_eq g.val f (hl.trans (T.adelic_apply f).symm))).2

theorem normalizedAverage_eq (h : T.MatchesOutside L V) (hc : OutsideAlgebra.SphericalOff L V)
    (f : T.space) (he : D.Estimated t (T.lift f)) :
    D.normalizedAverage L V e b t (T.lift f) = c * D.discreteAt t T f :=
  (D.normalizedAverage_spec L V e b t _ T he h hc (T.project_lift_left f)).2

end Langlands.TraceFormula.Ordinary.DiscreteComponent
