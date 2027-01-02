import Langlands.TraceFormula.TwistedDiscrete.LevelTest
import Langlands.TraceFormula.TwistedDiscrete.NormOneFrame
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Operator

/-! # Elliptic powers in the topology of norm-one tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  (hs : SmoothOfRelativeDimension d G.X.hom) (hG : IsConnectedReductive G)
  (Y : Fin n → smoothModel F d)

local notation "H" => normOneSubgroup F G

/-- One application of the elliptic operator using right-invariant derivatives of the test. -/
def levelDelta (f : H → ℂ) (x : H) : ℂ :=
  f x - ∑ i, levelDerivative hs hG [Y i, Y i] f x

/-- The order `r` power of the elliptic operator followed by the `L¹` norm. -/
def levelDeltaNorm (r : ℕ) (f : H → ℂ) : ℝ :=
  ∫ x, ‖(levelDelta hs hG Y)^[r] f x‖ ∂Measure.haar

/-- Integrate a representation restricted to the norm-one group. The default
value is immaterial when the action is isometric and continuous and the test integrable. -/
def levelOperator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : Representation ℂ (AdelicGroupPoints F G) E) (f : H → ℂ) : E →L[ℂ] E := by
  classical
  let R := ρ.comp (normOneSubgroup F G).subtype
  exact if h : (∃ hR : ∀ g v, ‖R g v‖ = ‖v‖, ∀ v,
      AEStronglyMeasurable (fun g => boundedAction R hR g v) Measure.haar) ∧
      Integrable f Measure.haar then
    ProperLevi.testOperator Measure.haar R h.1.choose h.1.choose_spec f h.2
  else 0

/-- The continuous seminorm on the left level and the integration-by-parts identity
on smooth rows, including order zero. -/
def EllipticLevelTestStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {d n : ℕ}
    (hs : SmoothOfRelativeDimension d G.X.hom) (hG : IsConnectedReductive G)
    (Y : Fin n → smoothModel F d) (K : Subgroup (FiniteAdelicGroupPoints F G)) (r : ℕ),
    IsOpen (K : Set (FiniteAdelicGroupPoints F G)) → IsCompact (K : Set (FiniteAdelicGroupPoints F G)) →
    let L := LevelTest hs hG K
    let P := levelDeltaNorm hs hG Y r
    letI := levelTopology hs hG K
    Continuous (fun f : {f // L f} => P f.val) ∧
    (∀ f, L f → L ((levelDelta hs hG Y)^[r] f) ∧ 0 ≤ P f) ∧
    (∀ f g, L f → L g → L (f + g) ∧ P (f + g) ≤ P f + P g) ∧
    (∀ (a : ℂ) f, L f → L (a • f) ∧ P (a • f) = ‖a‖ * P f) ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (ρ : Representation ℂ (AdelicGroupPoints F G) E),
      (∀ g v, ‖ρ g v‖ = ‖v‖) → (∀ v, Continuous fun g => ρ g v) →
      ∀ f, L f → let h := (levelDelta hs hG Y)^[r] f
        (∀ v, levelOperator ρ h v = ∫ x : normOneSubgroup F G, h x • ρ x.val v ∂Measure.haar) ∧
        ‖levelOperator ρ h‖ ≤ P f ∧
        ∀ y s, SmoothEigenrow hs (normOneTangent hs hG ∘ Y) ρ y s → ∀ v,
          inner ℂ y (levelOperator ρ h v) = s ^ r * inner ℂ y (levelOperator ρ f v)


end Langlands.TraceFormula.TwistedDiscrete
