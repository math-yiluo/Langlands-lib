import Langlands.TraceFormula.Ordinary.TestSections

/-! # The fixed-radius invariant expansion with test-dependent sections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

open MeasureTheory Langlands.GMFamily
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

open SectionFamily CentralFibre OutsideSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar normed inner finite measurable borel

universe v w u

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} (H : D.HeightPairing)
  (W : L.CharacterData.{0,v}) (Q : B.Spectra.{u})

/-- Choose the section realizations separately on each Levi and at each test,
with a common discrete spectrum, height pairing and local character system. -/
structure SectionExpansion where
  profiles : ∀ M, (C.component M).FiniteProfiles t
  test : ∀ N (f : L.Tests N), TestSections H W Q f

namespace SectionExpansion

variable {H W Q} (X : SectionExpansion H W Q)
variable {V : S.Levi → Type} [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
  [∀ N, MeasurableSpace (V N)] [∀ N, FiniteDimensional ℝ (V N)] [∀ N, BorelSpace (V N)]
  [∀ N, MeasurableEq (L.Rep N)] {Y : D.InductionParameters V} (hy : Y.Separated)

include X hy in
/-- The invariant character expansion and absolute convergence at fixed radius. -/
theorem expansion (g : L.Tests S.ambient) :
    (invariantAt W.transforms Q t g = ∑ M, S.weight S.ambient M *
      ∫ π, Y.coefficient M π * invariantCharacter W M π g ∂P.spectralMeasure M) ∧
    ∀ M, Integrable (fun π => ‖Y.coefficient M π‖ * ‖invariantCharacter W M π g‖)
      (P.spectralMeasure M) :=
  RadiusComparison.expansion (fun N f => (X.test N f).radius X.profiles hy) g

include hy in
/-- Under diagonal normalization the ambient point mass is the discrete
contribution, leaving the induction from proper Levi subgroups. -/
theorem split (g : L.Tests S.ambient) (hn : (X.test S.ambient g).A.NormalizedDiagonal) :
    invariantAt W.transforms Q t g =
      (C.component S.ambient).discreteAt t (C.level S.ambient) (componentTest C S.ambient g) +
      (∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        IntertwiningComparison.pairIntegral (Y.domain.outside D) W g M S.ambient) +
      ∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        ∫ π, Y.coefficient M π * invariantCharacter W M π g ∂P.spectralMeasure M :=
  IntertwiningComparison.invariant_split
    (fun N f => ((X.test N f).radius X.profiles hy).comparison) Q
    (fun N f => ((X.test N f).radius X.profiles hy).project) g
    ((C.component S.ambient).estimated_of_finiteProfiles t (X.profiles _) _)
    ((X.test S.ambient g).character hn)

end SectionExpansion
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData
