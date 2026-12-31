import Langlands.TraceFormula.TwistedDiscrete.NormalizedFibreInversion
import Langlands.TraceFormula.TwistedDiscrete.ProperLeviTraceInduction
import Langlands.Stabilization.Spectral.CharacterSpectrumProof

/-! # All-height inversion for the main and proper selected spaces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Stabilization.Spectral
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre hiding rationalSubgroup
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

universe u v

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom}
  {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E}
  (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (V : Finset (Langlands.Global.FinitePlace F))
  {labels : Set (Label F G hs)} (hd : DistinctLabels labels V)
  (hK : IsCompact (CanonicalSelectedTrace.outside (G := G) L V : Set (AdelicGroupPoints F G)))
  (hL : ∀ x : AdelicGroupPoints F G, ∀ᶠ p in cofinite, atPlace F G (.inr p) x ∈ L p)
  (B : Datum hG A)
  (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)

/-- Joint estimates and inversion for the selected spans of a representation,
for every compact test and every matching fixed-height disintegration. -/
def SelectedFibreEstimate (labels : Set (Label F G hs))
    (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
    (hz : ∀ x y, ρ (B.lift x) y = y) : Prop :=
  ∀ (f : CompactTest F G) (S : Slice B), UniformFibreEstimate hρ hm f S hz hs
    (fun j : labels => selectedSpan (j.val.parts L V ρ hρ))

include hd hK hL in
/-- The left level fixing the test can be chosen independently of the outside
level in the labels. -/
theorem CountedDiscreteSpectrum.selectedFibreEstimate (R : CountedDiscreteSpectrum hs ρ)
    (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
    (hz : ∀ x y, ρ (B.lift x) y = y) : SelectedFibreEstimate L V B labels hρ hm hz := by
  intro f S
  obtain ⟨U, hU, hf⟩ := f.exists_level
  obtain ⟨Q⟩ := R.rows hρ B L V hd hK hL hU
  exact Q.uniformFibreEstimate hρ hm f S hz (finiteLevel_compact hU) hf

include hd hK hL in
/-- For the main term, only the ordinary discrete trace estimate on the
canonical quotient is needed in addition to the level and centre conditions. -/
theorem CanonicalDiscreteTraceClass.selectedFibreEstimate (ht : CanonicalDiscreteTraceClass hG) :
    SelectedFibreEstimate L V B labels B.norm_action B.orbit (B.action_lift hθ) := by
  obtain ⟨R⟩ := (nonempty_countedSpectrum_iff_canonicalTraceClass hs).mpr ht
  obtain ⟨Q, -⟩ := (characterSpectrum hs _ B.ξ B.continuous_ξ B.normOne).2.2 R
  exact Q.selectedFibreEstimate L V hd hK hL B B.norm_action B.orbit (B.action_lift hθ)

section Proper

variable [IsAffineHom G.X.hom] {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (P : InducingParabolic D M)
  {π : Representation ℂ (AdelicGroupPoints F G) P.Space} (hπ : P.IsRightAction π)

omit [MeasurableSpace A] [BorelSpace A] in
include hπ in
theorem inducedTwist_orbit (y : P.Space) :
    AEStronglyMeasurable (fun g => characterTwist π B.ξ g y) Measure.haar := by
  let : SecondCountableTopologyEither (AdelicGroupPoints F G) P.Space := ⟨.inl inferInstance⟩
  exact ((continuous_subtype_val.comp B.continuous_ξ).smul
    (hπ.continuous y)).aestronglyMeasurable

omit [MeasurableSpace A] [BorelSpace A] in
include hπ hθ in
theorem inducedTwist_lift (x : A) (y : P.Space) :
    characterTwist π B.ξ (B.lift x) y = y := by
  rw [characterTwist_apply, B.fixed _ (B.lift_mem x) (B.theta_lift hθ x), Circle.coe_one, one_smul]
  exact inducedCentre P hπ _ (B.lift_mem x) y

variable {sel : Set (Label F G D.hsmooth)} (hsel : DistinctLabels sel V)
  (hproper : parabolicLeviRationalImage F P.p P.l ≠ rationalSubgroup F G)

include hsel hK hL hproper in
/-- Apply the ordinary estimates on proper Levis to an individual inducing
space with the normalized character twist, before choosing any intertwiners. -/
theorem ProperLeviTraceClass.selectedFibreEstimate (ht : ProperLeviTraceClass F G) :
    SelectedFibreEstimate L V B sel (norm_characterTwist hπ.norm B.ξ)
      (inducedTwist_orbit B P hπ) (inducedTwist_lift B hθ P hπ) := by
  obtain ⟨R⟩ := (ht.induced P hproper hπ).2.1
  obtain ⟨Q, -⟩ := (characterSpectrum D.hsmooth _ B.ξ B.continuous_ξ B.normOne).2.2 R
  exact Q.selectedFibreEstimate L V hsel hK hL B _ _ _

include hsel hK hL hproper in
/-- In ambient relative semisimple rank at most one the proper-space estimate
requires no analytic input on the ambient discrete spectrum. -/
theorem selectedFibreEstimate_of_lowRank (fam : StandardParabolicFamily F G)
    (hr : (simpleRelativeRoots fam.i fam.ν).Subsingleton) :
    SelectedFibreEstimate L V B sel (norm_characterTwist hπ.norm B.ξ)
      (inducedTwist_orbit B P hπ) (inducedTwist_lift B hθ P hπ) :=
  ProperLeviTraceClass.selectedFibreEstimate L V hK hL B hθ P hπ hsel hproper
    (properLeviTraceClass_of_subsingleton fam hr)

end Proper
end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
