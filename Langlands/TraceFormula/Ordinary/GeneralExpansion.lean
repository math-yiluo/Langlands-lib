import Langlands.TraceFormula.Ordinary.ConullExpansion
import Langlands.TraceFormula.Ordinary.InducedFourier
import Langlands.TraceFormula.Ordinary.MeasurableInduction

/-! # The fixed-radius expansion with the general-position coefficient -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

open MeasureTheory
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

open SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar normed inner finite measurable borel

universe v w u

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) (V : S.Levi → Type)
  [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)] [∀ N, MeasurableSpace (V N)]

/-- Radial affine charts for all target Levis at the given radius. -/
structure InductionParameters where
  charts : ∀ N, D.AffineParameters N (V N)
  radial : ∀ N, (charts N).Radial

namespace InductionParameters

variable {D V} (A : D.InductionParameters V)

/-- One choice of general-position domains, independent of the test. -/
def domain : P.Conull := (AffineParameters.exists_regularDomain A.charts).choose

theorem regularDomain (N : S.Levi) : (A.charts N).RegularDomain A.domain :=
  (AffineParameters.exists_regularDomain A.charts).choose_spec N

/-- Use the transpose with only the retained occurrences in (3.12). -/
def coefficient (N : S.Levi) : L.Rep N → ℂ := spectralCoefficient (A.domain.outside D) N

theorem support (N : S.Levi) : Function.support (A.coefficient N) ⊆ P.spectrum N :=
  (support_spectralCoefficient (A.domain.outside D) N).trans (A.domain.spectrum_subset N)

/-- Every inducing datum has the Weyl conjugations and separation of
aligned families required for counting its orbit. -/
def Separated : Prop := ∀ M N (h : M ≤ N) (ρ : P.disc M),
  ∃ W : D.WeylInduction h ρ, W.Separation (A.charts N)

theorem separated_of_fourier (Θ : ∀ N, L.Rep N → L.Tests N → ℂ)
    (hf : ∀ N, D.FourierCharacters (Θ N))
    (hi : ∀ M N (h : M ≤ N) (ρ : P.disc M),
      ∃ W : D.WeylInduction h ρ, W.Identifies (A.charts N) (Θ N)) : A.Separated := by
  intro M N h ρ
  obtain ⟨W,hw⟩ := hi M N h ρ
  exact ⟨W, WeylInduction.separation_of_fourier (hf N) hw⟩

variable {A}

theorem Separated.regular (ha : A.Separated) (hn : D.NormalizedAxes)
    (M N : S.Levi) (h : M ≤ N) (ρ : P.disc M) : ∀ᵐ ξ ∂P.axis h,
    (A.domain.outside D).Regular h ρ ξ (P.branch h ρ ξ) := by
  obtain ⟨W,hw⟩ := ha M N h ρ
  exact WeylInduction.ae_regular hn (A.regularDomain N).1 (A.radial N) hw

theorem Separated.ae_weight (ha : A.Separated) (hn : D.NormalizedAxes)
    {M N : S.Levi} (h : M ≤ N) (ρ : P.disc M) : ∀ᵐ ξ ∂P.axis h,
    A.coefficient N (P.branch h ρ ξ) = D.weight h ρ ξ :=
  (ha.regular hn M N h ρ).mono fun _ hξ => (A.domain.outside D).coefficient_regular hξ

/-- On a discrete class this equality holds pointwise by the diagonal
measure normalization and the diagonal constituent law. -/
theorem Separated.discrete (ha : A.Separated) (hn : D.NormalizedAxes)
    {M : S.Levi} (ρ : P.disc M) : A.coefficient M ρ.val = C.discrete M ρ := by
  have h := (ha.ae_weight hn (le_refl M) ρ).and (P.regular (le_refl M) ρ)
  have : NeZero (P.axis (le_refl M)) := by
    refine ⟨fun he => ?_⟩
    have hnz := P.normalized M
    rw [he] at hnz
    exact zero_ne_one hnz
  obtain ⟨ξ,hξ,he⟩ := h.exists
  rw [P.diagonal, Multiset.singleton_inj] at he
  exact (congrArg (A.coefficient M) he).trans (hξ.trans (D.weight_self ρ ξ))

variable [∀ N, FiniteDimensional ℝ (V N)] [∀ N, BorelSpace (V N)]
  [∀ N, MeasurableEq (L.Rep N)] (A)

theorem measurable_coefficient (N : S.Levi) : Measurable (A.coefficient N) :=
  (A.regularDomain N).lists.measurable_coefficient (A.domain.outside D)

theorem ae_coefficient {V' : S.Levi → Type} [∀ N, NormedAddCommGroup (V' N)]
    [∀ N, NormedSpace ℝ (V' N)] [∀ N, MeasurableSpace (V' N)]
    [∀ N, FiniteDimensional ℝ (V' N)] [∀ N, BorelSpace (V' N)]
    (A' : D.InductionParameters V') (hn : D.NormalizedAxes) (N : S.Levi) :
    A.coefficient N =ᵐ[P.spectralMeasure N] A'.coefficient N :=
  (A.regularDomain N).ae_coefficient (A.radial N) (A'.regularDomain N) (A'.radial N) hn

variable {A} {H : D.HeightPairing} {J : D.LocalSpectrum.{w,v} H} {Q : B.Spectra.{u}}
  (ha : A.Separated) (T : J.SectionFormula Q) (R : J.RelativeTraces)
  (b : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ))) (hm : ∀ N, LevelMeasures (J.operators b) C N)

/-- The comparison on each Levi with the same coefficient for every test. -/
def Separated.radius (N : S.Levi) (f : L.Tests N) :
    RadiusComparison (A.domain.outside D) (R.characters b) Q f :=
  T.restrictedRadius A.domain R b (fun K => (A.regularDomain K).lists) (ha.regular J.axes) hm N f

include ha T hm in
theorem Separated.expansion (g : L.Tests S.ambient) :
    (invariantAt (R.characters b).transforms Q t g = ∑ M, S.weight S.ambient M *
      ∫ π, A.coefficient M π * invariantCharacter (R.characters b) M π g ∂P.spectralMeasure M) ∧
    ∀ M, Integrable (fun π => ‖A.coefficient M π‖ * ‖invariantCharacter (R.characters b) M π g‖)
      (P.spectralMeasure M) :=
  RadiusComparison.expansion (ha.radius T R b hm) g

include ha T hm in
theorem Separated.split (g : L.Tests S.ambient)
    (hg : (C.component S.ambient).Estimated t
      ((C.level S.ambient).lift (componentTest C S.ambient g)))
    (htr : ∀ σ : C.Spherical S.ambient, σ.val.val.character (C.component S.ambient).dg
      ((C.level S.ambient).lift (componentTest C S.ambient g)).val =
        (R.characters b).ordinary S.ambient (C.inside S.ambient σ).val g) :
    invariantAt (R.characters b).transforms Q t g =
      (C.component S.ambient).discreteAt t (C.level S.ambient) (componentTest C S.ambient g) +
      (∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        IntertwiningComparison.pairIntegral (A.domain.outside D) (R.characters b) g M S.ambient) +
      ∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        ∫ π, A.coefficient M π * invariantCharacter (R.characters b) M π g ∂P.spectralMeasure M :=
  IntertwiningComparison.invariant_split (fun N f => (ha.radius T R b hm N f).comparison) Q
    (fun N f => (ha.radius T R b hm N f).project) g hg htr

end InductionParameters
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData
