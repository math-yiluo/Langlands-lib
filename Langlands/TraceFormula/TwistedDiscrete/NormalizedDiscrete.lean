import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedFourier
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Normalized

/-! # Selected discrete operators on adelic tests and their height coefficients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1206. Use the same normalized test in every regular class.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

universe u v w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hsmooth : SmoothOfRelativeDimension d G.X.hom}

local notation "H" => AdelicGroupPoints F G
local notation "D" => RealCharacterDual F G
local notation "L2" => Lp ℂ 2 (canonicalMeasure F G)
local notation "μ" => (Measure.haar : Measure H)
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G

/-- The two spectral labels before translation by a height character.
Only the restriction of `c` to the away subgroup is tested. -/
structure Label (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom) where
  ν : CanonicalInfinitesimalCharacter F G hsmooth
  c : AdelicGroupPoints F G → ℂ

variable (s : Label F G hsmooth)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))

open scoped Manifold ContDiff in
/-- The same isotypic selection on the automorphic quotient and the induced spaces. -/
def Label.parts {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : Representation ℂ H E) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) :
    Set (isotypicParts ρ hρ) :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  selectedParts 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) ρ hρ
    (ofInfinite F G).toMonoidHom s.ν (CanonicalSelectedTrace.outside (G := G) L V)
    (awayPoints F G V) s.c

variable {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

/-- Fixed-height coordinates, the twisted origin `aθ` and the normalized action
on the canonical automorphic Hilbert space. The inclusion and invariant projection
identify `A` with the fixed heights. -/
structure Datum (hG : IsConnectedReductive G) (A : Type u) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] where
  θ : H ≃* H
  ω : H →* Circle
  a : H
  ξ : H →* Circle
  continuous_ξ : Continuous ξ
  normOne : ∀ x ∈ normOneSubgroup F G, ξ x = 1
  fixed : ∀ x ∈ canonicalSubgroup F G, θ x = x → ξ x = 1
  transform : ∀ x ∈ canonicalSubgroup F G, ξ (θ x) = ξ x * ω x
  θa : D →ₗ[ℝ] D
  log_θ : ∀ g, characterLog F G (θ g) = θa (characterLog F G g)
  periodic : ∃ n : ℕ, 0 < n ∧ θa ^ n = 1
  project : D →L[ℝ] A
  embed : A →ₗ[ℝ] D
  project_embed : ∀ x, project (embed x) = x
  project_θ : ∀ y, project (θa y) = project y
  range_embed : LinearMap.range embed = LinearMap.ker (1 - θa)
  U : L2 ≃ₗᵢ[ℂ] L2
  covariance : TwistCovariant
    (characterTwist (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) ξ)
    (adjoint θ a) ω U

variable (B : Datum hG A)

/-- Pull back `λ = -2πi⟪·,p⟫` from the twisted height space. -/
def Datum.frequency (p : A) : D →L[ℝ] ℝ :=
  (-(2 * Real.pi)) • ((innerSL ℝ p).comp B.project)

/-- Height of `g a θ`, relative to the rational origin with height zero. -/
def Datum.height (g : H) : A :=
  B.project (characterLog F G B.a + characterLog F G g)

/-- The normalized adelic test including the single central determinant. -/
def Datum.test (f : H → ℂ) (p : A) : H → ℂ :=
  CanonicalSelectedFourier.normalizedTest B.frequency (characterLog F G B.a) B.θa f p

theorem Datum.test_apply (f : H → ℂ) (p : A) (g : H) :
    B.test f p g = (centralDeterminant B.θa : ℂ)⁻¹ *
      (𝐞 (-⟪B.height g, p⟫) : ℂ) * f g := by
  rw [test, CanonicalSelectedFourier.normalizedTest_apply, Real.fourierChar_apply']
  simp [frequency, height, real_inner_comm p]

theorem Datum.integrable_test {f : H → ℂ} (hf : Integrable f μ) (p : A) :
    Integrable (B.test f p) μ :=
  CanonicalSelectedFourier.integrable_normalizedTest _ _ _ hf p

/-- The canonical right action with the normalized split central character. -/
def Datum.action : Representation ℂ H L2 :=
  characterTwist (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) B.ξ

theorem Datum.norm_action (g : H) (x : L2) : ‖B.action g x‖ = ‖x‖ :=
  norm_characterTwist (norm_canonicalL2RightAction hG) B.ξ g x

theorem Datum.orbit (x : L2) : AEStronglyMeasurable (fun g => B.action g x) μ :=
  ((continuous_subtype_val.comp B.continuous_ξ).smul
    (continuous_canonicalL2RightAction_orbit hG x)).aestronglyMeasurable

/-- The integrated operator before compression, on the canonical quotient. -/
def Datum.integrated {f : H → ℂ} (hf : Integrable f μ) (p : A) : L2 →L[ℂ] L2 :=
  integratedOperator μ B.norm_action B.orbit (B.test f p) (B.integrable_test hf p)

/-- The selected space in the class `M = G`. -/
def mainSpace := selectedSpan (s.parts L V B.action B.norm_action)

instance mainSpace.completeSpace : CompleteSpace (mainSpace s L V B) :=
  inferInstanceAs (CompleteSpace (selectedSpan (s.parts L V B.action B.norm_action)))

/-- Selected integrated twisted operator in the class `M = G`. -/
def mainOp {f : H → ℂ} (hf : Integrable f μ) (p : A) :
    mainSpace s L V B →L[ℂ] mainSpace s L V B :=
  summandCompression (mainSpace s L V B) (B.integrated hf p ∘L
    B.U.toContinuousLinearEquiv.toContinuousLinearMap)

variable {κ : Type w} 
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
  {HP : κ → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : (Σ l, RegularClass (levi l)) → Type v} [∀ i, NormedAddCommGroup (HQ i)]
  [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
  (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
    (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)

/-- Replace all proper selections by the same pair of spectral labels used
on the canonical quotient. The induced actions already carry the central twist. -/
def selected : ProperTerms μ B.θ B.ω B.a Γ levi HP HQ :=
  { P with selected := fun l => s.parts L V (P.ρP l) (P.norm_ρP l) }

/-- The integrated virtual operator has one component on the canonical space
and one per proper regular class. The latter enter its trace with the Levi weights. -/
structure Operators where
  main : mainSpace s L V B →L[ℂ] mainSpace s L V B
  proper : ∀ i : Σ l, RegularClass (levi l),
    selectedSpan ((selected s L V B P).selected i.1) →L[ℂ]
      selectedSpan ((selected s L V B P).selected i.1)

variable {f : AdelicGroupPoints F G → ℂ}
  (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))

/-- The normalized `π_disc,ν,λ(c^V)(f)` in its regular-class components. -/
def piDisc (p : A) : Operators s L V B P where
  main := mainOp s L V B hf p
  proper i := (selected s L V B P).compression (B.test f) (B.integrable_test hf) i p

/-- Pointwise trace-class condition on the actual selected compressions. -/
def Operators.Traceable (T : Operators s L V B P) : Prop :=
  IsTraceClass T.main ∧ ∀ i, IsTraceClass (T.proper i)

variable [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

/-- Trace of the virtual operator, using the coefficient of each proper class once. -/
def Operators.trace (T : Operators s L V B P) : ℂ :=
  operatorTrace T.main + ∑ i : Σ l, RegularClass (levi l),
    ((levi i.1).coefficient i.2.val : ℂ) * operatorTrace (T.proper i)

theorem trace_piDisc (p : A) :
    Operators.trace s L V B P (piDisc s L V B P hf p) =
      operatorTrace (mainOp s L V B hf p) +
        (selected s L V B P).remainder (B.test f) (B.integrable_test hf) p := rfl

variable [MeasurableSpace A] [BorelSpace A]

/-- Integrability of the individual trace functions in the height parameter. -/
def IntegrableTraces : Prop :=
  Integrable (fun p => operatorTrace (mainOp s L V B hf p)) ∧
  ∀ i, Integrable (fun p => operatorTrace ((piDisc s L V B P hf p).proper i))

/-- `I_ν(c^V,X,f)` with external phase `exp(-λ(X))` in the coordinates of `frequency`. -/
def coefficient (X : A) : ℂ :=
  ∫ p, (𝐞 ⟪X, p⟫ : ℂ) * Operators.trace s L V B P (piDisc s L V B P hf p)

/-- The phase at height zero disappears. -/
theorem coefficient_zero : coefficient s L V B P hf 0 =
    ∫ p, Operators.trace s L V B P (piDisc s L V B P hf p) := by
  simp [coefficient]

/-- Distribution at fixed radius. `labels` indexes the admissible pairs and
`radius` evaluates the norm of the imaginary part of the infinitesimal character. -/
def atRadius (labels : Set (Label F G hsmooth))
    (radius : CanonicalInfinitesimalCharacter F G hsmooth → ℝ) (t : ℝ) : ℂ :=
  ∑' i : {s : Label F G hsmooth // s ∈ labels ∧ radius s.ν = t},
    coefficient i.val L V B P hf 0

/-- Finite summation may be exchanged with the integral at zero as soon as
the individual trace functions are integrable. -/
theorem coefficient_zero_split (hi : IntegrableTraces s L V B P hf) :
    Integrable (fun p => Operators.trace s L V B P (piDisc s L V B P hf p)) ∧
    coefficient s L V B P hf 0 = (∫ p, operatorTrace (mainOp s L V B hf p)) +
      ∑ i : Σ l, RegularClass (levi l), ((levi i.1).coefficient i.2.val : ℂ) *
        ∫ p, operatorTrace ((piDisc s L V B P hf p).proper i) := by
  obtain ⟨hr, he⟩ := integral_weighted_sum
    (fun i : Σ l, RegularClass (levi l) => ((levi i.1).coefficient i.2.val : ℂ))
    (fun i p => operatorTrace ((piDisc s L V B P hf p).proper i))
    (fun i => ∫ p, operatorTrace ((piDisc s L V B P hf p).proper i)) hi.2 (fun _ => rfl)
  refine ⟨hi.1.add hr, ?_⟩
  rw [coefficient_zero]
  exact (integral_add hi.1 hr).trans (congrArg _ he)

/-- The external height phase preserves the integrable bound. -/
theorem integrable_coefficient (hi : IntegrableTraces s L V B P hf) (X : A) :
    Integrable (fun p => (𝐞 ⟪X, p⟫ : ℂ) * Operators.trace s L V B P (piDisc s L V B P hf p)) := by
  have h := (coefficient_zero_split s L V B P hf hi).1
  refine h.norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact (Continuous.aestronglyMeasurable (f := fun p : A => (𝐞 ⟪X, p⟫ : ℂ))
      (by fun_prop)).mul h.aestronglyMeasurable
  · rw [norm_mul, Circle.norm_coe, one_mul]

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
