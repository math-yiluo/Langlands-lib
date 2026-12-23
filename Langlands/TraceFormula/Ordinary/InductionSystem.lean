import Langlands.TraceFormula.Ordinary.CentralInduction
import Langlands.TraceFormula.Ordinary.IntertwiningExpansion

/-! # The projected operator formula from the unrestricted radius expansion -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3200000

open MeasureTheory Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

open LeviSystem CentralFibre

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  GlobalInput.measurable GlobalInput.borel GlobalInput.prob DiscreteComponent.haar

universe v w u

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} (C : GlobalLabels.{w} P t) (N : S.Levi)

/-- Inducing operators on unrestricted norm-one tests, for all Levis below `N`. -/
structure InductionSystem where
  family : ∀ (M : S.Levi) (h : M ≤ N), CentralInduction.{v,w} (B.group N)
    (C.component M) t (L.RelativeTwists h)

namespace InductionSystem

variable {C N} (A : InductionSystem.{v,w} C N) (M : S.Levi)
  (g : (B.group N).A.D.normOne) (f : L.Tests N)

/-- The unrestricted series of one Levi, extended by zero. -/
def series : ℂ := if h : M ≤ N then (A.family M h).sum (P.axis h) g else 0

/-- Restrict the action to lifts of level tests on the selected support. -/
def atLevel (h : M ≤ N) (σ : (C.component M).support t) (η : L.RelativeTwists h) :
    WeightedOperators.{v} (L.Tests N) :=
  let R := (A.family M h).op ⟨σ.val, σ.property.1⟩ η
  { space := R.space
    action := R.action.comp (L.atLevi N).lift
    traceClass := fun x => R.traceClass ((L.atLevi N).lift x)
    weight := R.weight }

/-- The central series on the level, extended by zero. -/
def selected : ℂ := if h : M ≤ N then
  ∑' σ : (C.component M).support t,
    ∫ η, (C.component M).data.aDisc σ.val * (A.atLevel M h σ η).trace f ∂P.axis h
  else 0

/-- Translate a norm-one test by a central kernel element. -/
abbrev translate (z : kernel (B.group N).A.Z) :=
  (B.group N).A.D.centralTranslate (B.group N).smooth (B.group N).A.Z (B.group N).A.central z

/-- The integrand on the central quotient for one inducing Levi. -/
def integrand (q : LeftQuotient (B.group N).Γ) : ℂ :=
  A.series M (translate q.out g) *
    ((B.group N).A.onKernel q.out : ℂ)

theorem average (hs : ∀ h : M ≤ N,
    Summable ((A.family M h).contribution (P.axis h) ((L.atLevi N).lift f))) :
    Integrable (A.integrand M ((L.atLevi N).lift f)) (B.group N).dq ∧
    (∫ q, A.integrand M ((L.atLevi N).lift f) q ∂(B.group N).dq) = A.selected M f := by
  by_cases h : M ≤ N
  · obtain ⟨hi, he⟩ := (A.family M h).project (P.axis h) ((L.atLevi N).lift f) (hs h)
    unfold integrand series selected
    simp only [dite_eq_left h]
    exact ⟨hi, he.tsum_eq.symm⟩
  · unfold integrand series selected
    simp [h]

variable (Q : B.Spectra.{u})

/-- Average the unrestricted expansion on the central translates of the lift. -/
theorem project
    (hs : ∀ M (h : M ≤ N), Summable ((A.family M h).contribution (P.axis h) ((L.atLevi N).lift f)))
    (he : ∀ z : kernel (B.group N).A.Z,
      (B.group N).A.D.radiusJ (B.group N).smooth (Q N).C (Q N).ν (Q N).terms.J t
      (translate z ((L.atLevi N).lift f)) =
        ∑ M, S.weight N M * A.series M
          (translate z ((L.atLevi N).lift f))) :
    (B.group N).JAt (Q N) (L.atLevi N) t f = ∑ M, S.weight N M * A.selected M f := by
  change (∫ q : LeftQuotient (B.group N).Γ,
    (B.group N).A.D.radiusJ (B.group N).smooth (Q N).C (Q N).ν (Q N).terms.J t
      (translate q.out ((L.atLevi N).lift f)) *
        ((B.group N).A.onKernel q.out : ℂ) ∂(B.group N).dq) = _
  simp_rw [he, Finset.sum_mul, mul_assoc]
  change (∫ q, ∑ M, S.weight N M * A.integrand M ((L.atLevi N).lift f) q ∂(B.group N).dq) = _
  rw [integral_finsetSum _ (fun M _ => (A.average M f (hs M)).1.const_mul (S.weight N M))]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [integral_const_mul, (A.average M f (hs M)).2]

variable {D : OutsideData C} {W : L.CharacterData.{0,v}}
  (T : IntertwiningComparison D W f)

/-- Transport the projected sum to unitarily equivalent level models. -/
theorem selected_eq
    (hmodel : ∀ M (h : M ≤ N) (σ : (C.component M).support t), ∀ᵐ η ∂P.axis h,
      ∃ e : (A.atLevel M h σ η).space ≃ₗᵢ[ℂ] ((T.model M h).induced σ η).space,
        ((T.model M h).induced σ η).weight = isometryConj e (A.atLevel M h σ η).weight ∧
        ((T.model M h).induced σ η).action f = isometryConj e ((A.atLevel M h σ η).action f)) :
    ∑ M, S.weight N M * A.selected M f = T.globalSum := by
  unfold IntertwiningComparison.globalSum selected
  refine Finset.sum_congr rfl fun M _ => congrArg (S.weight N M * ·) ?_
  by_cases h : M ≤ N
  · simp only [dite_eq_left h]
    refine tsum_congr fun σ => integral_congr_ae ?_
    filter_upwards [hmodel M h σ] with η he
    obtain ⟨e, hw, ha⟩ := he
    unfold IntertwiningData.globalTerm
    rw [WeightedOperators.trace_apply, WeightedOperators.trace_apply, hw, ha,
      ← isometryConj_comp, operatorTrace_isometryConj _ _ ((A.atLevel M h σ η).traceClass_comp f)]
  · simp [h]

end InductionSystem

variable {C N} (D : OutsideData C) (W : L.CharacterData.{0,v})
  (Q : B.Spectra.{u}) (f : L.Tests N)

/-- The unrestricted operator formula at the translates of a lift and the
local splitting data, with a common realization up to unitary equivalence. -/
structure RadiusComparison where
  system : InductionSystem.{v,w} C N
  comparison : IntertwiningComparison D W f
  summable : ∀ M (h : M ≤ N),
    Summable ((system.family M h).contribution (P.axis h) ((L.atLevi N).lift f))
  formula : ∀ z : kernel (B.group N).A.Z,
    (B.group N).A.D.radiusJ (B.group N).smooth (Q N).C (Q N).ν (Q N).terms.J t
      (InductionSystem.translate z ((L.atLevi N).lift f)) =
        ∑ M, S.weight N M * system.series M (InductionSystem.translate z ((L.atLevi N).lift f))
  compatible : ∀ M (h : M ≤ N) (σ : (C.component M).support t), ∀ᵐ η ∂P.axis h,
    ∃ e : (system.atLevel M h σ η).space ≃ₗᵢ[ℂ] ((comparison.model M h).induced σ η).space,
      ((comparison.model M h).induced σ η).weight = isometryConj e (system.atLevel M h σ η).weight ∧
      ((comparison.model M h).induced σ η).action f =
        isometryConj e ((system.atLevel M h σ η).action f)

namespace RadiusComparison

variable {D W Q f}

theorem project (R : RadiusComparison D W Q f) :
    (B.group N).JAt (Q N) (L.atLevi N) t f = R.comparison.globalSum :=
  (R.system.project f Q R.summable R.formula).trans
    (R.system.selected_eq f R.comparison R.compatible)

/-- The fixed-radius invariant formula and absolute integrability on each Levi. -/
theorem expansion (R : ∀ N (x : L.Tests N), RadiusComparison D W Q x)
    (g : L.Tests S.ambient) :
    (invariantAt W.transforms Q t g = ∑ M, S.weight S.ambient M *
      ∫ π, spectralCoefficient D M π * invariantCharacter W M π g ∂P.spectralMeasure M) ∧
    ∀ M, Integrable (fun π => ‖spectralCoefficient D M π‖ * ‖invariantCharacter W M π g‖)
      (P.spectralMeasure M) :=
  ⟨IntertwiningComparison.invariant (fun J x => (R J x).comparison) Q
    (fun J x => (R J x).project) g,
    fun M => IntertwiningComparison.absolute (fun J x => (R J x).comparison) M g⟩

end RadiusComparison

end Langlands.TraceFormula.Ordinary.LeviInputs.Level
