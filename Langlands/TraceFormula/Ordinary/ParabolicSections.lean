import Langlands.TraceFormula.Ordinary.ParabolicCorrection
import Langlands.TraceFormula.Ordinary.SectionDescent

/-! # Fixed-parabolic factorization on induced sections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2800000

open Langlands.GMFamily Filter MeasureTheory
open scoped Classical Topology InnerProductSpace ComplexConjugate

namespace Langlands.TraceFormula.Ordinary

open OutsideSplitting OutsideEstimate OutsideRatios ChamberSplitting

namespace ChamberSplitting

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P : Finset E} {a : Submodule ℝ E} {b c : Family a}

/-- A change of scalar germ whose face limits are those of the unit family. -/
structure ScalarChange (R : Finset E) (a : Submodule ℝ E) (b c : Family a) where
  scalar : Family a
  family : IsFamily R a scalar
  limits : HasLimits R a scalar (unitValues a)
  same : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ Q, scalar Q Λ * b Q Λ = c Q Λ

namespace Operators

variable (J : Operators a H) (R) (b c)

/-- Use the smooth correction on regular data. Leave other families alone. -/
def adjusted : Operators a H :=
  if h : Nonempty (ScalarChange R a b c) ∧ (∀ z y, IsFamily R a (J.matrix z y)) then
    fun Q Λ => h.1.some.scalar Q Λ • J Q Λ
  else J

variable {J R b c}

omit [CompleteSpace H] in
theorem adjusted_family (hc : Nonempty (ScalarChange R a b c))
    (hJ : ∀ z y, IsFamily R a (J.matrix z y)) (z y : H) :
    IsFamily R a ((J.adjusted R b c).matrix z y) := by
  have he : (J.adjusted R b c).matrix z y = familyMul a hc.some.scalar (J.matrix z y) := by
    funext Q Λ
    simp only [adjusted, dite_eq_left (And.intro hc hJ), matrix, familyMul,
      smul_apply, inner_smul_right]
  rw [he]
  constructor
  · intro Q hQ
    exact (hc.some.family.1 Q hQ).mul ((hJ z y).1 Q hQ)
  · intro Q hQ Q' hQ' v hv Λ hΛ
    simp only [familyMul, hc.some.family.2 Q hQ Q' hQ' v hv Λ hΛ,
      (hJ z y).2 Q hQ Q' hQ' v hv Λ hΛ]

omit [CompleteSpace H] in
theorem adjusted_germ (hc : Nonempty (ScalarChange R a b c))
    (hJ : ∀ z y, IsFamily R a (J.matrix z y)) {T : Operators a H} {y : H}
    (he : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ Q ∈ parabolics R a,
      J Q Λ y = b Q Λ • T Q Λ y) :
    ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ Q ∈ parabolics R a,
      J.adjusted R b c Q Λ y = c Q Λ • T Q Λ y := by
  filter_upwards [he, hc.some.same] with Λ hΛ hs Q hQ
  rw [adjusted, dite_eq_left (And.intro hc hJ), smul_apply,
    hΛ Q hQ, smul_smul, hs Q]

theorem induced_adjusted (J : Operators a H) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (b c : Family a) : (J.adjusted R b c).induced R a = J.induced R a := by
  by_cases h : Nonempty (ScalarChange R a b c) ∧ (∀ z y, IsFamily R a (J.matrix z y))
  · let d := h.1.some
    let r : Representative R a d.scalar (unitValues a) :=
      ⟨d.scalar, d.family, d.limits, Eventually.of_forall fun _ _ => rfl⟩
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro z
    rw [inner_split hR ha (adjusted_family h.1 h.2) h.2 r z y (by
      filter_upwards with Λ Q _
      rw [adjusted, dite_eq_left h, smul_apply])]
    have hm := (mem_leviSpaces_iff hR ha a).mpr ⟨le_rfl, ha⟩
    simp [unitValues, ite_mul, hm]
  · rw [adjusted, dite_eq_right h]

end Operators

/-- The product of the full relative normalizing shifts and the half
Plancherel shifts for roots reversed from `P`. -/
def fixedRatios (a : Submodule ℝ E) (P : Finset E) (r : Factors E) (x : E) : Family a :=
  rootProduct a P (fun _ _ => 1) fun α v => shift (r.neg α) (coord a x α) v *
    (half a r.pos x α v * half a r.neg x α v)⁻¹

omit [FiniteDimensional ℝ E] in
private theorem analytic_shift {g : ℝ → ℂ} {t : ℝ} (hg : AnalyticAt ℝ g t) (hne : g t ≠ 0) :
    AnalyticAt ℝ (shift g t) 0 ∧ shift g t 0 = 1 := by
  refine ⟨?_, by simp [shift, hne]⟩
  have h : AnalyticAt ℝ (fun x : ℝ => t + x) 0 := analyticAt_const.add analyticAt_id
  exact analyticAt_const.mul (hg.comp_of_eq h (by simp))

theorem partial_change (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (F : E → PartialL) (x : E) (hx : ∀ α ∈ P, coord a x α ∈ (F α).domain) :
    Nonempty (ScalarChange R a (fixedRatios a P (partialRatios F) x)
      (OutsideRatios.family a P (partialRatios F) x)) := by
  let s : ShiftRatios P := {
    pos := fun α => shift ((partialRatios F).pos α) (coord a x α)
    neg := fun α => shift ((partialRatios F).neg α) (coord a x α)
    regular := by
      intro α hα
      obtain ⟨hg, hn⟩ := (F α).analytic_ratio (hx α hα)
      have hp := analytic_shift hg hn
      exact ⟨hp.1, hp.2, analytic_shift ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hg)
        ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hn)⟩ }
  obtain ⟨r⟩ := s.representative hR ha hP
  refine ⟨⟨r.scalar, r.family, r.limits, ?_⟩⟩
  filter_upwards [r.same, s.adjust_mul_fixed a] with Λ he hm Q
  rw [← he Q]
  exact hm Q

end ChamberSplitting

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M : S.Levi}
  (D : OutsideData C) (h : M ≤ N) (σ : C.Spherical M)

def fixedChambers (η : L.RelativeTwists h) : Family (D.a M) :=
  fixedRatios (D.a M) (D.positive M ∩ subsystem D.R (D.a N))
    (partialRatios (D.products M σ).choose) (D.parameter h η)

theorem ae_change : ∀ᵐ η ∂P.axis h,
    Nonempty (ScalarChange (subsystem D.R (D.a N)) (D.a M)
      (fixedChambers D h σ η) (outsideChambers D h σ η)) := by
  have := D.haar h
  have hr := ae_regularSet D.R (D.a M) (D.a N) (D.products M σ).choose
    ((P.axis h).map (D.parameter h))
  filter_upwards [ae_of_ae_map (D.parameter h).measurable.aemeasurable hr] with η hη
  obtain ⟨hR, ha, _⟩ := subsystem_geometry D.roots (D.levi M) (D.above h)
  have hp : D.positive M ∩ subsystem D.R (D.a N) ∈ parabolics (subsystem D.R (D.a N)) (D.a M) := by
    obtain ⟨y, hy⟩ := exists_regular_point D.R (D.a N)
    rw [subsystem_eq D.roots hy]
    exact inter_leviRoots_mem_parabolics (D.parabolic M)
  exact partial_change hR ha hp _ _ (regular_coordinate (D.parabolic M) (D.antitone_a h) hη)

variable (A : SectionFamily.{v,w} C N)

/-- The fixed-parabolic product on outside fixed sections at regular twists. -/
structure ParabolicFactorization where
  globalOp : ∀ M (h : M ≤ N) (σ : C.Spherical M) (η : L.RelativeTwists h),
    Operators (D.a M) (A.selected M h σ.val η).E
  normalized : ∀ M (h : M ≤ N) (σ : C.Spherical M) (η : L.RelativeTwists h),
    Operators (D.a M) (A.selected M h σ.val η).E
  regular : ∀ M (h : M ≤ N) (σ : C.Spherical M), ∀ᵐ η ∂P.axis h,
    (∀ z y, IsFamily (subsystem D.R (D.a N)) (D.a M)
      ((globalOp M h σ η).matrix z y)) ∧
    (∀ z y, IsFamily (subsystem D.R (D.a N)) (D.a M)
      ((normalized M h σ η).matrix z y)) ∧
    ∀ y : (A.selected M h σ.val η).E,
      (∀ k, (A.selected M h σ.val η).ρ ((L.atLevi N).outsideInclusion k) y = y) →
      ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ (D.a M)), ∀ Q ∈ parabolics (subsystem D.R (D.a N)) (D.a M),
        globalOp M h σ η Q Λ y = fixedChambers D h σ η Q Λ • normalized M h σ η Q Λ y

namespace ParabolicFactorization

variable {D A} (T : ParabolicFactorization D A)

def chambers : A.ChamberFactorization D where
  globalOp M h σ η := (T.globalOp M h σ η).adjusted (subsystem D.R (D.a N))
    (fixedChambers D h σ η) (outsideChambers D h σ η)
  normalized := T.normalized
  regular M h σ := by
    filter_upwards [T.regular M h σ, ae_change D h σ] with η ht hc
    exact ⟨Operators.adjusted_family hc ht.1, ht.2.1,
      fun y hy => Operators.adjusted_germ hc ht.1 (ht.2.2 y hy)⟩

theorem globalWeights (η : L.RelativeTwists h) : T.chambers.globalWeights M h σ η =
    (T.globalOp M h σ η).induced (subsystem D.R (D.a N)) (D.a M) := by
  obtain ⟨hR, ha, _⟩ := subsystem_geometry D.roots (D.levi M) (D.above h)
  exact Operators.induced_adjusted _ hR ha _ _

end ParabolicFactorization
end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
