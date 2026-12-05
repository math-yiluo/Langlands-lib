import Langlands.TraceFormula.WeightedNormOneOrbital
import Langlands.TraceFormula.TwistedOrbitHomeomorph
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalTest

/-!
# Positivity of weighted orbital integrals near the identity coset

For a continuous character `ω` of a σ-compact locally compact Hausdorff group, trivial on the
centralizer of `r`, whose conjugacy orbit through `r` is closed, the open mapping theorem
(`twistedOrbitHomeomorph`) gives an open neighbourhood `V` of `r` such that `Re ω(x) > 0`
whenever `x⁻¹ r x ∈ V` (`exists_isOpen_re_pos_of_isClosed_orbit`). On the norm-one adelic group,
the positive average of a nonnegative compactly supported continuous function that is positive
at `δ` and supported where the norm-one factor lies in such a `V` has a nonzero weighted
orbital integral at `δ` (`weightedNormOnePositiveAverage_orbitalIntegral_ne_zero`). See the
paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Topology
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration

universe u

section Orbit

variable {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [SigmaCompactSpace Y] [LocallyCompactSpace Y] [T2Space Y]

/-- **Open mapping.** If the conjugacy orbit of `r` is closed and the continuous character `ω`
is trivial on the centralizer of `r`, there is an open neighbourhood `V` of `r` such that
`Re ω(x) > 0` whenever `x⁻¹ r x ∈ V`. -/
theorem exists_isOpen_re_pos_of_isClosed_orbit (ω : Y →* Circle) (hωc : Continuous ω) (r : Y)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id Y) r, ω c = 1)
    (hO : IsClosed (TwistedOrbit (ContinuousMulEquiv.refl Y) r)) :
    ∃ V : Set Y, IsOpen V ∧ r ∈ V ∧ ∀ x : Y, x⁻¹ * r * x ∈ V → 0 < ((ω x : Circle) : ℂ).re := by
  let C := twistedCentralizer (ContinuousMulEquiv.refl Y) r
  let e := twistedOrbitHomeomorph (ContinuousMulEquiv.refl Y) r hO.isLocallyClosed
  let w : LeftQuotient C → ℝ := descend C (fun x => ((ω x : Circle) : ℂ).re) (fun c x => by
    have hc : ω c.val = 1 := hω c.val c.property
    simp only [map_mul, hc, one_mul])
  have hw : Continuous w := by
    apply continuous_quot_lift
    exact Complex.continuous_re.comp (continuous_subtype_val.comp hωc)
  let U : Set (LeftQuotient C) := w ⁻¹' Set.Ioi 0
  have hU : IsOpen U := isOpen_Ioi.preimage hw
  have hEU : IsOpen (e '' U) := e.isOpenMap U hU
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hEU
  have hmk (x : Y) : ((e (Quotient.mk _ x) : TwistedOrbit (ContinuousMulEquiv.refl Y) r) : Y) =
      x⁻¹ * r * x := rfl
  refine ⟨V, hV, ?_, ?_⟩
  · have h1 : Quotient.mk _ (1 : Y) ∈ U := by
      change 0 < ((ω 1 : Circle) : ℂ).re
      rw [map_one, Circle.coe_one, Complex.one_re]
      exact one_pos
    have h2 : e (Quotient.mk _ 1) ∈ Subtype.val ⁻¹' V := by
      rw [hVeq]
      exact ⟨_, h1, rfl⟩
    have h3 := hmk 1
    rw [inv_one, one_mul, mul_one] at h3
    change ((e (Quotient.mk _ 1) : TwistedOrbit (ContinuousMulEquiv.refl Y) r) : Y) ∈ V at h2
    rwa [h3] at h2
  · intro x hx
    have h2 : e (Quotient.mk _ x) ∈ Subtype.val ⁻¹' V := by
      change ((e (Quotient.mk _ x) : TwistedOrbit (ContinuousMulEquiv.refl Y) r) : Y) ∈ V
      rw [hmk]
      exact hx
    rw [hVeq] at h2
    obtain ⟨q, hq, hqe⟩ := h2
    rw [e.injective hqe] at hq
    exact hq

end Orbit

section NormOne

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i)

local notation "H" => normOneSubgroup K G

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The norm-one factor of a positive translate of a norm-one point is that point. -/
theorem normOneFactor_positivePointMap_mul (a : intrinsicSubgroup K T) (y : H) :
    normOneFactor K G T i hi I e (positivePointMap K G T i a * (y : AdelicGroupPoints K G)) = y :=
  congrArg Prod.snd ((normOneDecompositionEquiv K G T i hi I e).left_inv (a, y))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- If `F` vanishes off the set of points whose norm-one factor lies in `V`, its positive
average vanishes off `V`. -/
theorem mem_of_normOnePositiveAverage_ne_zero (ρ : Measure (intrinsicSubgroup K T))
    (F : AdelicGroupPoints K G → ℂ) (V : Set H)
    (hF : ∀ g, F g ≠ 0 → normOneFactor K G T i hi I e g ∈ V) (y : H)
    (hy : normOnePositiveAverage K G T i ρ F y ≠ 0) : y ∈ V := by
  by_contra hyV
  apply hy
  unfold normOnePositiveAverage
  have h0 : (fun a => F (positivePointMap K G T i a * (y : AdelicGroupPoints K G))) =
      fun _ => 0 := by
    funext a
    by_contra hne
    apply hyV
    have h := hF _ hne
    rwa [normOneFactor_positivePointMap_mul] at h
  rw [h0, integral_zero]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [(characterRestrict i).range.FiniteIndex] in
/-- The positive average of a function with nonnegative real values has nonnegative real
values. -/
theorem isNonnegReal_normOnePositiveAverage (ρ : Measure (intrinsicSubgroup K T))
    (F : AdelicGroupPoints K G → ℂ) (hF : ∀ g, IsNonnegReal (F g)) (y : H) :
    IsNonnegReal (normOnePositiveAverage K G T i ρ F y) := by
  unfold normOnePositiveAverage
  have hfun : (fun a => F (positivePointMap K G T i a * (y : AdelicGroupPoints K G))) =
      fun a => (((F (positivePointMap K G T i a * (y : AdelicGroupPoints K G))).re : ℝ) : ℂ) := by
    funext a
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      exact (hF _).2
  rw [hfun, integral_complex_ofReal]
  exact ⟨by rw [Complex.ofReal_re]; exact integral_nonneg fun a => (hF _).1, Complex.ofReal_im _⟩

set_option maxHeartbeats 1600000 in
/-- **Weighted positivity on the norm-one group.** Let `ω` be a continuous character of the
norm-one group trivial on the centralizer of `δ`, and `V` a set such that `Re ω(x) > 0` whenever
`x⁻¹ δ x ∈ V`. Let `f` be a compactly supported continuous function with nonnegative real values,
positive at `δ`, vanishing at the points whose norm-one factor is outside `V`. If continuous
compactly supported functions have integrable orbit functions at `δ`, the weighted orbital
integral of the positive average of `f` at `δ` is nonzero. -/
theorem weightedNormOnePositiveAverage_orbitalIntegral_ne_zero
    (ω : H →* Circle) (hωc : Continuous ω) (δ : H)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id H) δ, ω c = 1) (V : Set H)
    (hV : ∀ x : H, x⁻¹ * δ * x ∈ V → 0 < ((ω x : Circle) : ℂ).re)
    (f : C_c(AdelicGroupPoints K G, ℂ)) (hnn : ∀ g, IsNonnegReal (f g))
    (hsupp : ∀ g, f g ≠ 0 → normOneFactor K G T i hi I e g ∈ V)
    (hδ : 0 < (f (δ : AdelicGroupPoints K G)).re)
    (μC : Measure (twistedCentralizer (MonoidHom.id H) δ)) [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) δ)))
    (hν : IsCompatible _ (Measure.haar : Measure H) μC ν)
    (hint : ∀ φ : H → ℂ, Continuous φ → HasCompactSupport φ →
      Integrable (twistedOrbitFunction (MonoidHom.id H) δ φ) ν) :
    weightedOrbitalIntegral ω δ hω ν
      (normOnePositiveAverage K G T i (normalizedPositiveHaarMeasure K G T i hi I e hc) f) ≠ 0 := by
  let fOne := globalizationNormOneAverage K G T i hi I e hc f
  have heq : normOnePositiveAverage K G T i (normalizedPositiveHaarMeasure K G T i hi I e hc) f =
      fOne := rfl
  rw [heq]
  have hfOne_nn (z : H) : IsNonnegReal (fOne z) :=
    isNonnegReal_normOnePositiveAverage K G T i _ f hnn z
  have hcontW : Continuous (weightedOrbitFunction ω δ hω fOne) := by
    apply continuous_quot_lift
    exact (continuous_subtype_val.comp hωc).mul
      (fOne.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  have hintW : Integrable (weightedOrbitFunction ω δ hω fOne) ν := by
    refine (hint fOne fOne.continuous fOne.hasCompactSupport).mono
      hcontW.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h x =>
      rw [weightedOrbitFunction_mk, twistedOrbitFunction_mk, norm_mul, Circle.norm_coe, one_mul]
      rfl
  refine weightedOrbitalIntegral_ne_zero_of_re_nonneg ω hωc δ hω Measure.haar μC ν hν fOne
    fOne.continuous ?_ ?_ hintW
  · intro x
    by_cases h0 : fOne (x⁻¹ * δ * x) = 0
    · rw [h0, mul_zero, Complex.zero_re]
    · have hmem : x⁻¹ * δ * x ∈ V :=
        mem_of_normOnePositiveAverage_ne_zero K G T i hi I e _ f V hsupp _ h0
      have hre := hV x hmem
      rw [Complex.mul_re, (hfOne_nn _).2, mul_zero, sub_zero]
      exact mul_nonneg hre.le (hfOne_nn _).1
  · exact normOnePositiveAverage_re_pos K G T i hi I e hc f (fun g => (hnn g).1) δ hδ

end NormOne

end Langlands.TraceFormula
