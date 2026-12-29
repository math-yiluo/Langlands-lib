import Langlands.TraceFormula.Ordinary.SectionExpansion

/-! # Measurability of weighted section traces from scalar coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

open MeasureTheory Langlands.Analysis.OperatorIdeals TopologicalSpace
open scoped Classical InnerProductSpace CompactlySupported

namespace Langlands.TraceFormula.Ordinary

universe v w

namespace InducingSections

variable {M H : Type} [Group M] [Group H] [TopologicalSpace M] [TopologicalSpace H]
  {i : M →* H} {π : UnitaryClass.{0,w} M} {X : Type*} [MeasurableSpace X]
  (R : X → InducingSections.{v,w} i π)
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MetrizableSpace H]
  (dg : Measure H) [IsFiniteMeasureOnCompacts dg] [SFinite dg]

/-- Separate measurability in the parameter is enough for the coefficients
of the integrated action, even with varying spaces. -/
theorem measurable_action (u v : ∀ x, (R x).E)
    (hr : ∀ g, Measurable (fun x => ⟪u x, (R x).ρ g (v x)⟫_ℂ)) (f : C_c(H, ℂ)) :
    Measurable (fun x => ⟪u x, (R x).action dg f (v x)⟫_ℂ) := by
  let p : H → X → ℂ := fun g x => f g * ⟪u x, (R x).ρ g (v x)⟫_ℂ
  have hm : Measurable (Function.uncurry p) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x => f.continuous.mul (continuous_const.inner ((R x).continuous (v x))))
      (fun g => measurable_const.mul (hr g))
  have he (x) : ⟪u x, (R x).action dg f (v x)⟫_ℂ = ∫ g, p g x ∂dg := by
    have hi : Integrable (fun g => f g • (R x).ρ g (v x)) dg :=
      (f.continuous.smul ((R x).continuous (v x))).integrable_of_hasCompactSupport
        f.hasCompactSupport.smul_right
    rw [(R x).action_apply, ← integral_inner hi]
    simp only [inner_smul_right, p]
  simp_rw [he]
  exact hm.stronglyMeasurable.integral_prod_left.measurable

end InducingSections

namespace WeightedOperators

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {X : Type*} [MeasurableSpace X]
  (R : X → WeightedOperators.{v} V) (W : ∀ x, (R x).space →L[ℂ] (R x).space)
  {ι : Type*} [Countable ι] (b : ∀ x, HilbertBasis ι ℂ (R x).space)

/-- Expand each diagonal entry of the product in the basis before summing
the trace. The index set is fixed, the Hilbert space may depend on `x`. -/
theorem measurable_pairing (f : V)
    (ha : ∀ i j, Measurable (fun x => ⟪b x i, (R x).action f (b x j)⟫_ℂ))
    (hw : ∀ i j, Measurable (fun x => ⟪b x i, W x (b x j)⟫_ℂ)) :
    StronglyMeasurable (fun x => (R x).pairing f (W x)) := by
  have he (x) : (R x).pairing f (W x) =
      ∑' i, ⟪b x i, W x ((R x).action f (b x i))⟫_ℂ :=
    (operatorTraceBasis _ _ _ (b x) (isTraceClass_postcomp _ _ ((R x).traceClass f))).2
  have hd (x i) : ⟪b x i, W x ((R x).action f (b x i))⟫_ℂ =
      ∑' j, ⟪b x j, (R x).action f (b x i)⟫_ℂ * ⟪b x i, W x (b x j)⟫_ℂ := by
    have hs := ((b x).hasSum_repr ((R x).action f (b x i))).mapL
      ((innerSL ℂ (b x i)).comp (W x))
    simpa only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
      HilbertBasis.repr_apply_apply, smul_eq_mul] using hs.tsum_eq.symm
  simp_rw [he, hd]
  exact (Measurable.tsum fun i => Measurable.tsum fun j => (ha j i).mul (hw i j)).stronglyMeasurable

end WeightedOperators

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M K : S.Levi} {A : SectionFamily.{v,w} C N}
  (W : A.LocalWeights) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)

/-- A common enumeration of bases with measurable coefficients for each
group element and for the local intertwining weight. -/
structure MeasurableBasis where
  Index : Type
  [countable : Countable Index]
  basis : ∀ η, HilbertBasis Index ℂ (A.selected M (i.trans k) σ.val η).E
  action : ∀ g a b, Measurable (fun η =>
    ⟪basis η a, (A.selected M (i.trans k) σ.val η).ρ g (basis η b)⟫_ℂ)
  weight : ∀ a b, Measurable (fun η =>
    ⟪basis η a, W M (i.trans k) i k σ η (basis η b)⟫_ℂ)

attribute [local instance] MeasurableBasis.countable

variable {W i k σ}

theorem MeasurableBasis.localTrace (T : MeasurableBasis W i k σ) (f : L.Tests N) :
    StronglyMeasurable ((A.intertwining W M (i.trans k)).localTrace f i k σ) := by
  refine WeightedOperators.measurable_pairing (A.system.atLevel M (i.trans k) σ.val)
    (W M (i.trans k) i k σ) T.basis f (fun a b => ?_) T.weight
  exact InducingSections.measurable_action (A.selected M (i.trans k) σ.val) (C.component N).dg
    (fun η => T.basis η a) (fun η => T.basis η b) (fun g => T.action g a b)
    ((L.atLevi N).lift f).val

end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
