import Langlands.TraceFormula.Ordinary.InducingSections
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof

/-! # Transport of inducing sections under an ambient isomorphism -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported NNReal

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel

universe v w

variable {M G H : Type} [Group M] [Group G] [Group H]
  [TopologicalSpace M] [TopologicalSpace G] [TopologicalSpace H]
  {i : M →* G} {π : UnitaryClass.{0,w} M} (R : InducingSections.{v,w} i π)
  (e : H ≃ₜ* G) (j : M →* H) (he : ∀ m, e (j m) = i m)

/-- Pull back the right action and evaluations, keeping the same dense subspace. -/
def pullback : InducingSections.{v,w} j π where
  E := R.E
  ρ := R.ρ.comp e.toMulEquiv.toMonoidHom
  norm g := R.norm (e g)
  continuous v := (R.continuous v).comp e.continuous
  sections := R.sections
  dense := R.dense
  stable g := R.stable (e g)
  eval :=
    { toFun := fun v x => R.eval v (e x)
      map_add' := by intro u v; funext x; rw [map_add]; rfl
      map_smul' := by intro c v; funext x; rw [map_smul]; rfl }
  injective := by
    intro v w h
    apply R.injective
    funext x
    obtain ⟨g, rfl⟩ := e.surjective x
    exact congrFun h g
  translate g v x := by
    change R.eval ⟨_, R.stable (e g) v⟩ (e x) = R.eval v (e (x * g))
    rw [R.translate, map_mul]
  covariance m v x := by
    change R.eval v (e (j m * x)) = π.model.act m (R.eval v (e x))
    rw [map_mul, he, R.covariance]

variable [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
  [SecondCountableTopology G] [SecondCountableTopology H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  (dh : Measure H) [dh.IsHaarMeasure]

theorem pullback_action (f : C_c(G, ℂ)) (g : C_c(H, ℂ)) (hg : ∀ x, g x = f (e x)) :
    (pullback R e j he).action dh g = R.action (dh.map e) f := by
  apply ContinuousLinearMap.ext
  intro v
  refine ((pullback R e j he).action_apply dh g v).trans
    (Eq.trans ?_ (R.action_apply (dh.map e) f v).symm)
  change (∫ x, g x • R.ρ (e x) v ∂dh) = (∫ y, f y • R.ρ y v ∂dh.map e)
  refine Eq.trans ?_ (integral_map_equiv (μ := dh) e.toHomeomorph.toMeasurableEquiv
    (fun y => f y • R.ρ y v)).symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact congrArg (fun z : ℂ => z • R.ρ (e x) v) (hg x)

variable [LocallyCompactSpace G] (dg : Measure G) [dg.IsHaarMeasure]

theorem pullback_action_haar (f : C_c(G, ℂ)) (g : C_c(H, ℂ)) (hg : ∀ x, g x = f (e x)) :
    (pullback R e j he).action dh g = (haarScalarFactor (dh.map e) dg : ℂ) • R.action dg f := by
  rw [pullback_action R e j he dh f g hg]
  apply ContinuousLinearMap.ext
  intro v
  rw [_root_.smul_apply, R.action_apply, R.action_apply]
  conv_lhs => rw [isMulLeftInvariant_eq_smul (dh.map e) dg, integral_smul_nnreal_measure]
  rw [Complex.coe_smul]
  rfl

theorem pullback_trace (f : C_c(G, ℂ)) (g : C_c(H, ℂ)) (hg : ∀ x, g x = f (e x))
    (ht : IsTraceClass (R.action dg f)) :
    IsTraceClass ((pullback R e j he).action dh g) ∧
      operatorTrace ((pullback R e j he).action dh g) =
        (haarScalarFactor (dh.map e) dg : ℂ) * operatorTrace (R.action dg f) := by
  rw [pullback_action_haar R e j he dh dg f g hg]
  exact ⟨isTraceClass_smul _ _ ht, operatorTrace_smul _ _ ht⟩

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
