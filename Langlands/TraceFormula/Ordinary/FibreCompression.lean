import Langlands.TraceFormula.Ordinary.FullAxes
import Langlands.TraceFormula.Ordinary.IntertwiningTrace
import Langlands.Analysis.OperatorTraceProof

/-! # Trace transfer from a global section space to local fibres -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped Classical

namespace Langlands.TraceFormula.Ordinary

universe u v w r

namespace WeightedOperators

variable {V : Type u} [AddCommGroup V] [Module ℂ V] (T : WeightedOperators.{v} V)
  (f : V) (A : T.space →L[ℂ] T.space) (U : WeightedOperators.{w} V)

/-- Factor the global action through the local space and compress the global
weight in the opposite direction. The local action includes a scalar `b`. -/
def Compresses (b : ℂ) : Prop :=
  ∃ (i : U.space →L[ℂ] T.space) (p : T.space →L[ℂ] U.space) (g : U.space →L[ℂ] U.space),
    IsTraceClass g ∧ T.action f = i ∘L g ∘L p ∧ p ∘L A ∘L i = U.weight ∧ U.action f = b • g

variable {T f A U}

theorem Compresses.trace {b : ℂ} (h : T.Compresses f A U b) :
    U.trace f = b * T.pairing f A := by
  obtain ⟨i, p, g, hg, hT, hw, hU⟩ := h
  have ht := (operatorTraceCyclicity U.space T.space g (A ∘L i) p hg).2.2
  have hu := (operatorTraceCyclicity U.space U.space g U.weight (ContinuousLinearMap.id ℂ _) hg).2.2
  rw [trace_apply, hU, ContinuousLinearMap.comp_smul,
    operatorTrace_smul _ _ (isTraceClass_postcomp _ _ hg)]
  congr 1
  change operatorTrace (U.weight ∘L g) = operatorTrace (A ∘L T.action f)
  rw [hT]
  change operatorTrace (U.weight ∘L g) = operatorTrace (((A ∘L i) ∘L g) ∘L p)
  rw [ht]
  change operatorTrace (U.weight ∘L g) = operatorTrace (g ∘L (p ∘L A ∘L i))
  rw [hw]
  exact hu

end WeightedOperators

namespace LeviInputs.Level

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {H : D.HeightPairing}
  {W : L.SpectralOperators.{0,r}} {M K N : S.Levi}

/-- Bundle the diagonal action with the identity weight. -/
def SpectralOperators.ordinaryOp (W : L.SpectralOperators.{0,r}) (N : S.Levi) (π : L.Rep N) :
    WeightedOperators.{0} (L.Tests N) where
  space := π.val.model.P.space
  action := CentralDatum.Level.action (W.measures N) π
  traceClass := W.traceable N π
  weight := ContinuousLinearMap.id ℂ _

theorem OutsideData.join_self_right (i : M ≤ N) (ξ : L.RelativeTwists i)
    (ψ : L.RelativeTwists (le_refl N)) : D.join i le_rfl (ξ, ψ) = ξ := by
  apply (D.parameter i).injective
  apply Subtype.ext
  have hψ : D.parameter (le_refl N) ψ = 0 := by
    rw [Subsingleton.elim ψ ((D.parameter (le_refl N)).symm 0), MeasurableEquiv.apply_symm_apply]
  rw [D.parameter_join, hψ]
  exact add_zero _

namespace OutsideData.FullAxes

variable (X : FullAxes H W) (k : K < N) (π : L.Rep K) (f : L.Tests N)
  (ψ : L.RelativeTwists k.le) (T : WeightedOperators.{v} (L.Tests N)) (A : T.space →L[ℂ] T.space)

/-- The varying local action has a cutoff in the full ambient twist direction,
normalized at height zero. -/
def FibreCompression : Prop :=
  ∃ b : L.Twists N → ℂ, (∫ τ, b τ ∂W.dξ N) = 1 ∧ ∀ᵐ τ ∂W.dξ N,
    T.Compresses f A (W.op N K k π (X.join k.le (ψ, τ))) (b τ)

variable {X k π f ψ T A}

theorem FibreCompression.fibre_eq (h : X.FibreCompression k π f ψ T A) :
    X.fibre k π f ψ = T.pairing f A := by
  obtain ⟨b, hb, ht⟩ := h
  calc
    _ = ∫ τ, b τ * T.pairing f A ∂W.dξ N := integral_congr_ae (ht.mono fun _ hc => hc.trace)
    _ = _ := by rw [integral_mul_const, hb, one_mul]

end OutsideData.FullAxes

namespace IntertwiningData

variable (X : D.FullAxes H W) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)
  (f : L.Tests N) (J : IntertwiningData.{v,w} C (i.trans k))

/-- The operator hypotheses on a branch, separated into the ordinary action
on the diagonal and a family over the ambient twists for proper inclusion. -/
def BranchCompression (ξ : L.RelativeTwists i) : Prop :=
  let π := P.branch i (C.inside M σ) ξ
  if e : K = N then
    (J.induced σ.val (D.join i k (ξ, 1))).Compresses f
      (J.localWeight i k σ (D.join i k (ξ, 1))) (W.ordinaryOp N (e ▸ π)) 1
  else
    ∀ᵐ ψ ∂P.axis k, X.FibreCompression (lt_of_le_of_ne k e) π f ψ
      (J.induced σ.val (D.join i k (ξ, ψ))) (J.localWeight i k σ (D.join i k (ξ, ψ)))

variable {X i k σ f J}

theorem BranchCompression.integral (hn : D.NormalizedAxes) {ξ : L.RelativeTwists i}
    (h : J.BranchCompression X i k σ f ξ) :
    (∫ ψ, J.localTrace f i k σ (D.join i k (ξ, ψ)) ∂P.axis k) =
      W.weighted N K k (P.branch i (C.inside M σ) ξ) f := by
  unfold BranchCompression at h
  dsimp only at h
  by_cases e : K = N
  · subst K
    rw [dite_eq_left rfl, D.join_self_right i ξ 1] at h
    simp only [OutsideData.join_self_right]
    rw [integral_const, Measure.real, P.normalized, ENNReal.toReal_one, one_smul, W.weighted_self]
    exact (h.trace.trans (one_mul _)).symm
  · rw [dite_eq_right e] at h
    rw [X.proper_eq hn (lt_of_le_of_ne k e)]
    exact integral_congr_ae (h.mono fun _ hc => hc.fibre_eq.symm)

end IntertwiningData
end LeviInputs.Level
end Langlands.TraceFormula.Ordinary
