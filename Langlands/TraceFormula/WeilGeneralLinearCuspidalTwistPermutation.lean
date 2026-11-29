import Langlands.TraceFormula.WeilGeneralLinearCuspidalDecomposition
import Langlands.TraceFormula.WeilGeneralLinearCuspidalMultiplicityOne
import Langlands.TraceFormula.GroupSchemeCuspidalTwistEquiv
import Langlands.TraceFormula.HilbertSumTwistPermutation

/-! # Permutation of Weil-restricted cuspidal summands by an adelic twist -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration
open Langlands.Global.AdelicWeilRestriction

namespace Langlands.TraceFormula

open AdelicGroupAutomorphism Langlands.Analysis

local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "Wᵣ(" K ", " L ", " r ")" =>
  weilGroup K L (GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- A compatible adelic twist permutes the irreducible summands in an internal
Hilbert sum of the full cuspidal space for Weil-restricted `GL_{r+1}`. -/
def WeilGeneralLinearCuspidalTwistPermutationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (r : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive Wᵣ(K, L, r))
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ(K, L, r))
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K Wᵣ(K, L, r))).IsMulRightInvariant],
    let W := Wᵣ(K, L, r)
    let S := fullAEL2CuspidalSubmodule K W hPD hW T i hi I e hc
    let π := fullAEL2CuspidalBoundedRightAction K W hPD hW T i hi I e hc
    let Γ := positiveRationalSubgroup K W T i
    let mQ := positiveRationalQuotientHaarMeasure K W T i
    ∀ (α : W ≅ W) (Θ : AdelicGroupPoints K W ≃ₜ* AdelicGroupPoints K W),
      (∀ x, Θ x = AdelicGroupPoints.map K W W α.hom x) →
      ∀ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
        (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm mQ mQ),
        ∃ (A : Set (Submodule ℂ S)) (_ : ∀ P : A, CompleteSpace P.val) (τ : A ≃ A),
          (∀ P ∈ A, IsIrreducibleClosedSummand π P) ∧
          IsHilbertSum ℂ (E := S) (fun P : A => P.val) (fun P : A => P.val.subtypeₗᵢ) ∧
          ∀ (P : A) (x : S), x ∈ P.val →
            ∃ y ∈ (τ P).val, (y : Lp ℂ 2 mQ) = twistOperator Γ Θ hΘ mQ hΘμ x.val

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Use Weil cuspidal multiplicity one to identify each twisted image with a summand
of the Hilbert decomposition. -/
theorem weilGeneralLinearCuspidalTwistPermutation :
    WeilGeneralLinearCuspidalTwistPermutationStatement.{u} := by
  intro K _ _ L _ _ _ _ r hPD hW T i hi _ I _ e hc _ W S π Γ mQ α Θ hα hΘ hΘμ
  let : IsAffine W.X.left := by
    let : IsAffineHom W.X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom W.X.hom
  let : LocallyOfFiniteType W.X.hom := by
    let : Smooth W.X.hom := hW.smooth
    infer_instance
  obtain ⟨A, hA, hSum, _⟩ := weilGeneralLinearCuspidalDecomposition K L r hPD hW T i hi I e hc
  let hComplete : ∀ P : A, CompleteSpace P.val :=
    fun P => (hA P.val P.property).2.1.completeSpace_coe
  let : ∀ P : A, CompleteSpace P.val := hComplete
  obtain ⟨U, hU, hCov⟩ :=
    groupSchemeCuspidalTwistEquiv K W hPD hW T i hi I e hc α Θ hα hΘ hΘμ
  have hOne := weilGeneralLinearCuspidalMultiplicityOne K L r hPD hW T i hi I e hc
  obtain ⟨τ, hτ⟩ :=
    hilbertSumTwistPermutation S (AdelicGroupPoints K W) π
      (norm_fullAEL2CuspidalBoundedRightAction K W hPD hW T i hi I e hc)
      A hA hSum hOne Θ.toMulEquiv U hCov
  refine ⟨A, hComplete, τ, hA, hSum, ?_⟩
  intro P x hx
  refine ⟨U x, ?_, hU x⟩
  rw [← hτ P]
  exact ⟨x, hx, rfl⟩

end Langlands.TraceFormula
