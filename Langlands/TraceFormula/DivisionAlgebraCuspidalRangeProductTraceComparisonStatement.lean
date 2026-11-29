import Langlands.TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonStatement
import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.BaseChange.CuspForm

/-! # Simple trace comparison for restricted products with a cuspidal factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.Analysis.OperatorIdeals
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.BaseChange (HasVanishingConstantTerms IsEllipticSupported)

namespace Langlands.TraceFormula

attribute [local instance] cuspidalProductComparisonIsAffine cuspidalProductComparisonSmooth cuspidalProductComparisonMeasurable cuspidalProductComparisonBorel

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

/-- For locally matching restricted products on `GL_n` and a central division algebra,
a cuspidal split factor at the first division place and regular support at the second give a
comparison of the traces on the full canonical quotients. The split integrated action has
cuspidal image. The scaling relates the fixed ambient Haar measures and works for all tests. -/
def DivisionAlgebraCuspidalRangeProductTraceComparisonStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A]
    [FiniteDimensional E A] [Algebra.IsCentral E A] (n : ℕ),
    Module.finrank E A = n ^ 2 →
    ∀ (hPD : ParabolicDynamicStatement.{0}),
    ∀ (hD : IsConnectedReductive Gₐ) (hG : IsConnectedReductive GLₙ)
      (p₁ p₂ : Langlands.Global.FinitePlace E), p₁ ≠ p₂ →
    ∀ (Δ₁ : Type) [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
      [FiniteDimensional (FiniteCompletion E p₁) Δ₁]
      [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁]
      [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion E p₁) Δ₁]
      (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
      (Δ₂ : Type) [DivisionRing Δ₂] [Algebra (FiniteCompletion E p₂) Δ₂]
      [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
      [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
      [TopologicalSpace Δ₂] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
      (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂),
    haveI := IsModuleTopology.isTopologicalRing (FiniteCompletion E p₁) Δ₁
    haveI := IsModuleTopology.isTopologicalRing (FiniteCompletion E p₂) Δ₂
    letI : MeasurableSpace Δ₁ˣ := borel _
    haveI : BorelSpace Δ₁ˣ := ⟨rfl⟩
    letI : MeasurableSpace Δ₂ˣ := borel _
    haveI : BorelSpace Δ₂ˣ := ⟨rfl⟩
    ∀ (μ₁ : Measure (GeneralLinear n (FiniteCompletion E p₁))) [μ₁.IsHaarMeasure]
      (μ'₁ : Measure Δ₁ˣ) [μ'₁.IsHaarMeasure]
      (μ₂ : Measure (GeneralLinear n (FiniteCompletion E p₂))) [μ₂.IsHaarMeasure]
      (μ'₂ : Measure Δ₂ˣ) [μ'₂.IsHaarMeasure],
    (∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
      Nonempty (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin n) (Fin n) (FiniteCompletion E p))) →
    Nonempty (InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing E)) →
    ∃ (S₀ : Finset (Langlands.Global.FinitePlace E))
      (s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
        (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
          Matrix (Fin n) (Fin n) (FiniteCompletion E p)))
      (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
        Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))
      (U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i)) (c : ℝ),
      p₁ ∈ S₀ ∧ p₂ ∈ S₀ ∧ 0 < c ∧ IsUniformlyIntegral E Gₐ U' ∧
      (∀ x : AdelicGroupPoints E Gₐ,
        ∀ᶠ p : Langlands.Global.FinitePlace E in Filter.cofinite,
          atPlace E Gₐ (.inr p) x ∈ U' (.inr p)) ∧
      (∀ p : Langlands.Global.FinitePlace E,
        IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
          IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p)))) ∧
      (∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂), p ∉ S₀ →
        U' (.inr p) = (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
            (p.adicCompletionIntegers E).toSubring).comap
          ((finiteAlgebraPlaceUnitEquiv E A p).trans
            (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom) ∧
      ∀ S : Finset (Langlands.Global.FinitePlace E), S₀ ⊆ S →
      ∀ (fInf : ArchimedeanGL.SmoothCompactKernel E n)
        (floc : ∀ p : Langlands.Global.FinitePlace E,
          SchwartzBruhat (GeneralLinear n (FiniteCompletion E p)))
        (f'₁ : SchwartzBruhat Δ₁ˣ) (f'₂ : SchwartzBruhat Δ₂ˣ),
        HasVanishingConstantTerms (floc p₁ : GeneralLinear n (FiniteCompletion E p₁) → ℂ) →
        IsEllipticSupported (floc p₂ : GeneralLinear n (FiniteCompletion E p₂) → ℂ) →
        IsDivisionRegularSupported (FiniteCompletion E p₂) Δ₂ (f'₂ : Δ₂ˣ → ℂ) →
        AreMatching μ₁ μ'₁ (floc p₁ : GeneralLinear n (FiniteCompletion E p₁) → ℂ)
          (f'₁ : Δ₁ˣ → ℂ) →
        AreMatching μ₂ μ'₂ (floc p₂ : GeneralLinear n (FiniteCompletion E p₂) → ℂ)
          (f'₂ : Δ₂ˣ → ℂ) →
      ∀ (φ' : ∀ p : Langlands.Global.FinitePlace E, PlaceGroupPoints E Gₐ (.inr p) → ℂ),
        (∀ x : PlaceGroupPoints E Gₐ (.inr p₁), φ' p₁ x =
          f'₁ (Units.mapEquiv t₁.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv E A p₁ x))) →
        (∀ x : PlaceGroupPoints E Gₐ (.inr p₂), φ' p₂ x =
          f'₂ (Units.mapEquiv t₂.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv E A p₂ x))) →
        (∀ p ∈ S, ∀ (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints E Gₐ (.inr p)),
          φ' p x = floc p (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv
            (finiteAlgebraPlaceUnitEquiv E A p x))) →
      ∀ (f : AdelicGroupPoints E GLₙ → ℂ) (f' : AdelicGroupPoints E Gₐ → ℂ),
        IsAdelicInfiniteFactorization E GLₙ S
          (fun x => fInf.1.1 (GeneralLinearGroupPoints.infiniteEquiv E n x))
          (fun p x => floc p (localGLEquiv E n (.inr p) x))
          (fun p => glIntegralSubgroup E n p) f →
        IsAdelicInfiniteFactorization E Gₐ S
          (fun x => fInf.1.1
            (Units.mapEquiv sInf.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv E A x)))
          φ' (fun p => U' (.inr p)) f' →
        IsAdelicTestFunction E GLₙ f ∧ IsAdelicTestFunction E Gₐ f' ∧
        ∃ (hf' : Integrable f' (Measure.haar : Measure (AdelicGroupPoints E Gₐ)))
          (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints E GLₙ))),
          IsTraceClass (canonicalIntegratedAction E Gₐ hD f' hf') ∧
          IsTraceClass (canonicalIntegratedAction E GLₙ hG f hf) ∧
          (operatorTrace (canonicalIntegratedAction E Gₐ hD f' hf') =
            (c : ℂ) * operatorTrace (canonicalIntegratedAction E GLₙ hG f hf)) ∧
          ∀ x, canonicalIntegratedAction E GLₙ hG f hf x ∈
            canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter hPD hG

end Langlands.TraceFormula
