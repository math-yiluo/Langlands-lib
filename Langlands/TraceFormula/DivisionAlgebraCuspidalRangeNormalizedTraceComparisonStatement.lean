import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonStatement

/-! # The trace comparison with a cuspidal factor at a division place, with its constant fixed
by volumes

The comparison of `DivisionAlgebraCuspidalRangeProductTraceComparisonStatement` (a cuspidal
factor at the first division place, regular elliptic support at the second) for levels equal to
the preimages of the integral subgroups at every split finite place, with the constant fixed by
the volume identity of `DivisionAlgebraCuspidalProductTraceComparisonStatement`. See
`DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement.md`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.Analysis.OperatorIdeals
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.BaseChange (HasVanishingConstantTerms IsEllipticSupported)

namespace Langlands.TraceFormula

attribute [local instance] cuspidalProductComparisonIsAffine cuspidalProductComparisonSmooth
  cuspidalProductComparisonMeasurable cuspidalProductComparisonBorel

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

/-- **The trace comparison with a cuspidal factor at a division place, with its constant fixed
by volumes.** The comparison of `DivisionAlgebraCuspidalRangeProductTraceComparisonStatement`
between `G = GL_n` and the unit group `G' = Aˣ` of a central division algebra `A` of dimension
`n²` over a number field `E`, division at the finite places `p₁ ≠ p₂` (charts `t_j`) and split at
every other place, with the data and the constant of
`DivisionAlgebraCuspidalProductTraceComparisonStatement`.

There are algebra isomorphisms `s p : E_p ⊗[E] A ≃ M_n(E_p)` for the finite `p ≠ p₁, p₂` and
`sInf : E_∞ ⊗[E] A ≃ M_n(E_∞)`, a uniformly integral family `U'` of subgroups of the local
points of `G'`, compact and open at every finite place, containing almost every component of
every adelic point, equal to `(s p)⁻¹(GL_n(O_p))` at every finite `p ≠ p₁, p₂`, and a real
`c > 0` such that

* (the constant) for every Haar measure `μinf` on `G(E_∞)` and measurable `W ⊆ G(E_∞)`,
  `V_j ⊆ GL_n(E_{p_j})`, `V'_j ⊆ Δ_jˣ` of finite positive measure,
  `c · vol(B) · μ'₁(V'₁) · μ'₂(V'₂) = vol(B') · μ₁(V₁) · μ₂(V₂)` for the product sets `B`, `B'`
  described in `DivisionAlgebraCuspidalProductTraceComparisonStatement`;
* (the comparison) for every finite `S` containing `p₁`, `p₂`, and restricted products `f`, `f'`
  whose factors at `p₁` match (`AreMatching μ₁ μ'₁`) with vanishing constant terms on the split
  side, whose factors at `p₂` match (`AreMatching μ₂ μ'₂`) with regular elliptic support on the
  split side and regular support on the division side, and whose other factors agree through the
  charts: both are adelic tests, both canonical integrated actions are trace class,
  `tr R'(f') = c · tr R(f)`, and the range of `R(f)` lies in the cuspidal subspace. -/
def DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement : Prop :=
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
    ∃ (s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
        (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
          Matrix (Fin n) (Fin n) (FiniteCompletion E p)))
      (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
        Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))
      (U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i)) (c : ℝ),
      0 < c ∧ IsUniformlyIntegral E Gₐ U' ∧
      (∀ x : AdelicGroupPoints E Gₐ,
        ∀ᶠ p : Langlands.Global.FinitePlace E in Filter.cofinite,
          atPlace E Gₐ (.inr p) x ∈ U' (.inr p)) ∧
      (∀ p : Langlands.Global.FinitePlace E,
        IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
          IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p)))) ∧
      (∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂),
        U' (.inr p) = (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
            (p.adicCompletionIntegers E).toSubring).comap
          ((finiteAlgebraPlaceUnitEquiv E A p).trans
            (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom) ∧
      (∀ (μinf : Measure (InfiniteAdelicGroupPoints E GLₙ)) [μinf.IsHaarMeasure]
          (W : Set (InfiniteAdelicGroupPoints E GLₙ))
          (V₁ : Set (GeneralLinear n (FiniteCompletion E p₁)))
          (V₂ : Set (GeneralLinear n (FiniteCompletion E p₂)))
          (V'₁ : Set Δ₁ˣ) (V'₂ : Set Δ₂ˣ),
        MeasurableSet W → μinf W ≠ 0 → μinf W ≠ ⊤ →
        MeasurableSet V₁ → μ₁ V₁ ≠ 0 → μ₁ V₁ ≠ ⊤ →
        MeasurableSet V₂ → μ₂ V₂ ≠ 0 → μ₂ V₂ ≠ ⊤ →
        MeasurableSet V'₁ → μ'₁ V'₁ ≠ 0 → μ'₁ V'₁ ≠ ⊤ →
        MeasurableSet V'₂ → μ'₂ V'₂ ≠ 0 → μ'₂ V'₂ ≠ ⊤ →
        ENNReal.ofReal c *
            (Measure.haar : Measure (AdelicGroupPoints E GLₙ))
              {y | infinite E GLₙ y ∈ W ∧
                localGLEquiv E n (.inr p₁) (atPlace E GLₙ (.inr p₁) y) ∈ V₁ ∧
                localGLEquiv E n (.inr p₂) (atPlace E GLₙ (.inr p₂) y) ∈ V₂ ∧
                ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
                  atPlace E GLₙ (.inr p) y ∈ glIntegralSubgroup E n p} *
            μ'₁ V'₁ * μ'₂ V'₂ =
          (Measure.haar : Measure (AdelicGroupPoints E Gₐ))
              {y | (GeneralLinearGroupPoints.infiniteEquiv E n).symm
                    (Units.mapEquiv sInf.toRingEquiv.toMulEquiv
                      (finiteAlgebraInfiniteUnitEquiv E A (infinite E Gₐ y))) ∈ W ∧
                Units.mapEquiv t₁.toRingEquiv.toMulEquiv
                    (finiteAlgebraPlaceUnitEquiv E A p₁ (atPlace E Gₐ (.inr p₁) y)) ∈ V'₁ ∧
                Units.mapEquiv t₂.toRingEquiv.toMulEquiv
                    (finiteAlgebraPlaceUnitEquiv E A p₂ (atPlace E Gₐ (.inr p₂) y)) ∈ V'₂ ∧
                ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
                  atPlace E Gₐ (.inr p) y ∈ U' (.inr p)} *
            μ₁ V₁ * μ₂ V₂) ∧
      ∀ S : Finset (Langlands.Global.FinitePlace E), p₁ ∈ S → p₂ ∈ S →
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
