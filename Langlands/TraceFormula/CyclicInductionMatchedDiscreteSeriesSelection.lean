import Langlands.BaseChange.CyclicInductionArchimedeanKernel
import Langlands.TraceFormula.CyclicInductionAuxiliaryDiscreteSeriesSelection

/-! # Discrete-series selection with matched archimedean kernels for cyclic induction -/

noncomputable section

set_option autoImplicit false

universe u v uW

namespace Langlands.TraceFormula

open MeasureTheory IsDedekindDomain
open Langlands.Automorphic Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped NumberField CompactlySupported Langlands.TraceFormula.PlaceCompletion TensorProduct

private local instance (R : Type*) [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _

private local instance (R : Type*) [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

private local instance {L : Type u} [Field L] [NumberField L] (w : FinitePlace L) :
    ValuativeRel (w.adicCompletion L) := (CompletionPadic.topologicalData w).valuativeRel

private local instance {L : Type u} [Field L] [NumberField L] (w : FinitePlace L) :
    IsNonarchimedeanLocalField (w.adicCompletion L) := (CompletionPadic.topologicalData w).localField

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : T2Space (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_t2Space R n

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : LocallyCompactSpace (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace R n

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace R n

private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (AutomorphicForms L n) := Submodule.addCommGroup _
private local instance {L : Type u} [Field L] [NumberField L] {n : ℕ}
    {w : FinitePlace L} (A : LocalRealization L n w) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Discrete-series selection in which the archimedean kernel of the selecting global test is
the product over the infinite places of tests matched with tests on `GL_{(r+1)d}`, whose own
product is a nonnegative smooth compactly supported kernel. -/
def CyclicInductionMatchedDiscreteSeriesSelectionStatement : Prop :=
  GeneralLinearDiscreteSeriesSelectionTestStatement.{u, uW, u} →
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)]
    (r d : ℕ) (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ d →
    ∀ (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary),
    χ.HasNormKernel L → χ.HasPrescribedInfinityComponent 1 →
    (∀ v : NumberField.InfinitePlace K,
      ∃ e : LocalBaseChangeAlgebra K L (Sum.inl v) ≃ₐ[placeCompletion K (Sum.inl v)]
          (Fin d → placeCompletion K (Sum.inl v)),
        ∀ z, e (tensorFactorAut (placeCompletion K (Sum.inl v)) σ z) =
          splitCyclicShift (placeCompletion K (Sum.inl v)) d (e z)) →
    ∀ (e₀ : L), e₀ ≠ 0 → σ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀ →
    (∀ B : Finset (FinitePlace K), ∃ p : FinitePlace K,
      p ∉ B ∧ (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal).IsPrime) →
    ∀ (ϖ : ∀ v : NumberField.InfinitePlace K,
      GeneralLinear ((r + 1) * d) (placeCompletion K (Sum.inl v)) →* Circle), (∀ v g, ϖ v g = 1) →
    ∀ (B : Finset (FinitePlace K)) (p₀ : FinitePlace K) (w₀ : FinitePlacesAbove L p₀)
      (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      (θ : E ≃+* w₀.1.adicCompletion L) (hθ : Continuous θ) (hθ' : Continuous θ.symm)
      (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear (r + 1) E) W),
    τ.IsIrreducible → IsSquareIntegrable τ →
    ∀ (μG : ∀ p : FinitePlace K, Measure (FiniteLocalGL K ((r + 1) * d) p))
      [∀ p, (μG p).IsHaarMeasure]
      (μH : ∀ w : FinitePlace L, Measure (FiniteLocalGL L (r + 1) w))
      [∀ w, (μH w).IsHaarMeasure]
      (μGinf : ∀ v : NumberField.InfinitePlace K,
        Measure (GeneralLinear ((r + 1) * d) (placeCompletion K (Sum.inl v))))
      [∀ v, (μGinf v).IsHaarMeasure]
      (μHinf : ∀ v : NumberField.InfinitePlace K,
        Measure (GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (Sum.inl v))))
      [∀ v, (μHinf v).IsHaarMeasure],
    ∃ (p₁ p₂ : FinitePlace K) (w₁ : FinitePlacesAbove L p₁) (w₂ : FinitePlacesAbove L p₂)
      (hw₁ : ∀ w : FinitePlacesAbove L p₁, w = w₁) (hw₂ : ∀ w : FinitePlacesAbove L p₂, w = w₂)
      (S : Finset (FinitePlace L))
      (f : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L (r + 1) w))
      (a : ArchimedeanGL.SmoothCompactKernel L (r + 1))
      (φinf : ∀ v : NumberField.InfinitePlace K,
        C_c(GeneralLinear ((r + 1) * d) (placeCompletion K (Sum.inl v)), ℂ))
      (finf : ∀ v : NumberField.InfinitePlace K,
        C_c(GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (Sum.inl v)), ℂ))
      (Φ : ArchimedeanGL.SmoothCompactKernel K ((r + 1) * d))
      (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, u} T)
      (hP : ∀ w, (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible)
      (η : (w₀.1.adicCompletion L)ˣ →* ℂˣ),
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧ p₁ ∉ B ∧ p₂ ∉ B ∧
      w₁.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w₂.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      w₀.1 ∈ S ∧ w₁.1 ∈ S ∧ w₂.1 ∈ S ∧
      IsCyclicInductionAuxiliaryFactor p₁ w₁ hw₁ b χ hχ σ e₀ (μG p₁) (μH w₁.1) (f w₁.1) ∧
      IsCyclicInductionAuxiliaryFactor p₂ w₂ hw₂ b χ hχ σ e₀ (μG p₂) (μH w₂.1) (f w₂.1) ∧
      (∀ v, AreWeightedTransferMatching
        (algebraRestrictionEmbedding
          (show Module.Basis (Fin d) (placeCompletion K (Sum.inl v))
            (LocalBaseChangeAlgebra K L (Sum.inl v)) from
            b.baseChange (placeCompletion K (Sum.inl v))) (r + 1)) (ϖ v)
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl v)) (μGinf v) (μHinf v) (φinf v)
        (finf v)) ∧
      (∀ g, Φ.val.val g = ∏ v, φinf v (infiniteUpperGL ((r + 1) * d) v g)) ∧
      (∀ g, a.val.val g = ∏ v, finf v (infiniteLocalGL K L (r + 1) v g)) ∧
      (∀ g, 0 ≤ (Φ.val.val g).re ∧ (Φ.val.val g).im = 0) ∧
      HasNonzeroCuspidalGlobalTestTrace L r S f a ∧ HasUnitaryCentralCharacter T ∧
      (∀ w ∈ S, Character.distribution (μH w) (P.localComponent w).representation
        (hP w).2 (f w) ≠ 0) ∧
      (∀ t : (w₀.1.adicCompletion L)ˣ, Valued.v (t : w₀.1.adicCompletion L) = 1 → η t = 1) ∧
      (∀ t, ‖(η t : ℂ)‖ = 1) ∧
      Nonempty ((twist (η.comp GeneralLinear.determinant)
        (τ.comp (generalLinearRingEquiv θ hθ hθ').symm.toMonoidHom)).Equiv
        (P.localComponent w₀.1).representation)

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the kernel-class selection to the class of products of matched archimedean tests. -/
theorem cyclicInductionMatchedDiscreteSeriesSelection :
    CyclicInductionMatchedDiscreteSeriesSelectionStatement.{u, v, uW} := by
  intro hsel K L _ _ _ _ _ _ _ r d σ hσ b χ hχ hnorm hχinf hSplit e₀ he₀ heig hInert ϖ hϖ
    B p₀ w₀ E _ _ _ _ θ hθ hθ' W _ _ τ hI hsq μG _ μH _ μGinf _ μHinf _
  obtain ⟨p₁, p₂, w₁, w₂, hw₁, hw₂, S, f, a, T, P, hP, η, h01, h02, h12, hp₁, hp₂, hr₁, hr₂,
      hw₀S, hw₁S, hw₂S, haux₁, haux₂, ⟨φinf, finf, Φ, hmatch, hΦ, ha, hΦnn⟩, htrace, hT, hdist,
      hη, hηunit, hiso⟩ :=
    cyclicInductionAuxiliaryKernelDiscreteSeriesSelection hsel K L r d σ hσ b χ hχ hnorm e₀ he₀
      heig hInert B p₀ w₀ E θ hθ hθ' W τ hI hsq μG μH
      (fun a => ∃ (φinf : ∀ v : NumberField.InfinitePlace K,
          C_c(GeneralLinear ((r + 1) * d) (placeCompletion K (Sum.inl v)), ℂ))
        (finf : ∀ v : NumberField.InfinitePlace K,
          C_c(GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (Sum.inl v)), ℂ))
        (Φ : ArchimedeanGL.SmoothCompactKernel K ((r + 1) * d)),
        (∀ v, AreWeightedTransferMatching
          (algebraRestrictionEmbedding
            (show Module.Basis (Fin d) (placeCompletion K (Sum.inl v))
              (LocalBaseChangeAlgebra K L (Sum.inl v)) from
              b.baseChange (placeCompletion K (Sum.inl v))) (r + 1)) (ϖ v)
          (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl v)) (μGinf v) (μHinf v) (φinf v)
          (finf v)) ∧
        (∀ g, Φ.val.val g = ∏ v, φinf v (infiniteUpperGL ((r + 1) * d) v g)) ∧
        (∀ g, a.val.val g = ∏ v, finf v (infiniteLocalGL K L (r + 1) v g)) ∧
        (∀ g, 0 ≤ (Φ.val.val g).re ∧ (Φ.val.val g).im = 0))
      (fun g₀ => by
        obtain ⟨φinf, finf, Φ, κ, hmatch, hΦ, hκ, hΦnn, hκnn, hκpos⟩ :=
          cyclicInductionInfinitePositiveKernelsStatement K L (r + 1) d (Nat.succ_pos r) b χ hχ
            hχinf σ hσ hSplit e₀ he₀ heig ϖ hϖ μGinf μHinf g₀
        exact ⟨κ, ⟨φinf, finf, Φ, hmatch, hΦ, hκ, hΦnn⟩,
          fun g => by simpa only [IsNonnegReal, ArchimedeanGL.kernelToContinuousMap_apply] using hκnn g,
          by simpa only [ArchimedeanGL.kernelToContinuousMap_apply] using hκpos⟩)
  exact ⟨p₁, p₂, w₁, w₂, hw₁, hw₂, S, f, a, φinf, finf, Φ, T, P, hP, η, h01, h02, h12, hp₁, hp₂,
    hr₁, hr₂, hw₀S, hw₁S, hw₂S, haux₁, haux₂, hmatch, hΦ, ha, hΦnn, htrace, hT, hdist, hη,
    hηunit, hiso⟩

end Langlands.TraceFormula
