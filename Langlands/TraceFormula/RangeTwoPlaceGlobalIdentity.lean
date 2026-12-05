import Langlands.TraceFormula.TwoPlaceGlobalIdentity
import Langlands.TraceFormula.RangeTwoPlaceFibreIdentity
import Langlands.TraceFormula.RangeTwoPlaceIsolation

/-!
# The identity of characters at the two division places, with a cuspidal factor at the first

The fibre identity `rangeTwoPlaceFibreIdentity`, applied to the test families of
`Langlands.TraceFormula.TwoPlaceIsolation` (auxiliary place equal to `p₁`), and
`rangeTwoPlaceIsolation` give an identity of finite sums of products of characters at the two
places `p₁`, `p₂` where the division algebra ramifies. The sums run over the summands of
`L²([G'])` and of `L²([GL_n])` with the Hecke characters, the archimedean component and the
characters at the places of `T₀ \ {p₁, p₂}` of a base summand. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.JacquetLanglands
open Langlands.Global.ArchimedeanGL
open Langlands.Analysis.OperatorIdeals
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.BaseChange (IsEllipticSupported HasVanishingConstantTerms)

namespace Langlands.TraceFormula

local instance rangeTwoPlaceGlobalIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance rangeTwoPlaceGlobalSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance rangeTwoPlaceGlobalMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance rangeTwoPlaceGlobalBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

/-- The Borel σ-algebra on `GL_n(F ⊗ ℝ)`. -/
local instance rangeTwoPlaceGlobalInfiniteMeasurable (F : Type) [Field F] [NumberField F] (n : ℕ) :
    MeasurableSpace (InfiniteAdelicGL F n) :=
  borel _

local instance rangeTwoPlaceGlobalInfiniteBorel (F : Type) [Field F] [NumberField F] (n : ℕ) :
    BorelSpace (InfiniteAdelicGL F n) :=
  ⟨rfl⟩

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {n : ℕ}
  {U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i)}
  {hU' : ∀ p : Langlands.Global.FinitePlace E,
    IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
      IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p)))}
  {p₁ p₂ : Langlands.Global.FinitePlace E}
  {ν₁ : Measure (PlaceGroupPoints E Gₐ (.inr p₁))}
  {ν₂ : Measure (PlaceGroupPoints E Gₐ (.inr p₂))}
  [∀ v, (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ v).IsHaarMeasure]
  {s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
    (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p))}
  {hU's : ∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂),
    U' (.inr p) = (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
        (p.adicCompletionIntegers E).toSubring).comap
      ((finiteAlgebraPlaceUnitEquiv E A p).trans
        (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom}
  {T₀ : Finset (Langlands.Global.FinitePlace E)}

set_option maxHeartbeats 12800000 in
/-- The fibre identity of `rangeTwoPlaceFibreIdentity` for the test families of
`Langlands.TraceFormula.TwoPlaceIsolation` (with the auxiliary place equal to `p₁`), as an
identity of finite sums. -/
theorem rangeTwoPlaceGlobalIdentity_fibre
    (harch : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    (hPD : ParabolicDynamicStatement.{0})
    {hD : IsConnectedReductive Gₐ} {hG : IsConnectedReductive GLₙ}
    [∀ v : Langlands.Global.FinitePlace E,
      TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
    [∀ v : Langlands.Global.FinitePlace E,
      TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))]
    (hp : p₁ ≠ p₂)
    (Δ₁ : Type) [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
    [FiniteDimensional (FiniteCompletion E p₁) Δ₁]
    [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁]
    [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsTopologicalRing Δ₁]
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    (Δ₂ : Type) [DivisionRing Δ₂] [Algebra (FiniteCompletion E p₂) Δ₂]
    [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
    [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
    [TopologicalSpace Δ₂] [IsModuleTopology (FiniteCompletion E p₂) Δ₂] [IsTopologicalRing Δ₂]
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    [MeasurableSpace Δ₁ˣ] [BorelSpace Δ₁ˣ] [MeasurableSpace Δ₂ˣ] [BorelSpace Δ₂ˣ]
    (μ₁ : Measure (GeneralLinear n (FiniteCompletion E p₁))) [μ₁.IsHaarMeasure]
    (hμ₁ : μ₁ = (splitLocalHaar E n p₁).map (splitLocalChart E n p₁))
    (μ₂ : Measure (GeneralLinear n (FiniteCompletion E p₂))) [μ₂.IsHaarMeasure]
    (hμ₂ : μ₂ = (splitLocalHaar E n p₂).map (splitLocalChart E n p₂))
    (μ'₁ : Measure Δ₁ˣ) [μ'₁.IsHaarMeasure]
    (hμ'₁ : μ'₁ = ν₁.map (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁))
    (μ'₂ : Measure Δ₂ˣ) [μ'₂.IsHaarMeasure]
    (hμ'₂ : μ'₂ = ν₂.map (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))
    (c : ℝ) (hc : 0 < c)
    (hbox : ∀ (μinf : Measure (InfiniteAdelicGroupPoints E GLₙ)) [μinf.IsHaarMeasure]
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
            μ₁ V₁ * μ₂ V₂)
    (hGT : ∀ S : Finset (Langlands.Global.FinitePlace E), p₁ ∈ S → p₂ ∈ S →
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
            canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter hPD hG)
    {J : Type} (P₂ : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)))
    [∀ j, CompleteSpace (P₂ j)]
    (hexp₂ : ∀ (f : AdelicGroupPoints E GLₙ → ℂ), IsAdelicTestFunction E GLₙ f →
      ∀ u : Langlands.Global.FinitePlace E,
        (∀ x y : AdelicGroupPoints E GLₙ,
          HasVanishingConstantTerms (fun g : GeneralLinear n (FiniteCompletion E u) =>
            f (x * ofPlace E GLₙ (.inr u) ((localGLEquiv E n (.inr u)).symm g) * y))) →
      ∀ hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints E GLₙ)),
        IsTraceClass (canonicalIntegratedAction E GLₙ hG f hf) →
        (∀ j, IsTraceClass (E := (P₂ j : Submodule ℂ _))
          ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction E GLₙ hG f hf ∘L
            (P₂ j).subtypeL)) ∧
        HasSum (fun j => operatorTrace (E := (P₂ j : Submodule ℂ _))
            ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction E GLₙ hG f hf ∘L
              (P₂ j).subtypeL))
          (operatorTrace (canonicalIntegratedAction E GLₙ hG f hf)))
    {I : Type} (P₁ : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ)))
    [∀ i, CompleteSpace (P₁ i)]
    (hexp₁ : ∀ B : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ) →L[ℂ]
        Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ),
      IsTraceClass B →
      (∀ i, IsTraceClass (E := (P₁ i : Submodule ℂ _))
        ((P₁ i).orthogonalProjectionOnto ∘L B ∘L (P₁ i).subtypeL)) ∧
      HasSum (fun i => operatorTrace (E := (P₁ i : Submodule ℂ _))
          ((P₁ i).orthogonalProjectionOnto ∘L B ∘L (P₁ i).subtypeL))
        (operatorTrace B))
    (μinf₂ : Measure (InfiniteAdelicGroupPoints E GLₙ)) [μinf₂.IsHaarMeasure]
    (μinf₁ : Measure (InfiniteAdelicGroupPoints E Gₐ)) [μinf₁.IsHaarMeasure]
    (hμinf : μinf₁ = μinf₂.map ((GeneralLinearGroupPoints.infiniteHomeomorph E n).trans
      (divisionInfiniteChart E A n sInf).symm))
    (D₁ : ∀ i, SummandFactorization hD (divisionCompSubgroup E A U' hU') (fun v => (hU' v).2)
      (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂) μinf₁ (P₁ i))
    (D₂ : ∀ j, SummandFactorization hG (splitIntegralSubgroup E n)
      (isCompact_splitIntegralSubgroup E n) (splitLocalHaar E n) μinf₂ (P₂ j))
    (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀)
    (i₀ : {i : I // ∀ p ∉ T₀, Module.finrank ℂ
      (fixedVectors ((D₁ i).ρ p) (divisionCompSubgroup E A U' hU' p).toSubgroup) = 1})
    (floc₁ : SchwartzBruhat (GeneralLinear n (FiniteCompletion E p₁)))
    (floc₂ : SchwartzBruhat (GeneralLinear n (FiniteCompletion E p₂)))
    (f'₁ : SchwartzBruhat Δ₁ˣ) (f'₂ : SchwartzBruhat Δ₂ˣ)
    (hcusp₁ : HasVanishingConstantTerms (floc₁ : GeneralLinear n (FiniteCompletion E p₁) → ℂ))
    (hell₂ : IsEllipticSupported (floc₂ : GeneralLinear n (FiniteCompletion E p₂) → ℂ))
    (hreg₂ : IsDivisionRegularSupported (FiniteCompletion E p₂) Δ₂ (f'₂ : Δ₂ˣ → ℂ))
    (hmatch₁ : AreMatching μ₁ μ'₁ (floc₁ : GeneralLinear n (FiniteCompletion E p₁) → ℂ)
      (f'₁ : Δ₁ˣ → ℂ))
    (hmatch₂ : AreMatching μ₂ μ'₂ (floc₂ : GeneralLinear n (FiniteCompletion E p₂) → ℂ)
      (f'₂ : Δ₂ˣ → ℂ))
    [Fintype (twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀)]
    [Fintype (twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀)]
    (x : ∀ p : isolationPlaces T₀ p₁ p₂ p₁, SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p.1)))
    (φ₀ : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p₁))) (z₀ : (FiniteCompletion E p₁)ˣ)
    (fs₂ : ∀ p : Langlands.Global.FinitePlace E, SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p)))
    (hfs₂def : fs₂ = splitTestFamily n (isolationPlaces T₀ p₁ p₂ p₁) p₁ p₂ p₁ x φ₀ z₀
      (Hecke.TestFunction.pullback (splitLocalChart E n p₁).toHomeomorph floc₁)
      (Hecke.TestFunction.pullback (splitLocalChart E n p₂).toHomeomorph floc₂))
    (fs₁ : ∀ p : Langlands.Global.FinitePlace E, SchwartzBruhat (PlaceGroupPoints E Gₐ (.inr p)))
    (hfs₁def : fs₁ = divisionTestFamily A n s fs₂
      (Hecke.TestFunction.pullback
        (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).toHomeomorph f'₁)
      (Hecke.TestFunction.pullback
        (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).toHomeomorph f'₂)) :
    ∑ k : twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀,
        ∏ p ∈ T₀, Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p)
          ((D₁ k.1.1).ρ p) ((D₁ k.1.1).admissible p) (fs₁ p) =
      ∑ k : twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀,
        ∏ p ∈ T₀, Character.distribution (splitLocalHaar E n p) ((D₂ k.1.1).ρ p)
          ((D₂ k.1.1).admissible p) (fs₂ p) := by
  let floc₀ : ∀ p : Langlands.Global.FinitePlace E,
      SchwartzBruhat (GeneralLinear n (FiniteCompletion E p)) := fun p =>
    Hecke.TestFunction.pullback (splitLocalChart E n p).symm.toHomeomorph (fs₂ p)
  have hfl₁ : (floc₀ p₁ : GeneralLinear n (FiniteCompletion E p₁) → ℂ) = floc₁ := by
    funext y
    show fs₂ p₁ ((splitLocalChart E n p₁).symm y) = floc₁ y
    rw [hfs₂def, splitTestFamily_left _ _ _ _ _ _ hp]
    show floc₁ ((splitLocalChart E n p₁) ((splitLocalChart E n p₁).symm y)) = floc₁ y
    rw [ContinuousMulEquiv.apply_symm_apply]
  have hfl₂ : (floc₀ p₂ : GeneralLinear n (FiniteCompletion E p₂) → ℂ) = floc₂ := by
    funext y
    show fs₂ p₂ ((splitLocalChart E n p₂).symm y) = floc₂ y
    rw [hfs₂def, splitTestFamily_right]
    show floc₂ ((splitLocalChart E n p₂) ((splitLocalChart E n p₂).symm y)) = floc₂ y
    rw [ContinuousMulEquiv.apply_symm_apply]
  have h : ∑' k : twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀,
        ∏ p ∈ T₀, Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p)
          ((D₁ k.1.1).ρ p) ((D₁ k.1.1).admissible p) (fs₁ p) =
      ∑' k : twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀,
        ∏ p ∈ T₀, Character.distribution (splitLocalHaar E n p) ((D₂ k.1.1).ρ p)
          ((D₂ k.1.1).admissible p) (fs₂ p) :=
    rangeTwoPlaceFibreIdentity (hU's := hU's) harch htc hPD hp Δ₁ t₁ Δ₂ t₂ μ₁ hμ₁ μ₂ hμ₂ μ'₁
    hμ'₁ μ'₂ hμ'₂ sInf c hc hbox hGT P₂ hexp₂ P₁ hexp₁ μinf₂ μinf₁ hμinf D₁ D₂ hp₁ hp₂ i₀
    floc₀ f'₁ f'₂ (by rw [hfl₁]; exact hcusp₁) (by rw [hfl₂]; exact hell₂) hreg₂
    (by rw [hfl₁]; exact hmatch₁) (by rw [hfl₂]; exact hmatch₂) fs₁ fs₂
    (fun p _ y => by
      show fs₂ p y = fs₂ p ((splitLocalChart E n p).symm (splitLocalChart E n p y))
      rw [ContinuousMulEquiv.symm_apply_apply])
    (fun y => by
      rw [hfs₁def, divisionTestFamily_left s _ _ _ hp]
      rfl)
    (fun y => by
      rw [hfs₁def, divisionTestFamily_right s _ _ _]
      rfl)
    (fun p _ h₁ h₂ y => by
      rw [hfs₁def, divisionTestFamily_of_ne s _ _ _ h₁ h₂,
        ← localGLEquiv_divisionSplitLocalEquiv E A n p (s p h₁ h₂) y]
      show fs₂ p (divisionSplitLocalEquiv E A n p (s p h₁ h₂) y) =
        fs₂ p ((splitLocalChart E n p).symm
          (splitLocalChart E n p (divisionSplitLocalEquiv E A n p (s p h₁ h₂) y)))
      rw [ContinuousMulEquiv.symm_apply_apply])
  exact sum_eq_of_tsum_eq _ _ h

set_option maxHeartbeats 12800000 in
open Classical in
/-- **The identity at the two division places, with a cuspidal factor at the first.** In the
setting of `rangeTwoPlaceFibreIdentity`, let the fibres of a base summand `i₀` be finite, let
`floc₁` (with vanishing constant terms) and `f'₁` be matching tests at `p₁`, and `floc₂`
(elliptically supported) and `f'₂` (regularly supported) matching tests at `p₂`. Then the sum of
`Θ_{p₁}(f'₁) · Θ_{p₂}(f'₂)` over the members of the division fibre with the characters at the
places of `T₀ \ {p₁, p₂}` of `i₀` equals the sum of `Θ_{p₁}(floc₁) · Θ_{p₂}(floc₂)` over the
members of the split fibre with these characters. -/
theorem rangeTwoPlaceGlobalIdentity
    (harch : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    (hPD : ParabolicDynamicStatement.{0})
    {hD : IsConnectedReductive Gₐ} {hG : IsConnectedReductive GLₙ}
    [∀ v : Langlands.Global.FinitePlace E,
      TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
    [∀ v : Langlands.Global.FinitePlace E,
      TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))]
    (hp : p₁ ≠ p₂)
    (Δ₁ : Type) [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
    [FiniteDimensional (FiniteCompletion E p₁) Δ₁]
    [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁]
    [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsTopologicalRing Δ₁]
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    (Δ₂ : Type) [DivisionRing Δ₂] [Algebra (FiniteCompletion E p₂) Δ₂]
    [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
    [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
    [TopologicalSpace Δ₂] [IsModuleTopology (FiniteCompletion E p₂) Δ₂] [IsTopologicalRing Δ₂]
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    [MeasurableSpace Δ₁ˣ] [BorelSpace Δ₁ˣ] [MeasurableSpace Δ₂ˣ] [BorelSpace Δ₂ˣ]
    (μ₁ : Measure (GeneralLinear n (FiniteCompletion E p₁))) [μ₁.IsHaarMeasure]
    (hμ₁ : μ₁ = (splitLocalHaar E n p₁).map (splitLocalChart E n p₁))
    (μ₂ : Measure (GeneralLinear n (FiniteCompletion E p₂))) [μ₂.IsHaarMeasure]
    (hμ₂ : μ₂ = (splitLocalHaar E n p₂).map (splitLocalChart E n p₂))
    (μ'₁ : Measure Δ₁ˣ) [μ'₁.IsHaarMeasure]
    (hμ'₁ : μ'₁ = ν₁.map (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁))
    (μ'₂ : Measure Δ₂ˣ) [μ'₂.IsHaarMeasure]
    (hμ'₂ : μ'₂ = ν₂.map (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))
    (c : ℝ) (hc : 0 < c)
    (hbox : ∀ (μinf : Measure (InfiniteAdelicGroupPoints E GLₙ)) [μinf.IsHaarMeasure]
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
            μ₁ V₁ * μ₂ V₂)
    (hGT : ∀ S : Finset (Langlands.Global.FinitePlace E), p₁ ∈ S → p₂ ∈ S →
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
            canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter hPD hG)
    {J : Type} (P₂ : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)))
    [∀ j, CompleteSpace (P₂ j)]
    (hexp₂ : ∀ (f : AdelicGroupPoints E GLₙ → ℂ), IsAdelicTestFunction E GLₙ f →
      ∀ u : Langlands.Global.FinitePlace E,
        (∀ x y : AdelicGroupPoints E GLₙ,
          HasVanishingConstantTerms (fun g : GeneralLinear n (FiniteCompletion E u) =>
            f (x * ofPlace E GLₙ (.inr u) ((localGLEquiv E n (.inr u)).symm g) * y))) →
      ∀ hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints E GLₙ)),
        IsTraceClass (canonicalIntegratedAction E GLₙ hG f hf) →
        (∀ j, IsTraceClass (E := (P₂ j : Submodule ℂ _))
          ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction E GLₙ hG f hf ∘L
            (P₂ j).subtypeL)) ∧
        HasSum (fun j => operatorTrace (E := (P₂ j : Submodule ℂ _))
            ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction E GLₙ hG f hf ∘L
              (P₂ j).subtypeL))
          (operatorTrace (canonicalIntegratedAction E GLₙ hG f hf)))
    {I : Type} (P₁ : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ)))
    [∀ i, CompleteSpace (P₁ i)]
    (hexp₁ : ∀ B : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ) →L[ℂ]
        Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ),
      IsTraceClass B →
      (∀ i, IsTraceClass (E := (P₁ i : Submodule ℂ _))
        ((P₁ i).orthogonalProjectionOnto ∘L B ∘L (P₁ i).subtypeL)) ∧
      HasSum (fun i => operatorTrace (E := (P₁ i : Submodule ℂ _))
          ((P₁ i).orthogonalProjectionOnto ∘L B ∘L (P₁ i).subtypeL))
        (operatorTrace B))
    (μinf₂ : Measure (InfiniteAdelicGroupPoints E GLₙ)) [μinf₂.IsHaarMeasure]
    (μinf₁ : Measure (InfiniteAdelicGroupPoints E Gₐ)) [μinf₁.IsHaarMeasure]
    (hμinf : μinf₁ = μinf₂.map ((GeneralLinearGroupPoints.infiniteHomeomorph E n).trans
      (divisionInfiniteChart E A n sInf).symm))
    (D₁ : ∀ i, SummandFactorization hD (divisionCompSubgroup E A U' hU') (fun v => (hU' v).2)
      (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂) μinf₁ (P₁ i))
    (D₂ : ∀ j, SummandFactorization hG (splitIntegralSubgroup E n)
      (isCompact_splitIntegralSubgroup E n) (splitLocalHaar E n) μinf₂ (P₂ j))
    (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀)
    (i₀ : {i : I // ∀ p ∉ T₀, Module.finrank ℂ
      (fixedVectors ((D₁ i).ρ p) (divisionCompSubgroup E A U' hU' p).toSubgroup) = 1})
    (floc₁ : SchwartzBruhat (GeneralLinear n (FiniteCompletion E p₁)))
    (floc₂ : SchwartzBruhat (GeneralLinear n (FiniteCompletion E p₂)))
    (f'₁ : SchwartzBruhat Δ₁ˣ) (f'₂ : SchwartzBruhat Δ₂ˣ)
    (hcusp₁ : HasVanishingConstantTerms (floc₁ : GeneralLinear n (FiniteCompletion E p₁) → ℂ))
    (hell₂ : IsEllipticSupported (floc₂ : GeneralLinear n (FiniteCompletion E p₂) → ℂ))
    (hreg₂ : IsDivisionRegularSupported (FiniteCompletion E p₂) Δ₂ (f'₂ : Δ₂ˣ → ℂ))
    (hmatch₁ : AreMatching μ₁ μ'₁ (floc₁ : GeneralLinear n (FiniteCompletion E p₁) → ℂ)
      (f'₁ : Δ₁ˣ → ℂ))
    (hmatch₂ : AreMatching μ₂ μ'₂ (floc₂ : GeneralLinear n (FiniteCompletion E p₂) → ℂ)
      (f'₂ : Δ₂ˣ → ℂ))
    [Fintype (twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀)]
    [Fintype (twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀)] :
    ∑ k : twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀ with
        (∀ p ∈ (Finset.univ : Finset (isolationPlaces T₀ p₁ p₂ p₁)),
          divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
              (ne_right_of_mem_isolationPlaces p.2) ((D₁ k.1.1).ρ p.1)
              ((D₁ k.1.1).admissible p.1) =
            divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
              (ne_right_of_mem_isolationPlaces p.2) ((D₁ i₀.1).ρ p.1)
              ((D₁ i₀.1).admissible p.1)),
      Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁) ((D₁ k.1.1).ρ p₁)
          ((D₁ k.1.1).admissible p₁)
          (Hecke.TestFunction.pullback
            (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).toHomeomorph f'₁) *
        Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂) ((D₁ k.1.1).ρ p₂)
          ((D₁ k.1.1).admissible p₂)
          (Hecke.TestFunction.pullback
            (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).toHomeomorph f'₂) =
      ∑ k : twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀ with
        (∀ p ∈ (Finset.univ : Finset (isolationPlaces T₀ p₁ p₂ p₁)),
          Character.distribution (splitLocalHaar E n p.1) ((D₂ k.1.1).ρ p.1)
              ((D₂ k.1.1).admissible p.1) =
            divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
              (ne_right_of_mem_isolationPlaces p.2) ((D₁ i₀.1).ρ p.1)
              ((D₁ i₀.1).admissible p.1)),
      Character.distribution (splitLocalHaar E n p₁) ((D₂ k.1.1).ρ p₁)
          ((D₂ k.1.1).admissible p₁)
          (Hecke.TestFunction.pullback (splitLocalChart E n p₁).toHomeomorph floc₁) *
        Character.distribution (splitLocalHaar E n p₂) ((D₂ k.1.1).ρ p₂)
          ((D₂ k.1.1).admissible p₂)
          (Hecke.TestFunction.pullback (splitLocalChart E n p₂).toHomeomorph floc₂) := by
  classical
  exact rangeTwoPlaceIsolation (K₁ := twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀)
    (K₂ := twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀) hU's hp D₁ D₂
    (fun k => k.1.1) (fun k => k.1.1) T₀ hp₁ hp₂ 0 1
    (Hecke.TestFunction.pullback
      (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).toHomeomorph f'₁)
    (Hecke.TestFunction.pullback
      (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).toHomeomorph f'₂)
    (Hecke.TestFunction.pullback (splitLocalChart E n p₁).toHomeomorph floc₁)
    (Hecke.TestFunction.pullback (splitLocalChart E n p₂).toHomeomorph floc₂)
    (fun x => rangeTwoPlaceGlobalIdentity_fibre (hU's := hU's) harch htc hPD hp Δ₁ t₁ Δ₂ t₂ μ₁
      hμ₁ μ₂ hμ₂ μ'₁ hμ'₁ μ'₂ hμ'₂ sInf c hc hbox hGT P₂ hexp₂ P₁ hexp₁ μinf₂ μinf₁ hμinf D₁ D₂
      hp₁ hp₂ i₀ floc₁ floc₂ f'₁ f'₂ hcusp₁ hell₂ hreg₂ hmatch₁ hmatch₂ x 0 1 _ rfl _ rfl) ⟨i₀, fun _ => rfl, (D₁ i₀.1).unitarilyEquivalent_archimedeanTransport_refl _⟩

end Langlands.TraceFormula
