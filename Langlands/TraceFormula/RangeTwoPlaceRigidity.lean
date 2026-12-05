import Langlands.TraceFormula.RangeTwoPlaceCount
import Langlands.TraceFormula.TwoPlaceFibreFiniteness

/-!
# Two division summands of the same supercuspidal type coincide

Two members `i₀`, `i₁` of a Hilbert sum family of irreducible summands of `L²([G'])` with the
same Hecke characters off a finite set `T₀`, whose components at the first division place are
Jacquet–Langlands partners of square-integrable supercuspidal representations, are equal. The
two applications of `rangeTwoPlaceCount` give summands of `L²([GL_n])` with the Hecke characters
of `i₀` and of `i₁`; strong multiplicity one makes them equal, so `i₁` lies in the division fibre
of `i₀` with the same characters at the isolation places, and the components at the first place
agree by the uniqueness of the local correspondence. See the paired Markdown.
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

local instance rangeTwoPlaceRigidityIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance rangeTwoPlaceRigiditySmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance rangeTwoPlaceRigidityMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance rangeTwoPlaceRigidityBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

/-- The Borel σ-algebra on `GL_n(F ⊗ ℝ)`. -/
local instance rangeTwoPlaceRigidityInfiniteMeasurable (F : Type) [Field F] [NumberField F] (n : ℕ) :
    MeasurableSpace (InfiniteAdelicGL F n) :=
  borel _

local instance rangeTwoPlaceRigidityInfiniteBorel (F : Type) [Field F] [NumberField F] (n : ℕ) :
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

/-- Two representations unitarily equivalent to a third are unitarily equivalent to each
other. -/
theorem ArchimedeanUnitary.UnitarilyEquivalent.of_common {F : Type} [Field F] [NumberField F]
    {n : ℕ} {H H₁ H₂ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] {σ : InfiniteAdelicGL F n →* (H →L[ℂ] H)}
    {σ₁ : InfiniteAdelicGL F n →* (H₁ →L[ℂ] H₁)} {σ₂ : InfiniteAdelicGL F n →* (H₂ →L[ℂ] H₂)}
    (h₁ : ArchimedeanUnitary.UnitarilyEquivalent σ σ₁)
    (h₂ : ArchimedeanUnitary.UnitarilyEquivalent σ σ₂) :
    ArchimedeanUnitary.UnitarilyEquivalent σ₁ σ₂ := by
  obtain ⟨u₁, hu₁⟩ := h₁
  obtain ⟨u₂, hu₂⟩ := h₂
  refine ⟨u₁.symm.trans u₂, fun g x => ?_⟩
  have hx : u₁.symm (σ₁ g x) = σ g (u₁.symm x) := by
    apply u₁.injective
    rw [LinearIsometryEquiv.apply_symm_apply, hu₁, LinearIsometryEquiv.apply_symm_apply]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hx, hu₂]

set_option maxHeartbeats 12800000 in
/-- **Rigidity in the division fibre.** -/
theorem rangeTwoPlaceRigidity
    (hNM : SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0})
    (hJL : JacquetLanglandsCharZeroStatement.{0, 0, 0})
    (hgen : Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement)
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
    (i₁ : {i : I // ∀ p ∉ T₀, Module.finrank ℂ
      (fixedVectors ((D₁ i).ρ p) (divisionCompSubgroup E A U' hU' p).toSubgroup) = 1})
    (r : ℕ) (hnr : n = r + 1)
    (hΔ₂ : Module.finrank (FiniteCompletion E p₂) Δ₂ = n ^ 2)
    (hirr₂ : ∀ j, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E GLₙ centralSplitTorusCharacter hG) (P₂ j))
    (hcusp₂ : ∀ j, P₂ j ≤ RestrictionSplitCentre.canonicalFullAEL2CuspidalSubmodule E GLₙ
      centralSplitTorusCharacter parabolicDynamic hG)
    (hsmo : ∀ (U : ∀ v : Langlands.Global.FinitePlace E,
          OpenSubgroup (PlaceGroupPoints E GLₙ (.inr v)))
        (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E GLₙ (.inr v)))),
        (∀ v, (U v).toSubgroup = glIntegralSubgroup E n v) →
        ∀ (μp : ∀ v : Langlands.Global.FinitePlace E,
            Measure (PlaceGroupPoints E GLₙ (.inr v))) [∀ v, (μp v).IsHaarMeasure]
          (j k : J) (T : Finset (Langlands.Global.FinitePlace E)),
          (∀ p ∉ T, ∃ χ : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ,
            (∃ x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup,
              ((x : smoothVectors (summandLocalAction hG p)) :
                Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P₂ j ∧ x ≠ 0) ∧
            (∃ x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup,
              ((x : smoothVectors (summandLocalAction hG p)) :
                Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P₂ k ∧ x ≠ 0) ∧
            ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
              (x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup),
              (((x : smoothVectors (summandLocalAction hG p)) :
                  Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P₂ j ∨
                ((x : smoothVectors (summandLocalAction hG p)) :
                  Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P₂ k) →
              Hecke.cornerAction (μp p) (smoothPart (summandLocalAction hG p))
                (isSmooth_smoothPart (summandLocalAction hG p)) (U p) (hU p) h x = χ h • x) →
          j = k)
    [Fintype (twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀)]
    [Fintype (twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀)]
    [Subsingleton (twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀)]
    [Fintype (twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₁)]
    [Fintype (twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₁)]
    [Subsingleton (twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₁)]
    (hHecke : ∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
      (D₁ i₁.1).heckeCharacter x (i₁.2 x x.2) = (D₁ i₀.1).heckeCharacter x (i₀.2 x x.2))
    {V₀ W₀ V₁ W₁ : Type} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
    (ρ₀ : Representation ℂ (GeneralLinear n (FiniteCompletion E p₁)) V₀)
    (τ₀ : Representation ℂ Δ₁ˣ W₀)
    (ρ₁ : Representation ℂ (GeneralLinear n (FiniteCompletion E p₁)) V₁)
    (τ₁ : Representation ℂ Δ₁ˣ W₁)
    (hbase₀ : Nonempty (Representation.Equiv (((D₁ i₀.1).ρ p₁).comp
      (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom) τ₀))
    (hbase₁ : Nonempty (Representation.Equiv (((D₁ i₁.1).ρ p₁).comp
      (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom) τ₁)) :
    letI : ValuativeRel (FiniteCompletion E p₁) := (CompletionPadic.topologicalData p₁).valuativeRel
    letI : ValuativeRel (FiniteCompletion E p₂) := (CompletionPadic.topologicalData p₂).valuativeRel
    haveI : IsNonarchimedeanLocalField (FiniteCompletion E p₁) :=
      (CompletionPadic.topologicalData p₁).localField
    haveI : IsNonarchimedeanLocalField (FiniteCompletion E p₂) :=
      (CompletionPadic.topologicalData p₂).localField
    haveI : CharZero (FiniteCompletion E p₁) := Algebra.charZero_of_charZero E _
    haveI : CharZero (FiniteCompletion E p₂) := Algebra.charZero_of_charZero E _
    IsJacquetLanglandsPair (FiniteCompletion E p₁) Δ₁ n ρ₀ τ₀ → IsSquareIntegrable ρ₀ →
    GeneralLinear.IsSupercuspidal ρ₀ →
    IsJacquetLanglandsPair (FiniteCompletion E p₁) Δ₁ n ρ₁ τ₁ → IsSquareIntegrable ρ₁ →
    GeneralLinear.IsSupercuspidal ρ₁ →
    i₁.1 = i₀.1 := by
  classical
  intro hρτ₀ hsq₀ hsc₀ hρτ₁ hsq₁ hsc₁
  let : ValuativeRel (FiniteCompletion E p₁) := (CompletionPadic.topologicalData p₁).valuativeRel
  have : IsNonarchimedeanLocalField (FiniteCompletion E p₁) :=
    (CompletionPadic.topologicalData p₁).localField
  have : CharZero (FiniteCompletion E p₁) := Algebra.charZero_of_charZero E _
  have := JacquetLanglands.generalLinear_t2Space (FiniteCompletion E p₁) n
  have := JacquetLanglands.generalLinear_locallyCompactSpace (FiniteCompletion E p₁) n
  have := JacquetLanglands.generalLinear_totallyDisconnectedSpace (FiniteCompletion E p₁) n
  have C₀ := rangeTwoPlaceCount (hU's := hU's) hNM hJL hgen harch htc hPD hp Δ₁ t₁ Δ₂ t₂ μ₁ hμ₁
    μ₂ hμ₂ μ'₁ hμ'₁ μ'₂ hμ'₂ sInf c hc hbox hGT P₂ hexp₂ P₁ hexp₁ μinf₂ μinf₁ hμinf D₁ D₂ hp₁ hp₂
    i₀ r hnr hΔ₂ hirr₂ hcusp₂ ρ₀ τ₀ hbase₀ hρτ₀ hsq₀ hsc₀
  have C₁ := rangeTwoPlaceCount (hU's := hU's) hNM hJL hgen harch htc hPD hp Δ₁ t₁ Δ₂ t₂ μ₁ hμ₁
    μ₂ hμ₂ μ'₁ hμ'₁ μ'₂ hμ'₂ sInf c hc hbox hGT P₂ hexp₂ P₁ hexp₁ μinf₂ μinf₁ hμinf D₁ D₂ hp₁ hp₂
    i₁ r hnr hΔ₂ hirr₂ hcusp₂ ρ₁ τ₁ hbase₁ hρτ₁ hsq₁ hsc₁
  have hU₀ := C₀.1
  refine C₀.2.elim fun j₀ hj₀ => C₁.2.elim fun j₁ hj₁ => ?_
  clear C₀ C₁
  obtain ⟨⟨a₀, ha₀⟩, hχ₀, harch₀⟩ := j₀
  obtain ⟨⟨a₁, ha₁⟩, hχ₁, harch₁⟩ := j₁
  obtain ⟨hlab₀, ⟨eρ₀⟩, -⟩ := hj₀
  obtain ⟨hlab₁, ⟨eρ₁⟩, -⟩ := hj₁
  -- the two split summands coincide
  have hjj : a₁ = a₀ := eq_of_heckeCharacter_eq P₂ hsmo (fun _ => rfl) D₂ T₀ a₁ a₀ ha₁ ha₀
    fun p hp => (hχ₁ ⟨p, hp⟩).trans ((congrArg
      (fun χ => AlgHom.comp χ (twoPlacePullback U' hU' ν₁ ν₂ s hU's hp₁ hp₂ ⟨p, hp⟩))
        (hHecke ⟨p, hp⟩)).trans (hχ₀ ⟨p, hp⟩).symm)
  subst hjj
  -- the components at the first place
  have hpair : IsJacquetLanglandsPair (FiniteCompletion E p₁) Δ₁ n ρ₀ τ₁ :=
    IsJacquetLanglandsPair.of_equiv (eρ₁.symm.trans eρ₀) (Representation.Equiv.refl τ₁) hρτ₁
  have hτ : Nonempty (Representation.Equiv τ₁ τ₀) := by
    let A₀ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear n (FiniteCompletion E p₁)) :=
      SmoothRep.of ρ₀ hρτ₀.isAdmissible.1
    let B₀ : SmoothRep.{0, 0, 0} ℂ Δ₁ˣ := SmoothRep.of τ₀ hρτ₀.isAdmissible_right.1
    let B₁ : SmoothRep.{0, 0, 0} ℂ Δ₁ˣ := SmoothRep.of τ₁ hρτ₁.isAdmissible_right.1
    obtain ⟨e⟩ := (hJL (FiniteCompletion E p₁) Δ₁ n hρτ₀.finrank_eq).1.2.2.1 A₀ B₁ B₀ hpair hρτ₀
    exact ⟨SmoothRep.equivOfIso e⟩
  obtain ⟨eτ⟩ := hτ
  -- the archimedean components
  have harch₁₀ := ArchimedeanUnitary.UnitarilyEquivalent.of_common harch₁ harch₀
  -- the characters at the isolation places
  have hlab : ∀ p ∈ (Finset.univ : Finset (isolationPlaces T₀ p₁ p₂ p₁)),
      divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
          (ne_right_of_mem_isolationPlaces p.2) ((D₁ i₁.1).ρ p.1) ((D₁ i₁.1).admissible p.1) =
        divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
          (ne_right_of_mem_isolationPlaces p.2) ((D₁ i₀.1).ρ p.1)
          ((D₁ i₀.1).admissible p.1) :=
    fun p hp => (hlab₁ p hp).symm.trans (hlab₀ p hp)
  -- the summand `i₁` in the division fibre of `i₀`
  let k : twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀ :=
    ⟨i₁, fun x => congrArg
      (fun χ => AlgHom.comp χ (twoPlacePullback U' hU' ν₁ ν₂ s hU's hp₁ hp₂ x)) (hHecke x),
      harch₁₀⟩
  obtain ⟨eb₁⟩ := hbase₁
  exact hU₀ k hlab ⟨eb₁.trans eτ⟩

end Langlands.TraceFormula
