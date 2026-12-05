import Langlands.TraceFormula.SupercuspidalSummandUniqueness
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalLocalData
import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement
import Langlands.TraceFormula.CompactQuotientSummandExpansion

/-!
# Two closed irreducible summands of the supercuspidal division class

In the setting of `eq_of_supercuspidal_summand`, two closed irreducible subrepresentations of the
canonical quotient `L²` of the unit group of `A` whose components at the first division place are
local Jacquet–Langlands partners of supercuspidal representations, and which have a common
irreducible constituent at all but finitely many finite places, are equal
(`eq_of_isSupercuspidalDivisionSummand`). Each projects injectively onto some member of the
Hilbert sum; by `eq_of_supercuspidal_summand` all such members are one member, and both
subrepresentations are equal to it. See the paired Markdown.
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

local instance subrepresentationRigidityIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance subrepresentationRigiditySmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance subrepresentationRigidityMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance subrepresentationRigidityBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

/-- The Borel σ-algebra on `GL_n(F ⊗ ℝ)`. -/
local instance subrepresentationRigidityInfiniteMeasurable (F : Type) [Field F] [NumberField F] (n : ℕ) :
    MeasurableSpace (InfiniteAdelicGL F n) :=
  borel _

local instance subrepresentationRigidityInfiniteBorel (F : Type) [Field F] [NumberField F] (n : ℕ) :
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
/-- The clauses of `exists_compactQuotientSummandExpansion` used here (all but the injectivity of
the family), stated with the instances of this module. -/
theorem compactQuotientSummandExpansion_unfold (hD : IsConnectedReductive Gₐ)
    (hX : CompactSpace (RestrictionSplitCentre.CanonicalQuotient E Gₐ)) :
    ∃ (I : Type) (P₁ : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ)))
      (_ : ∀ i, CompleteSpace (P₁ i)),
      (∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
        (RestrictionSplitCentre.canonicalL2RightAction E Gₐ centralSplitTorusCharacter hD) (P₁ i)) ∧
      (IsHilbertSum ℂ (fun i => P₁ i) (fun i => (P₁ i).subtypeₗᵢ)) ∧
      (∀ B : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ) →L[ℂ]
          Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ),
        IsTraceClass B →
        (∀ i, IsTraceClass (E := (P₁ i : Submodule ℂ _))
          ((P₁ i).orthogonalProjectionOnto ∘L B ∘L (P₁ i).subtypeL)) ∧
        HasSum (fun i => operatorTrace (E := (P₁ i : Submodule ℂ _))
            ((P₁ i).orthogonalProjectionOnto ∘L B ∘L (P₁ i).subtypeL))
          (operatorTrace B)) := by
  obtain ⟨I, P, hc, -, hirr, hsum, hexp⟩ := exists_compactQuotientSummandExpansion hD hX
  exact ⟨I, P, hc, hirr, hsum, hexp⟩

set_option maxHeartbeats 12800000 in
/-- `GeneralLinearCuspidalTestSpectralExpansionStatement`, restated with the instances of this
module. -/
theorem generalLinearCuspidalTestSpectralExpansion_unfold
    (hsplit : GeneralLinearCuspidalTestSpectralExpansionStatement) (hG : IsConnectedReductive GLₙ)
    [∀ v : Langlands.Global.FinitePlace E,
      TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))] :
    ∃ (J : Type) (P₂ : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)))
      (_ : ∀ j, CompleteSpace (P₂ j)),
      (∀ j, Langlands.Analysis.IsIrreducibleSubrepresentation
        (RestrictionSplitCentre.canonicalL2RightAction E GLₙ centralSplitTorusCharacter hG) (P₂ j)) ∧
      (∀ j, P₂ j ≤ RestrictionSplitCentre.canonicalFullAEL2CuspidalSubmodule E GLₙ
        centralSplitTorusCharacter parabolicDynamic hG) ∧
      (∀ (f : AdelicGroupPoints E GLₙ → ℂ), IsAdelicTestFunction E GLₙ f →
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
            (operatorTrace (canonicalIntegratedAction E GLₙ hG f hf))) ∧
      (∀ (U : ∀ v : Langlands.Global.FinitePlace E,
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
            j = k) := by
  obtain ⟨J, P, hc, hirr, hcusp, hexp, hsmo⟩ := hsplit E n hG
  exact ⟨J, P, hc, hirr, hcusp, hexp, hsmo⟩

set_option maxHeartbeats 12800000 in
/-- The conclusion of `DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement`, restated
with the instances of this module, in the form taken by `eq_of_isSupercuspidalDivisionSummand`. -/
theorem rangeNormalizedTraceComparison_unfold
    (hNC : DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement)
    (E : Type) [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A]
    [FiniteDimensional E A] [Algebra.IsCentral E A] (n : ℕ) (hrank : Module.finrank E A = n ^ 2)
    (hPD : ParabolicDynamicStatement.{0}) (hD : IsConnectedReductive Gₐ)
    (hG : IsConnectedReductive GLₙ) (p₁ p₂ : Langlands.Global.FinitePlace E) (hp : p₁ ≠ p₂)
    (Δ₁ : Type) [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
    [FiniteDimensional (FiniteCompletion E p₁) Δ₁]
    [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁]
    [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion E p₁) Δ₁]
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    (Δ₂ : Type) [DivisionRing Δ₂] [Algebra (FiniteCompletion E p₂) Δ₂]
    [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
    [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
    [TopologicalSpace Δ₂] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂) :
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
            canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter hPD hG := by
  intro μ₁ _ μ'₁ _ μ₂ _ μ'₂ _ hsp hsI
  obtain ⟨s, sInf, U', c, hc, hunif, hev, hU', hU's, hbox, hGT'⟩ :=
    hNC E A n hrank hPD hD hG p₁ p₂ hp Δ₁ t₁ Δ₂ t₂ μ₁ μ'₁ μ₂ μ'₂ hsp hsI
  exact ⟨s, sInf, U', c, hc, hunif, hev, hU', hU's, hbox, hGT'⟩

include hU's in
set_option maxHeartbeats 12800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Two summands of the supercuspidal division class.** In the setting of
`eq_of_supercuspidal_summand`, two closed irreducible subrepresentations `T`, `T'` of the
canonical quotient `L²` of the unit group of `A` whose components at `p₁` are local
Jacquet–Langlands partners of supercuspidal representations (`IsSupercuspidalDivisionSummand`),
and which have a common irreducible constituent at every finite place outside a finite set, are
equal. -/
theorem eq_of_isSupercuspidalDivisionSummand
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
    (hL : Langlands.Automorphic.DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement)
    (hcentral : Algebra.IsCentral E A) (hrank : Module.finrank E A = n ^ 2)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hdiv₁ : ∀ a : FiniteCompletion E p₁ ⊗[E] A, a ≠ 0 → IsUnit a)
    (hdiv₂ : ∀ a : FiniteCompletion E p₂ ⊗[E] A, a ≠ 0 → IsUnit a)
    (hirr₁ : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E Gₐ centralSplitTorusCharacter hD) (P₁ i))
    (hsum₁ : IsHilbertSum ℂ (fun i => P₁ i) (fun i => (P₁ i).subtypeₗᵢ))
    (hCST : CentralSplitTorusCharacterStatement.{0})
    (T T' : Subrepresentation (canonicalL2RightAction E
      (Langlands.Shimura.HarrisClozel.divisionGroup (E := E) (A := A)) hCST hD))
    (hT : Langlands.Shimura.HarrisClozel.IsClosedIrreducible T)
    (hTsc : Langlands.Shimura.HarrisClozel.IsSupercuspidalDivisionSummand A r p₁ T)
    (hT' : Langlands.Shimura.HarrisClozel.IsClosedIrreducible T')
    (hT'sc : Langlands.Shimura.HarrisClozel.IsSupercuspidalDivisionSummand A r p₁ T')
    (bad : Finset (Langlands.Global.FinitePlace E))
    (hbad : ∀ p ∉ bad, ∃ (Z : ModuleCat.{0} ℂ)
      (ζ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr p)) Z),
      Langlands.Shimura.HarrisClozel.IsFiniteConstituent T.toRepresentation p Z ζ ∧
        Langlands.Shimura.HarrisClozel.IsFiniteConstituent T'.toRepresentation p Z ζ) :
    T = T' := by
  classical
  subst hnr
  let : ValuativeRel (FiniteCompletion E p₁) := (CompletionPadic.topologicalData p₁).valuativeRel
  have : IsNonarchimedeanLocalField (FiniteCompletion E p₁) :=
    (CompletionPadic.topologicalData p₁).localField
  have : CharZero (FiniteCompletion E p₁) := Algebra.charZero_of_charZero E _
  have hinv₁ : ∀ i g x, x ∈ P₁ i → canonicalL2RightAction E Gₐ centralSplitTorusCharacter hD
      g x ∈ P₁ i := fun i g x hx => (hirr₁ i).2.2.1 g x hx
  -- closed irreducible subrepresentations as closed invariant subspaces
  have hsub : ∀ X : Subrepresentation (canonicalL2RightAction E Gₐ centralSplitTorusCharacter hD),
      Langlands.Shimura.HarrisClozel.IsClosedIrreducible X →
      X.toSubmodule ≠ ⊥ ∧ IsClosed (X.toSubmodule : Set (Lp ℂ 2 (canonicalMeasure E Gₐ))) ∧
        (∀ g x, x ∈ X.toSubmodule →
          canonicalL2RightAction E Gₐ centralSplitTorusCharacter hD g x ∈ X.toSubmodule) ∧
        ∀ Q : Submodule ℂ (Lp ℂ 2 (canonicalMeasure E Gₐ)), Q ≤ X.toSubmodule →
          IsClosed (Q : Set (Lp ℂ 2 (canonicalMeasure E Gₐ))) →
          (∀ g x, x ∈ Q → canonicalL2RightAction E Gₐ centralSplitTorusCharacter hD g x ∈ Q) →
            Q = ⊥ ∨ Q = X.toSubmodule := by
    intro X hX
    obtain ⟨h0, hc, hirr⟩ := hX
    exact ⟨h0, hc, fun g x hx => X.apply_mem_toSubmodule g hx,
      fun Q hQ hQc hQinv => hirr ⟨Q, fun g x hx => hQinv g x hx⟩ hQ hQc⟩
  obtain ⟨hT0, hTc, hTinv, hTirr⟩ := hsub T hT
  -- the summand of `T`
  obtain ⟨i₀, hinj₀⟩ := exists_summand_starProjection_injective hD P₁ hsum₁ hinv₁ T.toSubmodule
    hT0 hTc hTinv hTirr
  -- the local data of a member of the class
  have hclass : ∀ X : Subrepresentation (canonicalL2RightAction E Gₐ centralSplitTorusCharacter hD),
      Langlands.Shimura.HarrisClozel.IsSupercuspidalDivisionSummand A r p₁ X →
      (∀ p ∉ bad, ∃ (Z : ModuleCat.{0} ℂ)
          (ζ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr p)) Z),
        Langlands.Shimura.HarrisClozel.IsFiniteConstituent X.toRepresentation p Z ζ ∧
          Langlands.Shimura.HarrisClozel.IsFiniteConstituent T.toRepresentation p Z ζ) →
      ∀ i, (∀ x ∈ X.toSubmodule, (P₁ i).starProjection x = 0 → x = 0) →
      ∃ (V₀ W₀ : ModuleCat.{0} ℂ)
        (ρ₀ : Representation ℂ (GeneralLinear (r + 1) (FiniteCompletion E p₁)) V₀)
        (τ₀ : Representation ℂ Δ₁ˣ W₀),
        IsJacquetLanglandsPair (FiniteCompletion E p₁) Δ₁ (r + 1) ρ₀ τ₀ ∧
          IsSquareIntegrable ρ₀ ∧ GeneralLinear.IsSupercuspidal ρ₀ ∧
          Nonempty (Representation.Equiv (((D₁ i).ρ p₁).comp
            (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom) τ₀) ∧
          ∀ p ∉ bad, Nonempty (Representation.Equiv ((D₁ i).ρ p) ((D₁ i₀).ρ p)) := by
    intro X hXsc hXbad i hi
    obtain ⟨Xm, Ym, ρm, τm, hscm, hcm, hdlm⟩ := hXsc
    have hpair := Langlands.Shimura.HarrisClozel.isJacquetLanglandsPair_of_isDivisionLocalTransfer
      p₁ hdlm Δ₁ t₁
    have hsq : IsSquareIntegrable ρm :=
      hpair.isSquareIntegrable_of_norm_scalar (Nat.succ_pos r) fun a c y hy hay =>
        Langlands.Shimura.HarrisClozel.norm_eq_one_of_isFiniteConstituent hD hcm _ c y hy hay
    obtain ⟨e⟩ := Langlands.Shimura.HarrisClozel.exists_equiv_of_isFiniteConstituent hD P₁ hinv₁ i
      hi (D₁ i) hcm
    refine ⟨Xm, Ym, ρm, τm.comp (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom,
      hpair, hsq, hscm, ⟨Langlands.CuspidalSupport.equivComp e.symm _⟩, fun p hp => ?_⟩
    obtain ⟨Z, ζ, hζX, hζT⟩ := hXbad p hp
    obtain ⟨e₁⟩ := Langlands.Shimura.HarrisClozel.exists_equiv_of_isFiniteConstituent hD P₁ hinv₁ i
      hi (D₁ i) hζX
    obtain ⟨e₀⟩ := Langlands.Shimura.HarrisClozel.exists_equiv_of_isFiniteConstituent hD P₁ hinv₁
      i₀ hinj₀ (D₁ i₀) hζT
    exact ⟨e₁.symm.trans e₀⟩
  -- every summand onto which a member of the class projects injectively is the summand of `T`
  have hbadT : ∀ p ∉ bad, ∃ (Z : ModuleCat.{0} ℂ)
      (ζ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr p)) Z),
      Langlands.Shimura.HarrisClozel.IsFiniteConstituent T.toRepresentation p Z ζ ∧
        Langlands.Shimura.HarrisClozel.IsFiniteConstituent T.toRepresentation p Z ζ :=
    fun p hp => (hbad p hp).elim fun Z h => h.elim fun ζ h' => ⟨Z, ζ, h'.1, h'.1⟩
  have hbadT' : ∀ p ∉ bad, ∃ (Z : ModuleCat.{0} ℂ)
      (ζ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr p)) Z),
      Langlands.Shimura.HarrisClozel.IsFiniteConstituent T'.toRepresentation p Z ζ ∧
        Langlands.Shimura.HarrisClozel.IsFiniteConstituent T.toRepresentation p Z ζ :=
    fun p hp => (hbad p hp).elim fun Z h => h.elim fun ζ h' => ⟨Z, ζ, h'.2, h'.1⟩
  obtain ⟨V₀, W₀, ρ₀, τ₀, hpair₀, hsq₀, hsc₀, hbase₀, -⟩ := hclass T hTsc hbadT i₀ hinj₀
  have hkey : ∀ X : Subrepresentation (canonicalL2RightAction E Gₐ centralSplitTorusCharacter hD),
      Langlands.Shimura.HarrisClozel.IsSupercuspidalDivisionSummand A r p₁ X →
      (∀ p ∉ bad, ∃ (Z : ModuleCat.{0} ℂ)
          (ζ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr p)) Z),
        Langlands.Shimura.HarrisClozel.IsFiniteConstituent X.toRepresentation p Z ζ ∧
          Langlands.Shimura.HarrisClozel.IsFiniteConstituent T.toRepresentation p Z ζ) →
      ∀ i, (∀ x ∈ X.toSubmodule, (P₁ i).starProjection x = 0 → x = 0) → i = i₀ := by
    intro X hXsc hXbad i hi
    obtain ⟨Vx, Wx, ρx, τx, hpairx, hsqx, hscx, hbasex, hisox⟩ := hclass X hXsc hXbad i hi
    exact eq_of_supercuspidal_summand (hU's := hU's) hNM hJL hgen harch htc hPD hp Δ₁ t₁ Δ₂ t₂
      μ₁ hμ₁ μ₂ hμ₂ μ'₁ hμ'₁ μ'₂ hμ'₂ sInf c hc hbox hGT P₂ hexp₂ P₁ hexp₁ μinf₂ μinf₁ hμinf D₁ D₂
      r rfl hΔ₂ hirr₂ hcusp₂ hsmo hL hcentral hrank hdiv hdiv₁ hdiv₂ hirr₁ hsum₁ i₀ i bad hisox
      ρ₀ τ₀ ρx τx hbase₀ hbasex hpair₀ hsq₀ hsc₀ hpairx hsqx hscx
  -- both subrepresentations are the summand of `T`
  have hle : ∀ X : Subrepresentation (canonicalL2RightAction E Gₐ centralSplitTorusCharacter hD),
      Langlands.Shimura.HarrisClozel.IsClosedIrreducible X →
      Langlands.Shimura.HarrisClozel.IsSupercuspidalDivisionSummand A r p₁ X →
      (∀ p ∉ bad, ∃ (Z : ModuleCat.{0} ℂ)
          (ζ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr p)) Z),
        Langlands.Shimura.HarrisClozel.IsFiniteConstituent X.toRepresentation p Z ζ ∧
          Langlands.Shimura.HarrisClozel.IsFiniteConstituent T.toRepresentation p Z ζ) →
      X.toSubmodule = P₁ i₀ := by
    intro X hX hXsc hXbad
    obtain ⟨hX0, hXc, hXinv, hXirr⟩ := hsub X hX
    have hXle : X.toSubmodule ≤ P₁ i₀ := by
      refine Langlands.Shimura.HarrisClozel.le_of_starProjection_eq_zero P₁ hsum₁ X.toSubmodule
        i₀ fun i hi x hx => ?_
      by_contra hne
      exact hi (hkey X hXsc hXbad i
        (Langlands.Shimura.HarrisClozel.starProjection_injective_of_ne_zero hD (P₁ i) (hinv₁ i)
          X.toSubmodule hXc hXinv hXirr hx hne))
    rcases (hirr₁ i₀).2.2.2 X.toSubmodule hXle hXc hXinv with h | h
    · exact absurd h hX0
    · exact h
  exact Subrepresentation.toSubmodule_injective
    ((hle T hT hTsc hbadT).trans (hle T' hT' hT'sc hbadT').symm)

end Langlands.TraceFormula
