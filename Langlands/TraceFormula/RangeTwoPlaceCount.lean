import Langlands.TraceFormula.RangeTwoPlaceGlobalIdentity
import Langlands.TraceFormula.TwoPlaceOutput
import Langlands.JacquetLanglands.RangeTwoPlaceLocalCount
import Langlands.Global.CompletionPadic

/-!
# Counting the division summands of a supercuspidal type at the first division place

The identity of `rangeTwoPlaceGlobalIdentity`, transported to the local models of the two
division places and fed into `rangeTwoPlaceLocalCount`: in the division fibre of a base summand
whose component at the first place is the Jacquet–Langlands partner of a square-integrable
supercuspidal representation, the base summand is the only member with that component (and the
same characters at the isolation places), and the split fibre contains a summand whose
components at the two places are the supercuspidal representation and a square-integrable
partner of the base summand's second component. See the paired Markdown.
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

local instance rangeTwoPlaceCountIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance rangeTwoPlaceCountSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance rangeTwoPlaceCountMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance rangeTwoPlaceCountBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

/-- The Borel σ-algebra on `GL_n(F ⊗ ℝ)`. -/
local instance rangeTwoPlaceCountInfiniteMeasurable (F : Type) [Field F] [NumberField F] (n : ℕ) :
    MeasurableSpace (InfiniteAdelicGL F n) :=
  borel _

local instance rangeTwoPlaceCountInfiniteBorel (F : Type) [Field F] [NumberField F] (n : ℕ) :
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

/-- A sum over the subtype of a predicate is the sum over the filter of the predicate. -/
theorem sum_subtype_eq_sum_filter_of_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (g : {x // p x} → ℂ) (f : α → ℂ) (hfg : ∀ x : {x // p x}, g x = f x.1) :
    ∑ x, g x = ∑ x ∈ Finset.univ.filter p, f x :=
  (Finset.sum_congr rfl fun x _ => hfg x).trans
    (Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f).symm

set_option maxHeartbeats 12800000 in
open Classical in
/-- **The count at the two division places.** In the setting of `rangeTwoPlaceGlobalIdentity`
with `n = r + 1`, finite division fibre and split fibre with at most one element, irreducible
cuspidal split summands, and a base summand `i₀` whose component at `p₁` is, through the chart,
the Jacquet–Langlands partner `τ` of a square-integrable supercuspidal `ρ`: every member of the
division fibre with the characters of `i₀` at the isolation places and component `τ` at `p₁` is
`i₀`, and some member `j` of the split fibre with those characters has component `ρ` at `p₁` and
a square-integrable component at `p₂` whose Jacquet–Langlands partner is the component of `i₀`
at `p₂`. Assumes `SupercuspidalCoefficientDivisionMatchingTraceStatement`, the local
correspondence and the local genericity of cuspidal summands. -/
theorem rangeTwoPlaceCount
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
    (r : ℕ) (hnr : n = r + 1)
    (hΔ₂ : Module.finrank (FiniteCompletion E p₂) Δ₂ = n ^ 2)
    (hirr₂ : ∀ j, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E GLₙ centralSplitTorusCharacter hG) (P₂ j))
    (hcusp₂ : ∀ j, P₂ j ≤ RestrictionSplitCentre.canonicalFullAEL2CuspidalSubmodule E GLₙ
      centralSplitTorusCharacter parabolicDynamic hG)
    [Fintype (twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀)]
    [Fintype (twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀)]
    [Subsingleton (twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀)]
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear n (FiniteCompletion E p₁)) V)
    (τ : Representation ℂ Δ₁ˣ W)
    (hbase : Nonempty (Representation.Equiv (((D₁ i₀.1).ρ p₁).comp
      (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom) τ)) :
    letI : ValuativeRel (FiniteCompletion E p₁) := (CompletionPadic.topologicalData p₁).valuativeRel
    letI : ValuativeRel (FiniteCompletion E p₂) := (CompletionPadic.topologicalData p₂).valuativeRel
    haveI : IsNonarchimedeanLocalField (FiniteCompletion E p₁) :=
      (CompletionPadic.topologicalData p₁).localField
    haveI : IsNonarchimedeanLocalField (FiniteCompletion E p₂) :=
      (CompletionPadic.topologicalData p₂).localField
    haveI : CharZero (FiniteCompletion E p₁) := Algebra.charZero_of_charZero E _
    haveI : CharZero (FiniteCompletion E p₂) := Algebra.charZero_of_charZero E _
    IsJacquetLanglandsPair (FiniteCompletion E p₁) Δ₁ n ρ τ → IsSquareIntegrable ρ →
    GeneralLinear.IsSupercuspidal ρ →
    (∀ k : twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀,
      (∀ p ∈ (Finset.univ : Finset (isolationPlaces T₀ p₁ p₂ p₁)),
        divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
            (ne_right_of_mem_isolationPlaces p.2) ((D₁ k.1.1).ρ p.1)
            ((D₁ k.1.1).admissible p.1) =
          divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
            (ne_right_of_mem_isolationPlaces p.2) ((D₁ i₀.1).ρ p.1)
            ((D₁ i₀.1).admissible p.1)) →
      Nonempty (Representation.Equiv (((D₁ k.1.1).ρ p₁).comp
        (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom) τ) →
      k.1.1 = i₀.1) ∧
    ∃ j : twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀,
      (∀ p ∈ (Finset.univ : Finset (isolationPlaces T₀ p₁ p₂ p₁)),
        Character.distribution (splitLocalHaar E n p.1) ((D₂ j.1.1).ρ p.1)
            ((D₂ j.1.1).admissible p.1) =
          divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
            (ne_right_of_mem_isolationPlaces p.2) ((D₁ i₀.1).ρ p.1)
            ((D₁ i₀.1).admissible p.1)) ∧
      Nonempty (Representation.Equiv (((D₂ j.1.1).ρ p₁).comp
        (splitLocalChart E n p₁).symm.toMonoidHom) ρ) ∧
      IsSquareIntegrable (((D₂ j.1.1).ρ p₂).comp (splitLocalChart E n p₂).symm.toMonoidHom) ∧
      ∃ B : SmoothRep.{0, 0, 0} ℂ Δ₂ˣ,
        IsJacquetLanglandsPair (FiniteCompletion E p₂) Δ₂ n
          (((D₂ j.1.1).ρ p₂).comp (splitLocalChart E n p₂).symm.toMonoidHom) B.representation ∧
        Nonempty (Representation.Equiv (((D₁ i₀.1).ρ p₂).comp
          (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).symm.toMonoidHom)
            B.representation) := by
  classical
  intro hρτ hsq hsc
  subst hnr
  let : ValuativeRel (FiniteCompletion E p₁) := (CompletionPadic.topologicalData p₁).valuativeRel
  let : ValuativeRel (FiniteCompletion E p₂) := (CompletionPadic.topologicalData p₂).valuativeRel
  have : IsNonarchimedeanLocalField (FiniteCompletion E p₁) :=
    (CompletionPadic.topologicalData p₁).localField
  have : IsNonarchimedeanLocalField (FiniteCompletion E p₂) :=
    (CompletionPadic.topologicalData p₂).localField
  have : CharZero (FiniteCompletion E p₁) := Algebra.charZero_of_charZero E _
  have : CharZero (FiniteCompletion E p₂) := Algebra.charZero_of_charZero E _
  have e₁ : ‹MeasurableSpace Δ₁ˣ› = borel Δ₁ˣ := BorelSpace.measurable_eq
  have e₂ : ‹MeasurableSpace Δ₂ˣ› = borel Δ₂ˣ := BorelSpace.measurable_eq
  subst e₁ e₂
  let : MeasurableSpace Δ₁ˣ := borel _
  let : MeasurableSpace Δ₂ˣ := borel _
  have := JacquetLanglands.generalLinear_t2Space (FiniteCompletion E p₁) (r + 1)
  have := JacquetLanglands.generalLinear_locallyCompactSpace (FiniteCompletion E p₁) (r + 1)
  have := JacquetLanglands.generalLinear_totallyDisconnectedSpace (FiniteCompletion E p₁) (r + 1)
  have := JacquetLanglands.generalLinear_t2Space (FiniteCompletion E p₂) (r + 1)
  have := JacquetLanglands.generalLinear_locallyCompactSpace (FiniteCompletion E p₂) (r + 1)
  have := JacquetLanglands.generalLinear_totallyDisconnectedSpace (FiniteCompletion E p₂) (r + 1)
  have := JacquetLanglands.units_isTopologicalGroup (FiniteCompletion E p₁) Δ₁
  have := JacquetLanglands.units_t2Space (FiniteCompletion E p₁) Δ₁
  have := JacquetLanglands.units_locallyCompactSpace (FiniteCompletion E p₁) Δ₁
  have := JacquetLanglands.units_totallyDisconnectedSpace (FiniteCompletion E p₁) Δ₁
  have := JacquetLanglands.units_isTopologicalGroup (FiniteCompletion E p₂) Δ₂
  have := JacquetLanglands.units_t2Space (FiniteCompletion E p₂) Δ₂
  have := JacquetLanglands.units_locallyCompactSpace (FiniteCompletion E p₂) Δ₂
  have := JacquetLanglands.units_totallyDisconnectedSpace (FiniteCompletion E p₂) Δ₂
  have ψ₂ := (Langlands.HarmonicAnalysis.nonempty_unitaryAdditiveCharacter
    (FiniteCompletion E p₂)).some
  -- the families of local components, through the charts
  let DF := twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀
  let GF := twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀
  let PD : DF → Prop := fun k => ∀ p ∈ (Finset.univ : Finset (isolationPlaces T₀ p₁ p₂ p₁)),
    divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
        (ne_right_of_mem_isolationPlaces p.2) ((D₁ k.1.1).ρ p.1) ((D₁ k.1.1).admissible p.1) =
      divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
        (ne_right_of_mem_isolationPlaces p.2) ((D₁ i₀.1).ρ p.1) ((D₁ i₀.1).admissible p.1)
  let PG : GF → Prop := fun k => ∀ p ∈ (Finset.univ : Finset (isolationPlaces T₀ p₁ p₂ p₁)),
    Character.distribution (splitLocalHaar E (r + 1) p.1) ((D₂ k.1.1).ρ p.1)
        ((D₂ k.1.1).admissible p.1) =
      divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
        (ne_right_of_mem_isolationPlaces p.2) ((D₁ i₀.1).ρ p.1) ((D₁ i₀.1).admissible p.1)
  let σ₁ : {k : DF // PD k} → SmoothRep.{0, 0, 0} ℂ Δ₁ˣ := fun k =>
    SmoothRep.of (((D₁ k.1.1.1).ρ p₁).comp
      (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv _ _ ((D₁ k.1.1.1).admissible p₁)).1
  let σ₂ : {k : DF // PD k} → SmoothRep.{0, 0, 0} ℂ Δ₂ˣ := fun k =>
    SmoothRep.of (((D₁ k.1.1.1).ρ p₂).comp
      (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv _ _ ((D₁ k.1.1.1).admissible p₂)).1
  let π₁ : {j : GF // PG j} → SmoothRep.{0, 0, 0} ℂ
      (GeneralLinear (r + 1) (FiniteCompletion E p₁)) := fun j =>
    SmoothRep.of (((D₂ j.1.1.1).ρ p₁).comp (splitLocalChart E (r + 1) p₁).symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv _ _ ((D₂ j.1.1.1).admissible p₁)).1
  let π₂ : {j : GF // PG j} → SmoothRep.{0, 0, 0} ℂ
      (GeneralLinear (r + 1) (FiniteCompletion E p₂)) := fun j =>
    SmoothRep.of (((D₂ j.1.1.1).ρ p₂).comp (splitLocalChart E (r + 1) p₂).symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv _ _ ((D₂ j.1.1.1).admissible p₂)).1
  have hσ₁ : ∀ k, IsAdmissible (σ₁ k).representation := fun k =>
    isAdmissible_comp_continuousMulEquiv _ _ ((D₁ k.1.1.1).admissible p₁)
  have hσ₂ : ∀ k, IsAdmissible (σ₂ k).representation := fun k =>
    isAdmissible_comp_continuousMulEquiv _ _ ((D₁ k.1.1.1).admissible p₂)
  have hπ₁ : ∀ j, IsAdmissible (π₁ j).representation := fun j =>
    isAdmissible_comp_continuousMulEquiv _ _ ((D₂ j.1.1.1).admissible p₁)
  have hπ₂ : ∀ j, Whittaker.IsGeneric ψ₂ r (π₂ j).representation := fun j =>
    SummandFactorization.isGeneric_local hgen (hirr₂ j.1.1.1) (hcusp₂ j.1.1.1) (D₂ j.1.1.1) p₂ ψ₂
  have ω₂ : ∀ j, UnitaryCentralCharacter (π₂ j).representation := fun j =>
    (SummandFactorization.nonempty_unitaryCentralCharacter_local (D₂ j.1.1.1) p₂).some
  -- the identity in the local models
  have H : ∀ (f₁ : SchwartzBruhat (GeneralLinear (r + 1) (FiniteCompletion E p₁)))
      (f₁' : SchwartzBruhat Δ₁ˣ) (f₂ : SchwartzBruhat (GeneralLinear (r + 1)
        (FiniteCompletion E p₂))) (f₂' : SchwartzBruhat Δ₂ˣ),
      HasVanishingConstantTerms (f₁ : GeneralLinear (r + 1) (FiniteCompletion E p₁) → ℂ) →
      AreMatching μ₁ μ'₁ (f₁ : GeneralLinear (r + 1) (FiniteCompletion E p₁) → ℂ)
        (f₁' : Δ₁ˣ → ℂ) →
      IsEllipticSupported (f₂ : GeneralLinear (r + 1) (FiniteCompletion E p₂) → ℂ) →
      IsDivisionRegularSupported (FiniteCompletion E p₂) Δ₂ (f₂' : Δ₂ˣ → ℂ) →
      AreMatching μ₂ μ'₂ (f₂ : GeneralLinear (r + 1) (FiniteCompletion E p₂) → ℂ)
        (f₂' : Δ₂ˣ → ℂ) →
      ∑ k, Character.distribution μ'₁ (σ₁ k).representation (hσ₁ k) f₁' *
          Character.distribution μ'₂ (σ₂ k).representation (hσ₂ k) f₂' =
        ∑ j, Character.distribution μ₁ (π₁ j).representation (hπ₁ j) f₁ *
          Character.distribution μ₂ (π₂ j).representation (hπ₂ j).2.1 f₂ := by
    intro f₁ f₁' f₂ f₂' hc₁ hm₁ he₂ hr₂ hm₂
    have h := rangeTwoPlaceGlobalIdentity (hU's := hU's) harch htc hPD hp Δ₁ t₁ Δ₂ t₂ μ₁ hμ₁ μ₂
      hμ₂ μ'₁ hμ'₁ μ'₂ hμ'₂ sInf c hc hbox hGT P₂ hexp₂ P₁ hexp₁ μinf₂ μinf₁ hμinf D₁ D₂ hp₁ hp₂
      i₀ f₁ f₂ f₁' f₂' hc₁ he₂ hr₂ hm₁ hm₂
    refine (sum_subtype_eq_sum_filter_of_eq PD _ _ fun k => ?_).trans
      (h.trans (sum_subtype_eq_sum_filter_of_eq PG _ _ fun j => ?_).symm)
    · exact (congrArg₂ (· * ·)
        (distribution_pullback_comp_symm (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁)
          (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁) μ'₁
          ⟨(map_continuous _).measurable,
            (congrArg (Measure.map (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁))
              (divisionLocalHaar_left U' hU' ν₁ ν₂ hp)).trans hμ'₁.symm⟩
          ((D₁ k.1.1.1).ρ p₁) ((D₁ k.1.1.1).admissible p₁) f₁')
        (distribution_pullback_comp_symm (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂)
          (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂) μ'₂
          ⟨(map_continuous _).measurable,
            (congrArg (Measure.map (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂))
              (divisionLocalHaar_right U' hU' ν₁ ν₂)).trans hμ'₂.symm⟩
          ((D₁ k.1.1.1).ρ p₂) ((D₁ k.1.1.1).admissible p₂) f₂')).symm
    · exact (congrArg₂ (· * ·)
        (distribution_pullback_comp_symm (splitLocalChart E (r + 1) p₁)
          (splitLocalHaar E (r + 1) p₁) μ₁ ⟨(map_continuous _).measurable, hμ₁.symm⟩
          ((D₂ j.1.1.1).ρ p₁) ((D₂ j.1.1.1).admissible p₁) f₁)
        (distribution_pullback_comp_symm (splitLocalChart E (r + 1) p₂)
          (splitLocalHaar E (r + 1) p₂) μ₂ ⟨(map_continuous _).measurable, hμ₂.symm⟩
          ((D₂ j.1.1.1).ρ p₂) ((D₂ j.1.1.1).admissible p₂) f₂)).symm
  -- the base point of the division family
  let k₀ : {k : DF // PD k} :=
    ⟨⟨i₀, fun _ => rfl, (D₁ i₀.1).unitarilyEquivalent_archimedeanTransport_refl _⟩,
      fun _ _ => rfl⟩
  obtain ⟨hone, j, B, ⟨eρ⟩, hsq₂, hpair, hB⟩ := rangeTwoPlaceLocalCount hNM hJL hΔ₂ σ₁ σ₂ hσ₁
    (fun k => (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr ((D₁ k.1.1.1).irreducible p₁))
    hσ₂
    (fun k => (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr ((D₁ k.1.1.1).irreducible p₂))
    π₁ hπ₁
    (fun j => (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr ((D₂ j.1.1.1).irreducible p₁))
    π₂ ψ₂ hπ₂ ω₂ ρ τ hρτ hsq hsc k₀ hbase μ₁ μ'₁ μ₂ μ'₂ H
  refine ⟨fun k hk hkτ => ?_, j.1, j.2, ⟨eρ⟩, hsq₂, B, hpair, hB⟩
  have := hone ⟨k, hk⟩ hkτ
  exact congrArg (fun x : {k : DF // PD k} => x.1.1.1) this

end Langlands.TraceFormula
