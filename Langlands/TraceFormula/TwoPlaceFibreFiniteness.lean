import Langlands.TraceFormula.TwoPlaceOutput
import Langlands.TraceFormula.DivisionComparisonFibre
import Langlands.TraceFormula.SplitFibreSubsingleton

/-!
# Finiteness of the fibres of the two-place comparison

The division fibre of an infinite dimensional base summand is finite, by the finiteness of
Hecke classes, and the split fibre has at most one element, by strong multiplicity one. See the
paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.JacquetLanglands
open Langlands.Global.ArchimedeanGL
open Langlands.Analysis.OperatorIdeals
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.BaseChange (IsEllipticSupported HasVanishingConstantTerms)

namespace Langlands.TraceFormula

local instance twoPlaceFibreFinitenessIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance twoPlaceFibreFinitenessSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance twoPlaceFibreFinitenessMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance twoPlaceFibreFinitenessBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

/-- The Borel σ-algebra on `GL_n(F ⊗ ℝ)`. -/
local instance twoPlaceFibreFinitenessInfiniteMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) :
    MeasurableSpace (InfiniteAdelicGL F n) :=
  borel _

local instance twoPlaceFibreFinitenessInfiniteBorel (F : Type) [Field F] [NumberField F] (n : ℕ) :
    BorelSpace (InfiniteAdelicGL F n) :=
  ⟨rfl⟩

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option backward.isDefEq.respectTransparency false

section Fibres

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ}
  {U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E
    (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) i)}
  {hU' : ∀ p : Langlands.Global.FinitePlace E,
    IsOpen (U' (.inr p) : Set (PlaceGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr p))) ∧
      IsCompact (U' (.inr p) : Set (PlaceGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr p)))}
  {p₁ p₂ : Langlands.Global.FinitePlace E}
  {ν₁ : Measure (PlaceGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
    (.inr p₁))}
  {ν₂ : Measure (PlaceGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
    (.inr p₂))}
  [∀ v, (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ v).IsHaarMeasure]
  {s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
    (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))}
  {hU's : ∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂),
    U' (.inr p) = (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
        (p.adicCompletionIntegers E).toSubring).comap
      ((finiteAlgebraPlaceUnitEquiv E A p).trans
        (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom}
  {T₀ : Finset (Langlands.Global.FinitePlace E)}

set_option maxHeartbeats 12800000 in
/-- **Finiteness of the division fibre.** In the setting of `twoPlaceGlobalIdentity`, with `A`
a central division algebra of dimension `(r + 1)²` over `E` which is a division algebra at `p₁`
and `p₂`, and `P₁` a Hilbert sum of irreducible summands, the division fibre of an infinite
dimensional base summand is finite. -/
theorem finite_twoPlaceDivisionFibre
    (hfin :
      Langlands.Automorphic.DivisionHeckeClass.DivisionAlgebraRelativeHeckeClassFinitenessStatement)
    (hcentral : Algebra.IsCentral E A) (hrank : Module.finrank E A = (r + 1) ^ 2)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hdiv₁ : ∀ a : FiniteCompletion E p₁ ⊗[E] A, a ≠ 0 → IsUnit a)
    (hdiv₂ : ∀ a : FiniteCompletion E p₂ ⊗[E] A, a ≠ 0 → IsUnit a)
    {hD : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))}
    [∀ v : Langlands.Global.FinitePlace E, TotallyDisconnectedSpace (PlaceGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v))]
    {I : Type} (P₁ : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
    [∀ i, CompleteSpace (P₁ i)]
    (hirr₁ : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hD)
      (P₁ i))
    (hsum : IsHilbertSum ℂ (fun i => P₁ i) (fun i => (P₁ i).subtypeₗᵢ))
    {μinf₁ : Measure (InfiniteAdelicGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))} [μinf₁.IsHaarMeasure]
    (D₁ : ∀ i, SummandFactorization hD (divisionCompSubgroup E A U' hU') (fun v => (hU' v).2)
      (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂) μinf₁ (P₁ i))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀)
    (i₀ : {i : I // ∀ p ∉ T₀, Module.finrank ℂ
      (fixedVectors ((D₁ i).ρ p) (divisionCompSubgroup E A U' hU' p).toSubgroup) = 1})
    (hinf : ¬ FiniteDimensional ℂ (P₁ i₀.1)) :
    Finite (twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀) := by
  classical
  refine finite_divisionComparisonFibre (hU₂ := isCompact_splitIntegralSubgroup E (r + 1)) hfin
    hcentral hrank hdiv T₀ ?_
    (fun p hp => s p (fun h => hp (h ▸ hp₁)) (fun h => hp (h ▸ hp₂))) sInf
    (fun p hp => regular_divisionLocalHaar_of_ne U' hU' ν₁ ν₂ (fun h => hp (h ▸ hp₁))
      (fun h => hp (h ▸ hp₂)))
    (fun p hp => hU's p _ _)
    (fun p hp => divisionLocalHaar_comp_of_ne U' hU' ν₁ ν₂ (fun h => hp (h ▸ hp₁))
      (fun h => hp (h ▸ hp₂)))
    P₁ hirr₁ hsum D₁ (twoPlaceLocalEquiv (r + 1) s hp₁ hp₂)
    (measurePreserving_twoPlaceLocalEquiv (r + 1) U' hU' ν₁ ν₂ s hU's hp₁ hp₂)
    (mem_iff_twoPlaceLocalEquiv (r + 1) U' hU' s hU's hp₁ hp₂) i₀ hinf
  intro v _
  by_cases h₁ : v = p₁
  · subst h₁
    exact Or.inl hdiv₁
  by_cases h₂ : v = p₂
  · subst h₂
    exact Or.inl hdiv₂
  exact Or.inr ⟨s v h₁ h₂⟩

set_option maxHeartbeats 12800000 in
/-- **The split fibre has at most one element.** In the setting of `twoPlaceGlobalIdentity`, if
the split summands satisfy the strong multiplicity one clause of
`GeneralLinearCuspidalTestSpectralExpansionStatement`, the split fibre of a base summand has at
most one element. -/
theorem subsingleton_twoPlaceSplitFibre
    {hD : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))}
    {hG : IsConnectedReductive (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
      (CommRingCat.of E))}
    [∀ v : Langlands.Global.FinitePlace E, TotallyDisconnectedSpace (PlaceGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v))]
    [∀ v : Langlands.Global.FinitePlace E, TotallyDisconnectedSpace (PlaceGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr v))]
    {I : Type} {P₁ : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))}
    [∀ i, CompleteSpace (P₁ i)]
    {μinf₁ : Measure (InfiniteAdelicGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))} [μinf₁.IsHaarMeasure]
    (D₁ : ∀ i, SummandFactorization hD (divisionCompSubgroup E A U' hU') (fun v => (hU' v).2)
      (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂) μinf₁ (P₁ i))
    {J : Type} (P₂ : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))))
    [∀ j, CompleteSpace (P₂ j)]
    (hsmo : ∀ (U : ∀ v : Langlands.Global.FinitePlace E,
          OpenSubgroup (PlaceGroupPoints E
            (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr v)))
        (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E
          (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr v)))),
        (∀ v, (U v).toSubgroup = glIntegralSubgroup E (r + 1) v) →
        ∀ (μp : ∀ v : Langlands.Global.FinitePlace E,
            Measure (PlaceGroupPoints E
              (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr v)))
          [∀ v, (μp v).IsHaarMeasure]
          (j k : J) (T : Finset (Langlands.Global.FinitePlace E)),
          (∀ p ∉ T, ∃ χ : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ,
            (∃ x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup,
              ((x : smoothVectors (summandLocalAction hG p)) :
                Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
                  (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))) ∈
                P₂ j ∧ x ≠ 0) ∧
            (∃ x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup,
              ((x : smoothVectors (summandLocalAction hG p)) :
                Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
                  (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))) ∈
                P₂ k ∧ x ≠ 0) ∧
            ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
              (x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup),
              (((x : smoothVectors (summandLocalAction hG p)) :
                  Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
                    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))) ∈
                  P₂ j ∨
                ((x : smoothVectors (summandLocalAction hG p)) :
                  Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
                    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))) ∈
                  P₂ k) →
              Hecke.cornerAction (μp p) (smoothPart (summandLocalAction hG p))
                (isSmooth_smoothPart (summandLocalAction hG p)) (U p) (hU p) h x = χ h • x) →
          j = k)
    {μinf₂ : Measure (InfiniteAdelicGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))}
    [μinf₂.IsHaarMeasure]
    (D₂ : ∀ j, SummandFactorization hG (splitIntegralSubgroup E (r + 1))
      (isCompact_splitIntegralSubgroup E (r + 1)) (splitLocalHaar E (r + 1)) μinf₂ (P₂ j))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀)
    (i₀ : {i : I // ∀ p ∉ T₀, Module.finrank ℂ
      (fixedVectors ((D₁ i).ρ p) (divisionCompSubgroup E A U' hU' p).toSubgroup) = 1}) :
    Subsingleton (twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀) :=
  subsingleton_heckeFibre P₂ hsmo (fun _ => rfl) D₂ T₀
    (fun x => ((D₁ i₀.1).heckeCharacter x (i₀.2 x x.2)).comp
      (twoPlacePullback U' hU' ν₁ ν₂ s hU's hp₁ hp₂ x))
    (fun j => ArchimedeanUnitary.UnitarilyEquivalent
      ((D₂ j.1).archimedeanTransport (GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1)))
      ((D₁ i₀.1).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf)))

end Fibres

end Langlands.TraceFormula
