import Langlands.TraceFormula.TwoPlaceFibreFiniteness
import Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessReduction
import Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassPlaceLevelReduction
import Langlands.Global.CompactQuotientFixedLevelFinitenessProof
import Langlands.Global.CompactQuotientArchimedeanIsotypicProof

/-!
# Finiteness of the division fibres from the place-level statement

The division fibres of `Langlands.TraceFormula.DivisionHeckeClassBridge`,
`Langlands.TraceFormula.DivisionComparisonFibre` and
`Langlands.TraceFormula.TwoPlaceFibreFiniteness` are finite for every base summand, without a
hypothesis on its dimension, assuming `DivisionOutsideComponentsPlaceLevelStatement`. The proofs
are those of `finite_divisionHeckeFibre`, `finite_divisionComparisonFibre` and
`finite_twoPlaceDivisionFibre`, with the finiteness of Hecke classes taken from
`finite_setOf_isInDivisionHeckeClass_of_premises`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.JacquetLanglands

namespace Langlands.TraceFormula

open Langlands.Automorphic.DivisionHeckeClass Langlands.Automorphic.DiscreteHeckeIsolation

section HeckeFibre

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ}

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000

variable {hG' : IsConnectedReductive Gₐ}
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
  {U : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E Gₐ (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E Gₐ (.inr v)))}
  {μp : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E Gₐ (.inr v))}
  [∀ v, (μp v).IsHaarMeasure]
  {μinf : Measure (InfiniteAdelicGroupPoints E Gₐ)} [μinf.IsHaarMeasure]

omit [μinf.IsHaarMeasure] in
/-- **The Hecke fibre of a summand is finite.** The summands of a Hilbert sum family of
irreducible summands of `L²([G'])` with lines of fixed vectors off `T₀`, the Hecke characters off
`T₀` and the archimedean component of a summand `P i₀` form a finite set, assuming
`DivisionOutsideComponentsPlaceLevelStatement`. -/
theorem finite_divisionHeckeFibre_of_placeLevel
    (hL : DivisionOutsideComponentsPlaceLevelStatement)
    (hcentral : Algebra.IsCentral E A) (hrank : Module.finrank E A = (r + 1) ^ 2)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (T₀ : Finset (Langlands.Global.FinitePlace E))
    (hT₀ : ∀ v ∈ T₀, (∀ a : FiniteCompletion E v ⊗[E] A, a ≠ 0 → IsUnit a) ∨
      Nonempty (FiniteCompletion E v ⊗[E] A ≃ₐ[FiniteCompletion E v]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E v)))
    (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ T₀ →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    (hreg : ∀ p ∉ T₀, (μp p).Regular)
    (hUv : ∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ T₀),
      (U p).toSubgroup = (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv (s p hp).toRingEquiv.toMulEquiv)).toMonoidHom)
    (hvol : ∀ p ∉ T₀, μp p (U p : Set (PlaceGroupPoints E Gₐ (.inr p))) = 1)
    {I : Type} (P : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ)))
    [∀ i, CompleteSpace (P i)]
    (hirr : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E Gₐ centralSplitTorusCharacter hG') (P i))
    (hsum : IsHilbertSum ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ))
    (D : ∀ i, SummandFactorization hG' U hU μp μinf (P i))
    (i₀ : I)
    (hl₀ : ∀ p ∉ T₀, Module.finrank ℂ (fixedVectors ((D i₀).ρ p) (U p).toSubgroup) = 1) :
    {i : I | ∃ hl : ∀ p ∉ T₀,
        Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1,
      (∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ T₀),
        (D i).heckeCharacter p (hl p hp) = (D i₀).heckeCharacter p (hl₀ p hp)) ∧
      ArchimedeanUnitary.UnitarilyEquivalent
        ((D i).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))
        ((D i₀).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))}.Finite := by
  have hfin := finite_setOf_isInDivisionHeckeClass_of_premises (hG' := hG') (s := s)
    (sInf := sInf) (divisionOutsideComponentsCommonLevel_of_placeLevel hL)
    RestrictionSplitCentre.compactQuotientFixedLevelFiniteness
    RestrictionSplitCentre.compactQuotientArchimedeanIsotypic hcentral hrank hdiv hT₀ (hirr i₀)
    P hirr hsum
  refine hfin.subset ?_
  rintro i ⟨hl, hχ, heq⟩
  exact isInDivisionHeckeClass_of_summandFactorization T₀ s sInf hreg hUv hvol (D i) (D i₀) hl
    hl₀ hχ heq

variable {G₂ : GroupScheme (Spec (CommRingCat.of E))} [IsAffine G₂.X.left]
  {U₂ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E G₂ (.inr v))}
  {hU₂ : ∀ v, IsCompact (U₂ v : Set (PlaceGroupPoints E G₂ (.inr v)))}
  {μp₂ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E G₂ (.inr v))}
  [∀ v, (μp₂ v).IsHaarMeasure]

omit [μinf.IsHaarMeasure] in
/-- **The division fibre of a comparison is finite.** The statement of
`finite_divisionComparisonFibre` for every base summand, assuming
`DivisionOutsideComponentsPlaceLevelStatement`. -/
theorem finite_divisionComparisonFibre_of_placeLevel
    (hL : DivisionOutsideComponentsPlaceLevelStatement)
    (hcentral : Algebra.IsCentral E A) (hrank : Module.finrank E A = (r + 1) ^ 2)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (T₀ : Finset (Langlands.Global.FinitePlace E))
    (hT₀ : ∀ v ∈ T₀, (∀ a : FiniteCompletion E v ⊗[E] A, a ≠ 0 → IsUnit a) ∨
      Nonempty (FiniteCompletion E v ⊗[E] A ≃ₐ[FiniteCompletion E v]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E v)))
    (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ T₀ →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    (hreg : ∀ p ∉ T₀, (μp p).Regular)
    (hUv : ∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ T₀),
      (U p).toSubgroup = (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv (s p hp).toRingEquiv.toMulEquiv)).toMonoidHom)
    (hvol : ∀ p ∉ T₀, μp p (U p : Set (PlaceGroupPoints E Gₐ (.inr p))) = 1)
    {I : Type} (P : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ)))
    [∀ i, CompleteSpace (P i)]
    (hirr : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E Gₐ centralSplitTorusCharacter hG') (P i))
    (hsum : IsHilbertSum ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ))
    (D : ∀ i, SummandFactorization hG' U hU μp μinf (P i))
    (e : ∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
      PlaceGroupPoints E Gₐ (.inr x.1) ≃ₜ* PlaceGroupPoints E G₂ (.inr x.1))
    (he : ∀ x, MeasurePreserving (e x) (μp x) (μp₂ x))
    (hKL : ∀ (x : {p : Langlands.Global.FinitePlace E // p ∉ T₀})
      (y : PlaceGroupPoints E Gₐ (.inr x.1)), y ∈ U x ↔ e x y ∈ U₂ x)
    (i₀ : {i : I // ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1}) :
    Finite {i : {i : I // ∀ p ∉ T₀,
        Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1} //
      (∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
        ((D i.1).heckeCharacter x (i.2 x x.2)).comp
            (Hecke.HeckeAlgebra.Corner.pullback (e x) (μp x) (μp₂ x) (U x) (hU x)
              (U₂ x) (hU₂ x) (he x) (hKL x)) =
          ((D i₀.1).heckeCharacter x (i₀.2 x x.2)).comp
            (Hecke.HeckeAlgebra.Corner.pullback (e x) (μp x) (μp₂ x) (U x) (hU x)
              (U₂ x) (hU₂ x) (he x) (hKL x))) ∧
      ArchimedeanUnitary.UnitarilyEquivalent
        ((D i.1).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))
        ((D i₀.1).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))} := by
  have hS := finite_divisionHeckeFibre_of_placeLevel hL hcentral hrank hdiv T₀ hT₀ s sInf hreg
    hUv hvol P hirr hsum D i₀.1 i₀.2
  have hS' := hS.to_subtype
  refine Finite.of_injective
    (fun i => (⟨i.1.1, i.1.2, fun p hp => ?_, i.2.2⟩ :
      {i : I | ∃ hl : ∀ p ∉ T₀,
          Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1,
        (∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ T₀),
          (D i).heckeCharacter p (hl p hp) = (D i₀.1).heckeCharacter p (i₀.2 p hp)) ∧
        ArchimedeanUnitary.UnitarilyEquivalent
          ((D i).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))
          ((D i₀.1).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))}))
    ?_
  · exact (AlgHom.cancel_right (Hecke.HeckeAlgebra.Corner.pullback_surjective
      (e ⟨p, hp⟩) (μp p) (μp₂ p) (U p) (hU p) (U₂ p) (hU₂ p) (he ⟨p, hp⟩)
      (hKL ⟨p, hp⟩))).mp (i.2.1 ⟨p, hp⟩)
  · intro i j hij
    have h := congrArg Subtype.val hij
    exact Subtype.ext (Subtype.ext h)

end HeckeFibre

local instance placeLevelFibreFinitenessIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance placeLevelFibreFinitenessSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance placeLevelFibreFinitenessMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance placeLevelFibreFinitenessBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

/-- The Borel σ-algebra on `GL_n(F ⊗ ℝ)`. -/
local instance placeLevelFibreFinitenessInfiniteMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) :
    MeasurableSpace (InfiniteAdelicGL F n) :=
  borel _

local instance placeLevelFibreFinitenessInfiniteBorel (F : Type) [Field F] [NumberField F] (n : ℕ) :
    BorelSpace (InfiniteAdelicGL F n) :=
  ⟨rfl⟩

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option backward.isDefEq.respectTransparency false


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
/-- **Finiteness of the division fibre.** The statement of `finite_twoPlaceDivisionFibre` for
every base summand, assuming `DivisionOutsideComponentsPlaceLevelStatement`. -/
theorem finite_twoPlaceDivisionFibre_of_placeLevel
    (hL : Langlands.Automorphic.DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement)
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
      (fixedVectors ((D₁ i).ρ p) (divisionCompSubgroup E A U' hU' p).toSubgroup) = 1}) :
    Finite (twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀) := by
  classical
  refine finite_divisionComparisonFibre_of_placeLevel
    (hU₂ := isCompact_splitIntegralSubgroup E (r + 1)) hL
    hcentral hrank hdiv T₀ ?_
    (fun p hp => s p (fun h => hp (h ▸ hp₁)) (fun h => hp (h ▸ hp₂))) sInf
    (fun p hp => regular_divisionLocalHaar_of_ne U' hU' ν₁ ν₂ (fun h => hp (h ▸ hp₁))
      (fun h => hp (h ▸ hp₂)))
    (fun p hp => hU's p _ _)
    (fun p hp => divisionLocalHaar_comp_of_ne U' hU' ν₁ ν₂ (fun h => hp (h ▸ hp₁))
      (fun h => hp (h ▸ hp₂)))
    P₁ hirr₁ hsum D₁ (twoPlaceLocalEquiv (r + 1) s hp₁ hp₂)
    (measurePreserving_twoPlaceLocalEquiv (r + 1) U' hU' ν₁ ν₂ s hU's hp₁ hp₂)
    (mem_iff_twoPlaceLocalEquiv (r + 1) U' hU' s hU's hp₁ hp₂) i₀
  intro v _
  by_cases h₁ : v = p₁
  · subst h₁
    exact Or.inl hdiv₁
  by_cases h₂ : v = p₂
  · subst h₂
    exact Or.inl hdiv₂
  exact Or.inr ⟨s v h₁ h₂⟩

end Fibres

end Langlands.TraceFormula
