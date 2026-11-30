import Langlands.Representation.AffineGeneric.SelectionTest

/-! # A cuspidal test with nonzero orbital integrals on an elliptic open set -/

noncomputable section

open MeasureTheory
open Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.HarmonicAnalysis
open Langlands.QuotientIntegration Langlands.BaseChange

namespace Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace

/-- An ordinary compactly supported test has zero integrals along all proper block radicals
after arbitrary left and right translation, and nonzero orbital integrals on a nonempty open
set of regular elliptic matrices. -/
theorem exists_cuspidalEllipticTest (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r : ℕ) :
    letI : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
    ∃ (φ : SchwartzBruhat (GeneralLinear (r + 1) F)) (U : Set (GeneralLinear (r + 1) F)),
      HasVanishingConstantTerms (⇑φ) ∧ IsOpen U ∧ U.Nonempty ∧
        ∀ γ ∈ U, IsRegularElliptic γ ∧
          ∀ (μ : Measure (GeneralLinear (r + 1) F)) [μ.IsHaarMeasure]
            (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
            (νγ : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μ μγ νγ → orbitalIntegral γ νγ ⇑φ ≠ 0 := by
  let : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
  have : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
  obtain ⟨ϖ, hϖ⟩ := Iwasawa.exists_isUniformizingElement F
  let := Fintype.ofFinite (AffineGeneric.Residue F)
  classical
  open AffineGeneric in
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one (k := AffineGeneric.Residue F)
  open AffineGeneric in
  obtain ⟨A, hA, hKl⟩ := exists_kloosterman_ne_zero ψ hψ (r + 1)
  open AffineGeneric in
  refine ⟨selectionTest ϖ ψ A, {γ | γ ∈ iwahoriRadical r ∧ coordProd ϖ γ = A},
    hasVanishingConstantTerms_selectionTest hϖ hψ, isOpen_selectionSet ϖ A,
    selectionSet_nonempty hϖ A, ?_⟩
  rintro γ ⟨hγ, hγA⟩
  exact ⟨AffineGeneric.isRegularElliptic_of_coordProd_ne_zero hϖ hγ (hγA ▸ hA),
    fun μ _ μγ _ _ νγ hcompat =>
      AffineGeneric.orbitalIntegral_selectionTest_ne_zero hϖ hKl hA hγ hγA μ μγ νγ hcompat⟩

end Langlands.TraceFormula
