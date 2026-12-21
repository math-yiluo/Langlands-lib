import Langlands.TraceFormula.Ordinary.SplitTorusLocal

/-! # The geometric coefficient on the local slice of the split torus -/

noncomputable section

namespace Langlands.TraceFormula.Ordinary.SplitTorus

open Langlands.Global Langlands.Global.NormOneIdeleClass MeasureTheory
open Langlands.Global.Arithmetic.SUnitIndex Langlands.Global.Arithmetic.IdeleSUnits
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePlace F)}

local instance : MeasurableSpace (NormOneIdeleClasses F) := borel (NormOneIdeleClasses F)
local instance : BorelSpace (NormOneIdeleClasses F) := ⟨rfl⟩

/-- A rational element whose outside coordinates are valuation units. -/
def principal (a : sUnits F S) : normOnePrincipal F :=
  ⟨⟨diagonalUnits F a.val, IdeleAbsoluteValue.full_diagonalUnits F a.val⟩, a.val, rfl⟩

theorem principal_mem (a : sUnits F S) : (principal a).val ∈ level F S :=
  (unitEmbedding_mem_sUnitIdeles_iff a.val).2 a.property

theorem principal_injective : Function.Injective (principal (F := F) (S := S)) := by
  intro a b h
  exact Subtype.ext (unitEmbedding_injective (congrArg (fun x => x.val.val) h))

theorem mem_range_principal (γ : normOnePrincipal F) :
    γ ∈ Set.range (principal (S := S)) ↔ γ.val ∈ level F S := by
  constructor
  · rintro ⟨a, rfl⟩
    exact principal_mem a
  · intro h
    obtain ⟨a, ha⟩ := show γ.val.val ∈ principalIdeles F from γ.property
    have hv : diagonalUnits F a ∈ sUnitIdeles F S := ha.symm ▸
      (show γ.val.val ∈ sUnitIdeles F S from h)
    exact ⟨⟨a, (unitEmbedding_mem_sUnitIdeles_iff a).1 hv⟩, Subtype.ext (Subtype.ext ha)⟩

/-- The local point of an `S`-unit, including every infinite coordinate. -/
def localize (a : sUnits F S) : Slice F S :=
  project F S ⟨(principal a).val, principal_mem a⟩

theorem localize_injective : Function.Injective (localize (F := F) (S := S)) := by
  intro a b h
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap F (InfiniteAdeles F)).injective
  exact congrArg (fun x : Slice F S => x.val.1.val) h

theorem extension_principal (f : SliceTest F S) (a : sUnits F S) :
    unramifiedExtension F S f (principal a).val = f (localize a) := by
  rw [unramifiedExtension_apply, dite_eq_left (principal_mem a)]
  rfl

/-- The rational points on the slice meet every compact subset in a finite set. -/
theorem finite_rational_inter {K : Set (Slice F S)} (hK : IsCompact K) :
    (K ∩ Set.range localize).Finite := by
  let _ := principalAdeles_discreteTopology F
  let v : level F S → Adeles F := fun x => x.val.val.val
  have hv : Continuous v :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hc := (isCompact_preimage_project F S hK).image hv
  have hr := (principalAdeles_isClosed F).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  let d : sUnits F S → principalAdeles F := fun a =>
    ⟨Langlands.Global.diagonal F a.val.val, a.val.val, rfl⟩
  have hi : Function.Injective d := by
    intro a b h
    apply Subtype.ext
    apply Units.ext
    exact NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F
      (congrArg Subtype.val h)
  have hf : (localize ⁻¹' K).Finite := by
    apply Set.Finite.of_finite_image _ hi.injOn
    apply hr.finite_of_discrete.subset
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨(principal a).val, principal_mem a⟩, ha, rfl⟩
  rw [← Set.image_preimage_eq_inter_range]
  exact hf.image localize

variable (μ : Measure (NormOneIdeleClasses F))

/-- Coefficient for point evaluation in the geometric expansion, with no ambient Weyl factor. -/
def geometricCoefficient (y : Slice F S) : ℂ :=
  if y ∈ Set.range localize then (μ.real Set.univ : ℂ) else 0

@[simp] theorem geometricCoefficient_localize (a : sUnits F S) :
    geometricCoefficient μ (localize a) = (μ.real Set.univ : ℂ) :=
  ite_eq_left ⟨a, rfl⟩

theorem support_geometricCoefficient [Measure.IsHaarMeasure μ] :
    Function.support (geometricCoefficient (S := S) μ) = Set.range localize := by
  ext y
  have hvol : (μ.real Set.univ : ℂ) ≠ 0 := by exact_mod_cast (volume_pos μ).ne'
  by_cases h : y ∈ Set.range localize <;>
    simp [Function.mem_support, geometricCoefficient, h, hvol]

theorem orbitalTerm_principal (a : sUnits F S) (f : SliceTest F S) :
    orbitalTerm μ (principal a) (unramifiedExtension F S f) =
      geometricCoefficient μ (localize a) * f (localize a) := by
  rw [orbitalTerm_apply, extension_principal, geometricCoefficient_localize]

/-- Coordinates in any distribution fibre containing the local point evaluation. -/
theorem fibreCoefficient_principal {Γ : Type*}
    {U : Submodule ℂ (SliceTest F S →ₗ[ℂ] ℂ)} (A : Module.Basis Γ ℂ U)
    (a : sUnits F S) (h : evalAt (unramifiedExtension F S) (principal a) ∈ U) (i : Γ) :
    fibreCoefficient μ A (unramifiedExtension F S) (principal a) h i =
      geometricCoefficient μ (localize a) *
        A.repr ⟨evalAt (unramifiedExtension F S) (principal a), h⟩ i := by
  rw [fibreCoefficient_apply, geometricCoefficient_localize]

theorem diagonal_extension (f : SliceTest F S) (x : NormOneIdeleClasses F) :
    diagonal (unramifiedExtension F S f) x = ∑' a : sUnits F S, f (localize a) := by
  have hs : Function.support (fun γ : normOnePrincipal F => unramifiedExtension F S f γ.val) ⊆
      Set.range (principal (S := S)) := by
    intro γ hγ
    apply (mem_range_principal γ).2
    by_contra hn
    exact hγ (by simp only [unramifiedExtension_apply, dite_eq_right hn])
  simp only [diagonal, summand_eq]
  rw [← principal_injective.tsum_eq hs]
  simp only [extension_principal]

/-- The finite index set depends only on the compact support bound. -/
theorem integral_extension (f : SliceTest F S) {K : Set (Slice F S)} (hK : IsCompact K)
    (hf : Function.support f ⊆ K) :
    (∫ x, diagonal (unramifiedExtension F S f) x ∂μ) =
      ∑ y ∈ (finite_rational_inter hK).toFinset, geometricCoefficient μ y * f y := by
  simp only [diagonal_extension, integral_const, Complex.real_smul]
  have hs : Function.support (fun y : Slice F S => geometricCoefficient μ y * f y) ⊆
      Set.range localize := by
    intro y hy
    by_contra hn
    exact hy (by simp [geometricCoefficient, hn])
  have ht : (∑' y : Slice F S, geometricCoefficient μ y * f y) =
      ∑ y ∈ (finite_rational_inter hK).toFinset, geometricCoefficient μ y * f y := by
    apply tsum_eq_sum
    intro y hy
    by_contra h
    exact hy ((finite_rational_inter hK).mem_toFinset.mpr
      ⟨hf (show f y ≠ 0 from fun hz => h (by rw [hz, mul_zero])), hs h⟩)
  rw [← ht, ← localize_injective.tsum_eq hs]
  simp only [geometricCoefficient_localize, tsum_mul_left]

end Langlands.TraceFormula.Ordinary.SplitTorus
