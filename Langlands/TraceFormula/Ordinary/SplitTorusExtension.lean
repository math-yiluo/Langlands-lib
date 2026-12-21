import Langlands.TraceFormula.Ordinary.Global
import Langlands.TraceFormula.Ordinary.SplitTorusProduct
import Langlands.TraceFormula.Ordinary.SplitTorusCoefficient

/-! # Ordinary adelic extension on the split torus of rank one -/

noncomputable section

namespace Langlands.TraceFormula.Ordinary.SplitTorus

open Langlands.Global Langlands.Global.NormOneIdeleClass MeasureTheory
open scoped Classical

variable (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F))

/-- The local height-zero subgroup in the ordinary extension. -/
abbrev LocalZero := heightSubgroup (atHeight F S) ⊥

/-- Height zero in the whole product allows cancellation between the two factors. -/
abbrev ProductZero := heightSubgroup ((atHeight F S).coprod (awayHeight F S)) ⊥

theorem mem_localZero (x : ProductAt F S) : x ∈ LocalZero F S ↔ x ∈ Slice F S := by
  rw [LocalZero, heightSubgroup_bot, MonoidHom.mem_ker, mem_slice]

/-- Identify the slice of the projection with the subgroup used in the ordinary extension. -/
def localZeroEquiv : LocalZero F S ≃ₜ Slice F S where
  toFun x := ⟨x.val, (mem_localZero F S _).mp x.property⟩
  invFun y := ⟨y.val, (mem_localZero F S _).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem placesEquiv_mem (x : Ideles F) :
    placesEquiv F S x ∈ ProductZero F S ↔ x ∈ normOneIdeles F := by
  rw [ProductZero, heightSubgroup_bot, MonoidHom.mem_ker, MonoidHom.coprod_apply]
  exact (logHeight_split F S x).symm ▸ logHeight_eq_one F x

/-- The product decomposition restricted to the kernel of the full height. -/
def normOnePlaces : normOneIdeles F ≃ₜ* ProductZero F S where
  toFun x := ⟨placesEquiv F S x.val, (placesEquiv_mem F S _).mpr x.property⟩
  invFun y := ⟨(placesEquiv F S).symm y.val, (placesEquiv_mem F S _).mp (by
    rw [(placesEquiv F S).apply_symm_apply]
    exact y.property)⟩
  left_inv x := Subtype.ext ((placesEquiv F S).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((placesEquiv F S).apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul (placesEquiv F S) x.val y.val)
  continuous_toFun := ((placesEquiv F S).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((placesEquiv F S).symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem normOnePlaces_mem (x : normOneIdeles F) :
    (normOnePlaces F S x).val.2 ∈ awayCompact F S ↔ x ∈ level F S :=
  awayPart_mem F S x.val

private def testPullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    CompactlySupportedContinuousMap Y ℂ ≃ₗ[ℂ] CompactlySupportedContinuousMap X ℂ where
  toFun f := ⟨⟨f ∘ e, f.continuous.comp e.continuous⟩, f.hasCompactSupport.comp_homeomorph e⟩
  invFun f := ⟨⟨f ∘ e.symm, f.continuous.comp e.symm.continuous⟩,
    f.hasCompactSupport.comp_homeomorph e.symm⟩
  left_inv f := by
    ext x
    exact congrArg f (e.apply_symm_apply x)
  right_inv f := by
    ext x
    exact congrArg f (e.symm_apply_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transport of the local compactly supported continuous tests to height zero. -/
def localTests : SliceTest F S ≃ₗ[ℂ] CompactlySupportedContinuousMap (LocalZero F S) ℂ :=
  testPullback (localZeroEquiv F S)

/-- Transport of compactly supported continuous tests from the product to norm-one idèles. -/
def productTests : CompactlySupportedContinuousMap (ProductZero F S) ℂ ≃ₗ[ℂ] Test F :=
  testPullback (normOnePlaces F S).toHomeomorph

/-- Ordinary adelic extension at zero height and trivial central datum, on norm-one idèles. -/
def ordinaryExtension : SliceTest F S →ₗ[ℂ] (normOneIdeles F → ℂ) where
  toFun f x := adelicExtension (atHeight F S) (awayHeight F S) ⊥ (awayCompact F S) ⊥ 1
    (localTests F S f) (normOnePlaces F S x)
  map_add' f g := by
    funext x
    simp only [map_add, CompactlySupportedContinuousMap.coe_add, Pi.add_apply]
  map_smul' c f := by
    funext x
    simp only [map_smul, CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, RingHom.id_apply]

theorem ordinaryExtension_eq (f : SliceTest F S) (x : normOneIdeles F) :
    ordinaryExtension F S f x = unramifiedExtension F S f x := by
  change adelicExtension _ _ _ _ _ _ _ _ = _
  rw [adelicExtension_apply', awayUnit_bot, unramifiedExtension_apply]
  by_cases h : x ∈ level F S
  · have hx : (normOnePlaces F S x).val.1 ∈ LocalZero F S :=
      (mem_localZero F S _).mpr (project F S ⟨x, h⟩).property
    rw [Set.indicator_of_mem ((normOnePlaces_mem F S x).mpr h), Pi.one_apply, mul_one,
      extendByZero_of_mem _ hx, dite_eq_left h]
    rfl
  · rw [Set.indicator_of_notMem (mt (normOnePlaces_mem F S x).mp h), mul_zero, dite_eq_right h]

/-- The ordinary extension as a linear map between compactly supported continuous tests
on the two height-zero subgroups. -/
def compactExtension : CompactlySupportedContinuousMap (LocalZero F S) ℂ →ₗ[ℂ]
    CompactlySupportedContinuousMap (ProductZero F S) ℂ :=
  (productTests F S).symm.toLinearMap.comp
    ((unramifiedExtension F S).comp (localTests F S).symm.toLinearMap)

theorem compactExtension_apply (g : CompactlySupportedContinuousMap (LocalZero F S) ℂ)
    (p : ProductZero F S) :
    compactExtension F S g p =
      adelicExtension (atHeight F S) (awayHeight F S) ⊥ (awayCompact F S) ⊥ 1 g p := by
  change unramifiedExtension F S ((localTests F S).symm g) ((normOnePlaces F S).symm p) = _
  rw [← ordinaryExtension_eq]
  change adelicExtension _ _ _ _ _ _ (localTests F S ((localTests F S).symm g))
    (normOnePlaces F S ((normOnePlaces F S).symm p)) = _
  rw [LinearEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]

theorem productTests_compactExtension (f : SliceTest F S) :
    productTests F S (compactExtension F S (localTests F S f)) = unramifiedExtension F S f := by
  change productTests F S ((productTests F S).symm
    (unramifiedExtension F S ((localTests F S).symm (localTests F S f)))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

theorem compactExtension_injective : Function.Injective (compactExtension F S) :=
  (productTests F S).symm.injective.comp
    ((unramifiedExtension_injective (F := F) (S := S)).comp (localTests F S).symm.injective)

attribute [local instance] classMeasurable classBorel

/-- The ordinary adelic extension with the unramified unit outside the selected places
has the finite rational expansion with the original quotient measure. -/
theorem integral_compactExtension (μ : Measure (NormOneIdeleClasses F)) (f : SliceTest F S)
    {K : Set (Slice F S)} (hK : IsCompact K) (hf : Function.support f ⊆ K) :
    (∫ x, diagonal (productTests F S (compactExtension F S (localTests F S f))) x ∂μ) =
      ∑ y ∈ (finite_rational_inter hK).toFinset, geometricCoefficient μ y * f y := by
  rw [productTests_compactExtension]
  exact integral_extension μ f hK hf

end Langlands.TraceFormula.Ordinary.SplitTorus
