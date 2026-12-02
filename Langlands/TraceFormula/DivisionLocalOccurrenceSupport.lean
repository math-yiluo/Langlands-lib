import Langlands.TraceFormula.DivisionLocalChartTopology
import Langlands.TraceFormula.DivisionScalarPoints
import Langlands.JacquetLanglands.DivisionUnitCompactQuotient
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Analysis.CosetSpaceShift
import Langlands.Representation.GodementJacquet.SupercuspidalMatrixSupport
import Langlands.Representation.Smooth.Transfer.GroupEquivalence

/-! # Compact scalar support for the three local prescriptions -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Topology
open scoped CategoryTheory.MonObj TensorProduct Pointwise
open Langlands.Global Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.TraceFormula

variable (K A : Type) [Field K] [NumberField K] [DivisionRing A] [Algebra K A]
  [FiniteDimensional K A] (v : Langlands.Global.FinitePlace K)

local notation "P" => FiniteCompletion K v
local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis K A)
local notation "H" => PlaceGroupPoints K G (Sum.inr v)
local notation "Z" => algebraUnitsScalar K A (placeCompletion K (Sum.inr v))

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- At a division place a single compact set times the scalar units covers
the whole actual local point group. -/
theorem exists_compact_scalarCover_of_division_chart [Algebra.IsCentral K A]
    {D : Type} [DivisionRing D] [Algebra P D] [FiniteDimensional P D]
    [TopologicalSpace D] [IsModuleTopology P D] (e : P ⊗[K] A ≃ₐ[P] D) :
    ∃ C : Set H, IsCompact C ∧ (Set.univ : Set H) ⊆ C * ((Z).range : Set H) := by
  let : ValuativeRel P := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField P := FiniteCompletion.isNonarchimedeanLocalField v
  let : IsTopologicalRing D := IsModuleTopology.isTopologicalRing P D
  let : IsTopologicalGroup Dˣ := JacquetLanglands.units_isTopologicalGroup P D
  let : T2Space Dˣ := JacquetLanglands.units_t2Space P D
  let : LocallyCompactSpace Dˣ := JacquetLanglands.units_locallyCompactSpace P D
  let T := Subgroup.center Dˣ
  let : CompactSpace (LeftQuotient T) :=
    JacquetLanglands.compactSpace_leftQuotient_divisionUnits P D T le_rfl
  have hT : IsClosed (T : Set Dˣ) := by
    have heq : (T : Set Dˣ) = ⋂ x : Dˣ, {y | x * y = y * x} := by
      ext y
      simp only [T, SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun x => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  obtain ⟨C, hC, hcover⟩ := leftQuotient_exists_isCompact_image T hT isCompact_univ
  let f := finiteAlgebraLocalChartContinuousEquiv K A v e
  refine ⟨f.symm '' C, hC.image f.symm.continuous, fun g _ => ?_⟩
  have hq : LeftCosetSpace.mk T (f g) ∈ LeftCosetSpace.mk T '' C := by
    change leftQuotientMap T (f g) ∈ leftQuotientMap T '' C
    rw [hcover]
    exact Set.mem_univ _
  obtain ⟨y, hy, hq⟩ := hq
  have hz := (LeftCosetSpace.mk_eq_mk_iff T y (f g)).mp hq
  have hzg : g * (f.symm y)⁻¹ ∈ Subgroup.center H := by
    rw [Subgroup.mem_center_iff]
    intro k
    apply f.injective
    simp only [map_mul, map_inv, f.apply_symm_apply]
    exact (Subgroup.mem_center_iff.mp hz) (f k)
  rw [← algebraUnitsScalar_range K A (placeCompletion K (.inr v))] at hzg
  obtain ⟨t, ht⟩ := hzg
  refine ⟨f.symm y, ⟨y, hy, rfl⟩, Z t, ⟨t, rfl⟩, ?_⟩
  exact (algebraUnitsScalar_commute K A (placeCompletion K (.inr v)) t (f.symm y)).eq.symm.trans
    (eq_mul_inv_iff_mul_eq.mp ht)

section Split

open GodementJacquet

variable (d : ℕ)

/-- A split chart with the existing matrix topology. -/
def splitLocalChartContinuousEquiv
    (s : P ⊗[K] A ≃ₐ[P] Matrix (Fin (d + 1)) (Fin (d + 1)) P) :
    H ≃ₜ* Langlands.GeneralLinear (d + 1) P := by
  let : IsModuleTopology P (Matrix (Fin (d + 1)) (Fin (d + 1)) P) :=
    inferInstanceAs (IsModuleTopology P (Fin (d + 1) → Fin (d + 1) → P))
  exact finiteAlgebraLocalChartContinuousEquiv K A v s

@[simp] theorem splitLocalChartContinuousEquiv_scalar
    (e : P ⊗[K] A ≃ₐ[P] Matrix (Fin (d + 1)) (Fin (d + 1)) P) (t : Pˣ) :
    splitLocalChartContinuousEquiv K A v d e (Z t) =
      Langlands.GeneralLinear.scalar (n := d + 1) t := by
  let : IsModuleTopology P (Matrix (Fin (d + 1)) (Fin (d + 1)) P) :=
    inferInstanceAs (IsModuleTopology P (Fin (d + 1) → Fin (d + 1) → P))
  change finiteAlgebraLocalChartContinuousEquiv K A v e (Z t) = _
  rw [finiteAlgebraLocalChartContinuousEquiv_scalar]
  rfl

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Smooth coefficients of the auxiliary supercuspidal remain compact modulo
scalars after pullback to the actual local point group. -/
theorem exists_compact_scalarSupport_of_split_supercuspidal
    (e : P ⊗[K] A ≃ₐ[P] Matrix (Fin (d + 1)) (Fin (d + 1)) P)
    (ρ : Representation ℂ (Langlands.GeneralLinear (d + 1) P) V)
    (hirr : ρ.IsIrreducible) (hρ : Langlands.GeneralLinear.IsSupercuspidal ρ)
    (x : V) (ℓ : Module.Dual ℂ V)
    (hℓ : IsSmoothVector
      (Representation.dual (ρ.comp (splitLocalChartContinuousEquiv K A v d e).toMonoidHom)) ℓ) :
    ∃ C : Set H, IsCompact C ∧
      Function.support (matrixCoefficient
        (ρ.comp (splitLocalChartContinuousEquiv K A v d e).toMonoidHom) ℓ x) ⊆
          C * ((Z).range : Set H) := by
  let f := splitLocalChartContinuousEquiv K A v d e
  have hℓ' := (isSmoothVector_dual_comp_continuousMulEquiv_iff ρ f ℓ).mp hℓ
  let m : biSmoothMatrixCoefficients ρ :=
    ⟨matrixCoefficient ρ ℓ x, Submodule.subset_span ⟨⟨ℓ, hℓ'⟩, ⟨x, hρ.1.1 x⟩, rfl⟩⟩
  obtain ⟨_, _, hb⟩ := exists_centralCharacter_compactScalarSupport
    (CompletionPadic.topologicalData v) ρ hρ hirr
  obtain ⟨C, hC, hs⟩ := (hb m).2.2
  refine ⟨f.symm '' C, hC.image f.symm.continuous, fun g hg => ?_⟩
  have hg' : f g ∈ Function.support m.val := hg
  obtain ⟨t, y, hy, hts⟩ := hs hg'
  refine ⟨f.symm y, ⟨y, hy, rfl⟩, Z t, ⟨t, rfl⟩, f.injective ?_⟩
  rw [map_mul, f.apply_symm_apply]
  change y * splitLocalChartContinuousEquiv K A v d e (Z t) = f g
  rw [splitLocalChartContinuousEquiv_scalar, hts]
  exact (Matrix.GeneralLinearGroup.scalar_commute t y).symm

end Split

end Langlands.TraceFormula
