import Langlands.TraceFormula.DivisionAlgebraAwayScalars
import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement
import Langlands.TraceFormula.NormOneThreePlaceOrbital

/-!
# The exterior factor of a restricted product test at two finite places

A restricted product test function is the product of its local factors at two finite places
of the displayed set and of an exterior factor `awayTestFactor`, which is invariant under the
points at the two places. For the unit group of an algebra and `GL_n`, the exterior factors
of tests related by the charts of a `DivisionAlgebraAwayCharts` correspond under the away
isomorphism.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

section Generic

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] (p₁ p₂ : Langlands.Global.FinitePlace F)

local notation "Pl" => Langlands.Global.FinitePlace F

open scoped Classical in
/-- The restricted product of the archimedean factor, of the local factors at the places of
`S` other than `p₁` and `p₂`, and of the subgroup indicators outside `S`. -/
def awayTestFactor (S : Finset Pl) (fInf : InfiniteAdelicGroupPoints F G → ℂ)
    (φ : ∀ q : Pl, PlaceGroupPoints F G (.inr q) → ℂ)
    (U : ∀ q : Pl, Subgroup (PlaceGroupPoints F G (.inr q))) : AdelicGroupPoints F G → ℂ :=
  {z : AdelicGroupPoints F G | ∀ q ∉ S, atPlace F G (.inr q) z ∈ U q}.indicator
    (fun z => fInf (AdelicGroupPoints.infinite F G z) *
      ∏ q ∈ (S.erase p₁).erase p₂, φ q (atPlace F G (.inr q) z))

private theorem infinite_finitePlacePointInclusion' (p : Pl)
    (x : PlaceGroupPoints F G (.inr p)) :
    AdelicGroupPoints.infinite F G (finitePlacePointInclusion F G p x) = 1 := by
  apply (InfiniteAdelicGroupPoints.completions F G).injective
  funext w
  rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite, map_one]
  change atPlace F G (.inl w) (finitePlacePointInclusion F G p x) = 1
  exact atPlace_finitePlacePointInclusion_of_ne F G p _ (by simp) x

open scoped Classical in
/-- The exterior factor is invariant under the points at `p₁` and at `p₂`. -/
theorem awayTestFactor_mul_inclusion (S : Finset Pl) (fInf : InfiniteAdelicGroupPoints F G → ℂ)
    (φ : ∀ q : Pl, PlaceGroupPoints F G (.inr q) → ℂ)
    (U : ∀ q : Pl, Subgroup (PlaceGroupPoints F G (.inr q)))
    (p : Pl) (hp : p ∈ S) (hp' : p = p₁ ∨ p = p₂) (z : AdelicGroupPoints F G)
    (y : PlaceGroupPoints F G (.inr p)) :
    awayTestFactor F G p₁ p₂ S fInf φ U (z * finitePlacePointInclusion F G p y) =
      awayTestFactor F G p₁ p₂ S fInf φ U z := by
  let good := {z : AdelicGroupPoints F G | ∀ q ∉ S, atPlace F G (.inr q) z ∈ U q}
  have hInt : z * finitePlacePointInclusion F G p y ∈ good ↔ z ∈ good := by
    change (∀ q ∉ S, _) ↔ (∀ q ∉ S, _)
    apply forall_congr'
    intro q
    apply imp_congr_right
    intro hq
    have hqp : q ≠ p := fun h => hq (h.symm ▸ hp)
    rw [atPlace_mul_finitePlacePointInclusion_of_ne F G hqp]
  have hne : ∀ q ∈ (S.erase p₁).erase p₂, q ≠ p := by
    intro q hq h
    have h₂ := Finset.ne_of_mem_erase hq
    have h₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
    rcases hp' with rfl | rfl
    · exact h₁ h
    · exact h₂ h
  change good.indicator _ (z * finitePlacePointInclusion F G p y) = good.indicator _ z
  by_cases hz : z ∈ good
  · rw [Set.indicator_of_mem (hInt.mpr hz), Set.indicator_of_mem hz, map_mul,
      infinite_finitePlacePointInclusion' F G p y, mul_one]
    exact congrArg (fInf (AdelicGroupPoints.infinite F G z) * ·) (Finset.prod_congr rfl fun q hq =>
      congrArg (φ q) (atPlace_mul_finitePlacePointInclusion_of_ne F G (hne q hq) z y))
  · rw [Set.indicator_of_notMem (hInt.not.mpr hz), Set.indicator_of_notMem hz]

open scoped Classical in
/-- A restricted product test is the product of its factors at `p₁` and `p₂` and of the
exterior factor. -/
theorem eq_mul_awayTestFactor (S : Finset Pl) (fInf : InfiniteAdelicGroupPoints F G → ℂ)
    (φ : ∀ q : Pl, PlaceGroupPoints F G (.inr q) → ℂ)
    (U : ∀ q : Pl, Subgroup (PlaceGroupPoints F G (.inr q)))
    (f : AdelicGroupPoints F G → ℂ) (hf : IsAdelicInfiniteFactorization F G S fInf φ U f)
    (h₁ : p₁ ∈ S) (h₂ : p₂ ∈ S) (hne : p₁ ≠ p₂) :
    f = fun z => φ p₁ (atPlace F G (.inr p₁) z) * φ p₂ (atPlace F G (.inr p₂) z) *
      awayTestFactor F G p₁ p₂ S fInf φ U z := by
  funext z
  rw [hf z]
  let good := {z : AdelicGroupPoints F G | ∀ q ∉ S, atPlace F G (.inr q) z ∈ U q}
  change good.indicator _ z = _ * good.indicator _ z
  by_cases hz : z ∈ good
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
      ← Finset.mul_prod_erase S (fun q => φ q (atPlace F G (.inr q) z)) h₁,
      ← Finset.mul_prod_erase (S.erase p₁) (fun q => φ q (atPlace F G (.inr q) z))
        (Finset.mem_erase.mpr ⟨hne.symm, h₂⟩)]
    ring
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]

end Generic

section Charts

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A] {n : ℕ}

local notation "Pl" => Langlands.Global.FinitePlace F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance awayTestFactorMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance awayTestFactorMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

namespace DivisionAlgebraAwayCharts

variable {p₁ p₂ : Langlands.Global.FinitePlace F} (C : DivisionAlgebraAwayCharts A n p₁ p₂)

open scoped Classical in
/-- The exterior factors of a division test and of a matrix test related by the charts
correspond under the away isomorphism. -/
theorem awayTestFactor_awayHomeomorph (S : Finset Pl) (hS : C.exceptional ⊆ S)
    (aInf : GeneralLinear n (InfiniteAdeleRing F) → ℂ)
    (b : ∀ p : Pl, GeneralLinear n (FiniteCompletion F p) → ℂ)
    (φ' : ∀ p : Pl, PlaceGroupPoints F D (.inr p) → ℂ)
    (hφ' : ∀ p ∈ S, ∀ (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints F D (.inr p)),
      φ' p x = b p (Units.mapEquiv (C.finite p h₁ h₂).toRingEquiv.toMulEquiv
        (finiteAlgebraPlaceUnitEquiv F A p x)))
    (y : awayTwoFinitePlaces F D p₁ p₂) :
    awayTestFactor F D p₁ p₂ S
        (fun x => aInf (Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv
          (finiteAlgebraInfiniteUnitEquiv F A x)))
        φ' (fun p => C.levels (.inr p)) y.val =
      awayTestFactor F G p₁ p₂ S
        (fun x => aInf (GeneralLinearGroupPoints.infiniteEquiv F n x))
        (fun p x => b p (localGLEquiv F n (.inr p) x))
        (fun p => glIntegralSubgroup F n p) (C.awayHomeomorph y).val := by
  have hne₁ {q : Pl} (hq : q ∉ S) : q ≠ p₁ := fun h => hq (hS (h.symm ▸ C.left_mem))
  have hne₂ {q : Pl} (hq : q ∉ S) : q ≠ p₂ := fun h => hq (hS (h.symm ▸ C.right_mem))
  have hgood : (∀ q ∉ S, atPlace F D (.inr q) y.val ∈ C.levels (.inr q)) ↔
      (∀ q ∉ S, atPlace F G (.inr q) (C.awayHomeomorph y).val ∈ glIntegralSubgroup F n q) := by
    apply forall_congr'
    intro q
    apply imp_congr_right
    intro hq
    rw [C.atPlace_awayHomeomorph_finite q (hne₁ hq) (hne₂ hq)]
    exact C.mem_level_iff (fun h => hq (hS h)) (hne₁ hq) (hne₂ hq) _
  have hInf : aInf (Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv
      (finiteAlgebraInfiniteUnitEquiv F A (AdelicGroupPoints.infinite F D y.val))) =
      aInf (GeneralLinearGroupPoints.infiniteEquiv F n
        (AdelicGroupPoints.infinite F G (C.awayHomeomorph y).val)) :=
    congrArg aInf (C.infinite_awayHomeomorph y).symm
  have hprod : (∏ q ∈ (S.erase p₁).erase p₂, φ' q (atPlace F D (.inr q) y.val)) =
      ∏ q ∈ (S.erase p₁).erase p₂,
        b q (localGLEquiv F n (.inr q) (atPlace F G (.inr q) (C.awayHomeomorph y).val)) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have h₂ := Finset.ne_of_mem_erase hq
    have h₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
    have hqS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
    rw [hφ' q hqS h₁ h₂, C.localGLEquiv_awayHomeomorph_finite q h₁ h₂]
  unfold awayTestFactor
  by_cases hy : ∀ q ∉ S, atPlace F D (.inr q) y.val ∈ C.levels (.inr q)
  · rw [Set.indicator_of_mem (show y.val ∈ {z : AdelicGroupPoints F D |
        ∀ q ∉ S, atPlace F D (.inr q) z ∈ C.levels (.inr q)} from hy),
      Set.indicator_of_mem (show (C.awayHomeomorph y).val ∈ {z : AdelicGroupPoints F G |
        ∀ q ∉ S, atPlace F G (.inr q) z ∈ glIntegralSubgroup F n q} from hgood.mp hy)]
    exact congrArg₂ (· * ·) hInf hprod
  · rw [Set.indicator_of_notMem (show y.val ∉ {z : AdelicGroupPoints F D |
        ∀ q ∉ S, atPlace F D (.inr q) z ∈ C.levels (.inr q)} from hy),
      Set.indicator_of_notMem (show (C.awayHomeomorph y).val ∉ {z : AdelicGroupPoints F G |
        ∀ q ∉ S, atPlace F G (.inr q) z ∈ glIntegralSubgroup F n q} from
          fun h => hy (hgood.mpr h))]

end DivisionAlgebraAwayCharts

end Charts

end Langlands.TraceFormula
