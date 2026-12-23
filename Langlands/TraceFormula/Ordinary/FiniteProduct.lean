import Langlands.TraceFormula.Ordinary.FinitePlaceInclusion
import Langlands.TraceFormula.Ordinary.Products

/-! # Product quotient weights and two-factor finite-place tests -/

noncomputable section

open Function Langlands.HarishChandraSchwartz
open scoped ComplexConjugate ENNReal

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Z : Subgroup G} [Z.Normal] {Y : Subgroup H} [Y.Normal]
    (W : FiniteWeights (G ⧸ Z)) (V : FiniteWeights (H ⧸ Y))

namespace FiniteWeights

/-- The quotient by the product subgroup is the topological product of the quotients. -/
def prodQuotient (Z : Subgroup G) (Y : Subgroup H) [Z.Normal] [Y.Normal] :
    ((G × H) ⧸ Z.prod Y) ≃ₜ* ((G ⧸ Z) × (H ⧸ Y)) where
  toMulEquiv := QuotientGroup.prodMulEquiv Z Y
  continuous_toFun := by
    apply (QuotientGroup.isOpenQuotientMap_mk (N := Z.prod Y)).continuous_comp_iff.mp
    exact (QuotientGroup.continuous_mk.comp continuous_fst).prodMk
      (QuotientGroup.continuous_mk.comp continuous_snd)
  continuous_invFun := by
    apply ((QuotientGroup.isOpenQuotientMap_mk (N := Z)).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := Y))).continuous_comp_iff.mp
    exact QuotientGroup.continuous_mk

local notation "e" => prodQuotient Z Y

/-- Multiply the spherical functions and add the logarithmic heights. -/
def prod : FiniteWeights ((G × H) ⧸ Z.prod Y) where
  Ξ q := W.Ξ ((e) q).1 * V.Ξ ((e) q).2
  σ q := W.σ ((e) q).1 + V.σ ((e) q).2
  positive _ := mul_pos (W.positive _) (V.positive _)
  nonnegative _ := add_nonneg (W.nonnegative _) (V.nonnegative _)
  continuousXi := (W.continuousXi.comp (e).continuous.fst).mul
    (V.continuousXi.comp (e).continuous.snd)
  continuousHeight := (W.continuousHeight.comp (e).continuous.fst).add
    (V.continuousHeight.comp (e).continuous.snd)
  compact R := by
    have hc := ((W.compact R).prod (V.compact R)).image (e).symm.continuous
    refine hc.of_isClosed_subset (isClosed_le
      ((W.continuousHeight.comp (e).continuous.fst).add
        (V.continuousHeight.comp (e).continuous.snd)) continuous_const) ?_
    intro q hq
    change W.σ ((e) q).1 + V.σ ((e) q).2 ≤ R at hq
    exact ⟨(e) q, ⟨(le_add_of_nonneg_right (V.nonnegative _)).trans hq,
      (le_add_of_nonneg_left (W.nonnegative _)).trans hq⟩, (e).symm_apply_apply _⟩
  level := OpenSubgroup.comap (e).toMonoidHom (e).continuous (W.level.prod V.level)
  invariant a ha b hb q := by
    rw [map_mul, map_mul]
    exact congrArg₂ (· + ·) (W.invariant _ ha.1 _ hb.1 _) (V.invariant _ ha.2 _ hb.2 _)

@[simp] theorem pullXi_prod (x : G × H) :
    pullXi (Z.prod Y) (W.prod V) x = pullXi Z W x.1 * pullXi Y V x.2 := rfl

@[simp] theorem pullHeight_prod (x : G × H) :
    pullHeight (Z.prod Y) (W.prod V) x = pullHeight Z W x.1 + pullHeight Y V x.2 := rfl

end FiniteWeights

variable {ζ : Hecke.SmoothUnitaryCharacter Z} {η : Hecke.SmoothUnitaryCharacter Y}

open FinitePlaceInclusion

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]
  [Z.Normal] [Y.Normal] in
theorem prod_le_center (hZ : Z ≤ Subgroup.center G) (hY : Y ≤ Subgroup.center H) :
    Z.prod Y ≤ Subgroup.center (G × H) := by
  intro x hx
  exact Subgroup.mem_center_iff.mpr fun y =>
    Prod.ext (Subgroup.mem_center_iff.mp (hZ hx.1) y.1)
      (Subgroup.mem_center_iff.mp (hY hx.2) y.2)

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]

theorem finiteProduct_dense (hZ : Z ≤ Subgroup.center G) (hY : Y ≤ Subgroup.center H) :
    (finiteHecke (Z.prod Y) (smoothProdCharacter ζ η)).DenseInclusion
      (finiteSchwartz (Z.prod Y) (smoothProdCharacter ζ η) (W.prod V)) :=
  finiteHecke_denseInclusion (W.prod V) (prod_le_center hZ hY)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
private theorem mem_central (f : (finiteSchwartz Z ζ W).Tests) :
    (f : G → ℂ) ∈ CentralSchwartz.submodule (pullXi Z W) (pullHeight Z W) Z ζ.toMonoidHom :=
  ⟨(TestModel.mem f).2, (TestModel.mem f).1⟩

private theorem conj_mem_central (f : (finiteSchwartz Z ζ W).Tests) :
    (fun x => conj (f x)) ∈
      CentralSchwartz.submodule (pullXi Z W) (pullHeight Z W) Z ζ.toMonoidHom⁻¹ := by
  obtain ⟨U, _⟩ := exists_compactOpenSubgroup_le (⊤ : OpenSubgroup G)
  let : Nonempty (CompactOpenSubgroup G) := ⟨U⟩
  obtain ⟨K, hK⟩ := CentralSchwartz.mem_submodule_iff.mp (mem_central W f)
  rw [CentralSchwartz.mem_levelSubmodule_iff] at hK
  refine CentralSchwartz.levelSubmodule_le_submodule _ _ _ _ K ?_
  rw [CentralSchwartz.mem_levelSubmodule_iff]
  refine ⟨fun a ha b hb g => by simp only [hK.1 a ha b hb g], fun r => ?_, hK.2.2.conj⟩
  have hc (z : ℂ) : ‖conj z‖ₑ = ‖z‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  simp only [nu, hc]
  exact hK.2.1 r

/-- Two independent groups, conjugating the second test. -/
def finiteTensorConj (f : (finiteSchwartz Z ζ W).Tests) (g : (finiteSchwartz Y η V).Tests) :
    (finiteSchwartz (Z.prod Y) (smoothProdCharacter ζ (smoothInvCharacter η)) (W.prod V)).Tests :=
  TestModel.test _ (fun x => f x.1 * conj (g x.2)) (by
    obtain ⟨U, _⟩ := exists_compactOpenSubgroup_le (⊤ : OpenSubgroup G)
    obtain ⟨L, _⟩ := exists_compactOpenSubgroup_le (⊤ : OpenSubgroup H)
    let : Nonempty (CompactOpenSubgroup G) := ⟨U⟩
    let : Nonempty (CompactOpenSubgroup H) := ⟨L⟩
    have h := tensor_mem_centralSchwartz (pullXi_pos W) (pullXi_pos V)
      (pullHeight_nonneg W) (pullHeight_nonneg V) (mem_central W f) (conj_mem_central V g)
    exact ⟨h.2, h.1⟩)

@[simp] theorem finiteTensorConj_apply (f : (finiteSchwartz Z ζ W).Tests)
    (g : (finiteSchwartz Y η V).Tests) (x : G × H) :
    finiteTensorConj W V f g x = f x.1 * conj (g x.2) := rfl

end Langlands.TraceFormula.Ordinary
