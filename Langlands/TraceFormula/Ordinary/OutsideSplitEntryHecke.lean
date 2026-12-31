import Langlands.TraceFormula.Ordinary.OutsideArchCompact
import Langlands.TraceFormula.Ordinary.OutsideSplitEntryTest

/-! # Compact translation bounds for split torus entry tests -/

noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

open MeasureTheory Langlands.Global Langlands.CompactIwasawa
open scoped CompactlySupported
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
namespace InducingKernel
open Local.ConstantTerm
open private finite_continuous_profiles from Langlands.TraceFormula.Ordinary.OutsideKernelEntries

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] [T2Space M] [MeasurableSpace G] [BorelSpace G]
  (I : IwasawaChart G M) (f : C_c(G, ℂ)) (du : Measure I.U) [du.IsHaarMeasure]
  (δ : C(M, ℂ)) (k l : I.K)

/-- Translate a torus argument by lifting it to the compact in the parabolic.
The unipotent part of a lift disappears in the integral. -/
theorem entryTest_translate (t m : M) (hδ : δ (t * m) = δ m)
    (b : I.K) (v : I.U) (hb : b.val = I.i t * v.val) :
    entryTest I f du δ k l (t * m) = entryTest I f du δ (b⁻¹ * k) l m := by
  rw [entryTest_apply, entryTest_apply, hδ,
    ← integral_mul_left_eq_self (μ := du) (fun u : I.U =>
      f (k.val⁻¹ * (I.i (t * m) * u.val) * l.val)) (I.conjU v m)]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  congr 1
  simp only [IwasawaChart.conjU, Subgroup.coe_mul, Subgroup.coe_inv, hb, map_mul]
  group

omit [IsTopologicalGroup G] [T2Space M] [MeasurableSpace G] [BorelSpace G] in
private theorem compact_lift {t : M} (ht : t ∈ compactLevi I) :
    ∃ b : I.K, ∃ v : I.U, b.val = I.i t * v.val := by
  obtain ⟨p, hp, rfl⟩ := ht
  obtain ⟨⟨m,v⟩,rfl⟩ := I.leviHomeomorph.surjective p
  refine ⟨⟨_,hp⟩, v, ?_⟩
  change I.i m * v.val = I.i (projectLevi I (I.leviHomeomorph (m,v))) * v.val
  rw [projectLevi_apply]

variable [T2Space G]

/-- Finite-dimensionality of the entry tests as functions of the first compact variable. -/
theorem entryTest_profiles (h : LeftFinite I f) :
    ∃ W : Submodule ℂ (I.K → ℂ), FiniteDimensional ℂ W ∧
      ∀ m : M, (fun b => entryTest I f du δ b l m) ∈ W := by
  obtain ⟨W, hw, hW⟩ := h
  let c := ContinuousMap.coeFnLinearMap (α := I.K) (M := ℂ) ℂ
  have := finite_continuous_profiles W
  refine ⟨W, hw, fun m => ?_⟩
  let a : I.U → C(I.K, ℂ) := fun u =>
    ⟨fun b => f (b.val⁻¹ * (I.i m * u.val) * l.val), by fun_prop⟩
  have hc : Continuous a := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [a, ContinuousMap.coe_mk]
    fun_prop
  have hs : HasCompactSupport a := by
    obtain ⟨s,hs,hz⟩ := support_box I f
    apply HasCompactSupport.intro (hs.image continuous_snd)
    intro u hu
    ext b
    exact hz m u (fun hm => hu ⟨(m,u),hm,rfl⟩) b l
  have hi := hc.integrable_of_hasCompactSupport hs (μ := du)
  have hm : (∫ u, a u ∂du) ∈ W.comap c := by
    apply Langlands.Analysis.NormalizedAverage.integral_mem_of_isClosed
      (W.comap c) (W.comap c).closed_of_finiteDimensional hi
    intro u
    change (fun b : I.K => f (b.val⁻¹ * (I.i m * u.val) * l.val)) ∈ W
    simp_rw [mul_assoc]
    exact hW _
  have he : (fun b => entryTest I f du δ b l m) = δ m • c (∫ u, a u ∂du) := by
    funext b
    change entryTest I f du δ b l m = δ m * (∫ u, a u ∂du) b
    rw [entryTest_apply, ContinuousMap.integral_apply hi]
    rfl
  rw [he]
  exact W.smul_mem _ hm

theorem entryTest_finite {H : Type} (j : H → M) (hj : ∀ t, j t ∈ compactLevi I)
    (hδ : ∀ t m, δ (j t * m) = δ m) (h : LeftFinite I f) :
    ∃ W : Submodule ℂ (H → ℂ), FiniteDimensional ℂ W ∧
      ∀ m : M, (fun t => entryTest I f du δ k l (j t * m)) ∈ W := by
  choose b v hb using fun t => compact_lift I (hj t)
  obtain ⟨W, hw, hW⟩ := entryTest_profiles I f du δ l h
  let T : (I.K → ℂ) →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun g t => g ((b t)⁻¹ * k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨W.map T, inferInstance, fun m => ⟨_, hW m, ?_⟩⟩
  exact funext fun t => (entryTest_translate I f du δ k l (j t) m (hδ t m) (b t) (v t) (hb t)).symm

end InducingKernel

namespace SplitDual.Upper

open scoped CategoryTheory.MonObj
open InducingKernel
variable (F : Type) [Field F] [NumberField F]
  (A : TestCompacts F (ambientGroup F)) (hA : IsMaximalCompact A.K) (f : A.ordinary.space)
  (D : TestCompacts F (group F))

local notation "I₀" => testChart F A hA
local notation "M₀" => AdelicGroupPoints F (group F)
local notation "du" => unipotentMeasure F A hA

variable (k l : (testChart F A hA).K)

/-- An individual kernel entry as a compactly supported torus function. -/
def torusEntry : C_c(M₀, ℂ) := entryTest I₀ (adelicTest A f) du (density F) k l

theorem ordinary_torusEntry : (⇑(torusEntry F A hA f k l)) ∈ D.ordinary.space := by
  let g := torusEntry F A hA f k l
  have hg : IsAdelicSmoothFunction F (group F) g := smooth_torusEntry F A hA f k l
  have hf (j : D.ordinary.K → M₀) (hj : ∀ t, j t ∈ compactLevi I₀) :
      ∃ W : Submodule ℂ (D.ordinary.K → ℂ), FiniteDimensional ℂ W ∧
        ∀ m : M₀, (fun t => g (j t * m)) ∈ W := by
    refine entryTest_finite I₀ (adelicTest A f) du (density F) k l j hj ?_
      (leftFinite_ordinary I₀ A f (testChart_infinite F A hA))
    intro t m
    have hz := (characterLog_eq_zero_iff F (group F) (j t)).mpr
      (compactSubgroup_le_normOneSubgroup F _ _ (compactLevi_compact I₀) (hj t))
    simp only [density, heightDensity, ContinuousMap.coe_mk, characterLog_mul, hz, zero_add]
  let j : D.ordinary.K → M₀ := fun t => ofInfinite F (group F) t.val
  have hj : ∀ t, j t ∈ compactLevi I₀ := fun t => le_archLevi F A hA D.K D.compact t.property
  obtain ⟨W, hw, hW⟩ := hf (fun t => (j t)⁻¹) fun t => (compactLevi I₀).inv_mem (hj t)
  obtain ⟨Z, hz, hZ⟩ := hf j hj
  obtain ⟨U, hu, hr⟩ := hg.2.2
  let L : OpenSubgroup (FiniteAdelicGroupPoints F (group F)) := ⟨U,hu⟩
  have comm (m n : M₀) : m * n = n * m :=
    (adelicCoordinate F).injective (by rw [map_mul, map_mul, mul_comm])
  refine ⟨hg, ⟨tsupport g, g.hasCompactSupport, ?_⟩, ?_,
    ⟨W ⊔ Z, inferInstance, L ⊓ D.Kf, inf_le_right⟩,
    fun m => Submodule.mem_sup_left (hW m), ?_, ?_, ?_⟩
  · exact fun x hx => ⟨x, subset_tsupport g hx, 1, mul_one x⟩
  · intro x z
    have he : z.val = 1 := z.property
    change g (x * z.val) = g x * ((1 : ℂˣ)⁻¹ : ℂˣ).val
    simp [he]
  · intro m
    change (fun t => g (m * j t)) ∈ W ⊔ Z
    simp_rw [comm m]
    exact Submodule.mem_sup_right (hZ m)
  · intro t ht x
    rw [comm]
    exact hr t ht.1 x
  · exact fun t ht x => hr t ht.1 x

end SplitDual.Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios
