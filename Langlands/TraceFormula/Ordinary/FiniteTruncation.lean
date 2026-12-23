import Langlands.TraceFormula.Ordinary.FiniteProduct
import Langlands.TraceFormula.Ordinary.ComponentFiniteProduct
import Langlands.TraceFormula.Ordinary.ArchDensity

/-! # Truncations of finite-place tests and their conjugate tensors -/

noncomputable section

open Filter Function Langlands.HarishChandraSchwartz
open scoped ENNReal Topology ComplexConjugate

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

open FinitePlaceInclusion

universe u v

section Local

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Z : Subgroup G} [Z.Normal] {ζ : Hecke.SmoothUnitaryCharacter Z}
    (W : FiniteWeights (G ⧸ Z))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem nu_error_le {σ τ Ξ : G → ℝ} (h : ∀ x, τ x ≤ σ x)
    (n r : ℝ) (f : G → ℂ) :
    nu Ξ σ r (truncate τ n f - f) ≤ nu Ξ σ r (f - truncate σ n f) := by
  refine iSup_mono fun x => ?_
  by_cases hx : τ x ≤ n
  · rw [Pi.sub_apply, truncate_apply_of_le hx, sub_self, enorm_zero, zero_mul]
    exact zero_le
  · have hσ : n < σ x := lt_of_lt_of_le (not_le.mp hx) (h x)
    rw [Pi.sub_apply, Pi.sub_apply, truncate_apply_of_lt (not_le.mp hx),
      truncate_apply_of_lt hσ, zero_sub, sub_zero, enorm_neg]

/-- A function bounded above by the height can replace the height for truncation
if it has a fixed open level and the resulting tests have the prescribed character. -/
theorem tendsto_finiteTruncation_of_le (f : (finiteSchwartz Z ζ W).Tests)
    (u : ℕ → (finiteSchwartz Z ζ W).Tests) (τ : G → ℝ) (hτ : ∀ x, τ x ≤ pullHeight Z W x)
    (L : CompactOpenSubgroup G)
    (hL : ∀ a ∈ L.toSubgroup, ∀ b ∈ L.toSubgroup, ∀ x, τ (a * x * b) = τ x)
    (hu : ∀ n x, u n x = truncate τ n f x) :
    Tendsto u atTop (𝓝 f) := by
  let : Nonempty (CompactOpenSubgroup G) := ⟨L⟩
  obtain ⟨K, hK⟩ := (mem_schwartzSubmodule_iff _ _).mp (TestModel.mem f).2
  let U := K.inf L
  have hf : IsBiInvariant U.toSubgroup f := hK.1.mono (K.inf_le_left L)
  have hU : ∀ a ∈ U.toSubgroup, ∀ b ∈ U.toSubgroup, ∀ x, τ (a * x * b) = τ x :=
    fun a ha b hb => hL a (K.inf_le_right L ha) b (K.inf_le_right L hb)
  let E := CentralSchwartz.Level (pullXi Z W) (pullHeight Z W) Z ζ.toMonoidHom U
  let fU : E := (⟨(f : G → ℂ), ⟨hf, hK.2⟩, (TestModel.mem f).1⟩ :
    CentralSchwartz.levelSubmodule (pullXi Z W) (pullHeight Z W) Z ζ.toMonoidHom U.toSubgroup)
  have huU (n : ℕ) : (u n : G → ℂ) ∈ CentralSchwartz.levelSubmodule
      (pullXi Z W) (pullHeight Z W) Z ζ.toMonoidHom U.toSubgroup := by
    obtain ⟨_, hn⟩ := (mem_schwartzSubmodule_iff _ _).mp (TestModel.mem (u n)).2
    refine ⟨⟨?_, hn.2⟩, (TestModel.mem (u n)).1⟩
    rw [funext (hu n)]
    exact hf.truncate hU n
  let uU : ℕ → E := fun n => (⟨(u n : G → ℂ), huU n⟩ :
    CentralSchwartz.levelSubmodule (pullXi Z W) (pullHeight Z W) Z ζ.toMonoidHom U.toSubgroup)
  have hc : Tendsto uU atTop (𝓝 fU) := by
    rw [(CentralSchwartz.Level.withSeminorms U).tendsto_nhds]
    intro r ε hε
    let C := (nu (pullXi Z W) (pullHeight Z W) (r + 1) f).toReal
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    rw [mul_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn
    refine lt_of_le_of_lt ?_ hn
    change (nu (pullXi Z W) (pullHeight Z W) r ((u n : G → ℂ) - (f : G → ℂ))).toReal ≤ _
    rw [funext (hu n)]
    have hbound := nu_sub_truncate_le (σ := pullHeight Z W) (pullXi_pos W)
      (Nat.cast_nonneg n) r (f : G → ℂ)
    have hfin : ENNReal.ofReal (1 + (n : ℝ))⁻¹ *
        nu (pullXi Z W) (pullHeight Z W) (r + 1) f ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hK.2 (r + 1)).ne
    refine le_trans (ENNReal.toReal_mono hfin ((nu_error_le hτ n r f).trans hbound)) ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity))]
    rw [one_div, add_comm (n : ℝ) 1, mul_comm]
  exact ((continuous_ofCentralSchwartz (ζ := ζ) W).comp
    (CentralSchwartz.continuous_ofLevel U)).continuousAt.tendsto.comp hc

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- The height cutoff at a finite place, with values in the Hecke space. -/
def finiteCutoff (n : ℕ) (f : (finiteSchwartz Z ζ W).Tests) : (finiteHecke Z ζ).Tests :=
  TestModel.test _ (truncate (pullHeight Z W) n f) (by
    obtain ⟨L, hL⟩ := exists_level W
    let : Nonempty (CompactOpenSubgroup G) := ⟨L⟩
    obtain ⟨K, hK⟩ := (mem_schwartzSubmodule_iff _ _).mp (TestModel.mem f).2
    exact truncate_mem_centralCharacterTest (pullHeight_center_mul W) L hL
      (exists_compact_sublevel W) hK.1 (TestModel.mem f).1 n)

@[simp] theorem finiteCutoff_apply (n : ℕ) (f : (finiteSchwartz Z ζ W).Tests) (x : G) :
    finiteCutoff W n f x = truncate (pullHeight Z W) n f x := rfl

theorem tendsto_finiteCutoff (hZ : Z ≤ Subgroup.center G) (f : (finiteSchwartz Z ζ W).Tests) :
    Tendsto (fun n => toFiniteSchwartz W hZ (finiteCutoff W n f)) atTop (𝓝 f) := by
  obtain ⟨L, hL⟩ := exists_level W
  exact tendsto_finiteTruncation_of_le W f _ _ (fun _ => le_rfl) L hL (fun _ _ => rfl)

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    {Y : Subgroup H} [Y.Normal] {η : Hecke.SmoothUnitaryCharacter Y}
    (V : FiniteWeights (H ⧸ Y))

/-- Approximants may be cut off independently on the two factors at the same threshold. -/
theorem tendsto_finiteTensorConj (f : (finiteSchwartz Z ζ W).Tests)
    (g : (finiteSchwartz Y η V).Tests)
    (u : ℕ → (finiteSchwartz (Z.prod Y) (smoothProdCharacter ζ (smoothInvCharacter η))
      (W.prod V)).Tests)
    (hu : ∀ n x, u n x = finiteCutoff W n f x.1 * conj (finiteCutoff V n g x.2)) :
    Tendsto u atTop (𝓝 (finiteTensorConj W V f g)) := by
  obtain ⟨K, hK⟩ := exists_level W
  obtain ⟨L, hL⟩ := exists_level V
  let τ := fun x : G × H => max (pullHeight Z W x.1) (pullHeight Y V x.2)
  refine tendsto_finiteTruncation_of_le (W.prod V) _ u τ (fun x => ?_) (compactOpenProd K L)
    (fun a ha b hb x => ?_) (fun n x => ?_)
  · exact max_le (le_add_of_nonneg_right (pullHeight_nonneg V _))
      (le_add_of_nonneg_left (pullHeight_nonneg W _))
  · exact congrArg₂ max (hK _ ha.1 _ hb.1 _) (hL _ ha.2 _ hb.2 _)
  · rw [hu, finiteCutoff_apply, finiteCutoff_apply]
    by_cases h : τ x ≤ n
    · obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
      rw [truncate_apply_of_le h₁, truncate_apply_of_le h₂, truncate_apply_of_le h]
      rfl
    · rw [truncate_apply_of_lt (not_le.mp h)]
      rcases lt_max_iff.mp (not_le.mp h) with h₁ | h₂
      · rw [truncate_apply_of_lt h₁, zero_mul]
      · rw [truncate_apply_of_lt h₂, map_zero, mul_zero]

end Local

namespace RationalTest

open Langlands.Stabilization.Geometric Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open private splitFinite schwartzPairAt from Langlands.TraceFormula.Ordinary.ComponentFiniteProduct

attribute [local instance] Langlands.BruhatTits.localField_t2Space
  componentTopology torusTopology component_group component_hausdorff
  component_locallyCompact component_disconnected center_closed

variable {F : Type u} [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {G : MultipleGroup F} (Z : CentralTorus G)
    (ζ : rationalPoints Z.Z.toGrp →* Circle) (hζ : Continuous ζ)
    (W : ∀ i, FiniteWeights ((G.component i).points ⧸ center Z i))

/-- Cut off each component at the same height. -/
def cutoffFinite (n : ℕ) (f : (schwartzFinite Z ζ hζ W).Tests) : (heckeFinite Z ζ hζ).Tests :=
  (TestModel.componentsEquiv
    (fun i => finiteHecke (center Z i) (smoothCharacter Z ζ hζ i))).symm fun i =>
      finiteCutoff (W i) n (splitFinite Z ζ hζ W f i)

theorem tendsto_cutoffFinite (f : (schwartzFinite Z ζ hζ W).Tests) :
    Tendsto (fun n => toSchwartzFinite Z ζ hζ W (cutoffFinite Z ζ hζ W n f)) atTop (𝓝 f) := by
  apply (splitFinite Z ζ hζ W).toHomeomorph.isInducing.tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr fun i =>
    tendsto_finiteCutoff (W i) (center_le Z i) (splitFinite Z ζ hζ W f i)

theorem tendsto_heckeFiniteTensorConj (f g : (schwartzFinite Z ζ hζ W).Tests) :
    Tendsto (fun n => (heckeFinitePair_dense Z ζ hζ W).inclusion
      (heckeFiniteTensorConj Z ζ hζ (cutoffFinite Z ζ hζ W n f) (cutoffFinite Z ζ hζ W n g)))
      atTop (𝓝 (schwartzFiniteTensorConj Z ζ hζ W f g)) := by
  let e := TestModel.pairsEquiv (X := fun i => (G.component i).points) (schwartzPairAt Z ζ hζ W)
  apply e.toHomeomorph.isInducing.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun p =>
    tendsto_finiteTensorConj (W p.1) (W p.2)
      (splitFinite Z ζ hζ W f p.1) (splitFinite Z ζ hζ W g p.2) _ (fun n x => ?_)
  exact (heckeFinitePair_dense Z ζ hζ W).inclusion_apply _ (⟨p.1, x.1⟩, ⟨p.2, x.2⟩)

theorem eq_on_schwartzFiniteTensorConj (S T : (schwartzFinitePair Z ζ hζ W).Tests →L[ℂ] ℂ)
    (he : ∀ a b, (heckeFinitePair_dense Z ζ hζ W).restrictDistribution S
        (heckeFiniteTensorConj Z ζ hζ a b) =
      (heckeFinitePair_dense Z ζ hζ W).restrictDistribution T (heckeFiniteTensorConj Z ζ hζ a b))
    (f g : (schwartzFinite Z ζ hζ W).Tests) :
    S (schwartzFiniteTensorConj Z ζ hζ W f g) = T (schwartzFiniteTensorConj Z ζ hζ W f g) := by
  refine (isClosed_eq S.continuous T.continuous).mem_of_tendsto
    (tendsto_heckeFiniteTensorConj Z ζ hζ W f g) (Eventually.of_forall fun n => ?_)
  exact he (cutoffFinite Z ζ hζ W n f) (cutoffFinite Z ζ hζ W n g)

end RationalTest

end Langlands.TraceFormula.Ordinary
