import Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralSchwartzExtension

/-! # Gluing formulas for central distributions by truncation -/

noncomputable section

open Filter
open scoped Pointwise Topology ENNReal

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open HarishChandraSchwartz (CompactOpenSubgroup truncate nu)
open CentralSchwartz (Level ofLevel levelSubmodule)

universe u v

section Levels

variable {G : Type u} [Group G] [TopologicalSpace G] {C : Subgroup G} {ζ : C →* Circle}
  {Ξ σ : G → ℝ} {K J : CompactOpenSubgroup G}

private def refineLevel (h : J.toSubgroup ≤ K.toSubgroup) :
    Level Ξ σ C ζ K →L[ℂ] Level Ξ σ C ζ J where
  toLinearMap := Submodule.inclusion (CentralSchwartz.levelSubmodule_antitone h)
  cont := by
    refine continuous_iff_continuousAt.mpr fun f => ?_
    have ht := (show Tendsto (fun g : Level Ξ σ C ζ K => g) (𝓝 f) (𝓝 f) from tendsto_id)
    rw [(Level.withSeminorms K).tendsto_nhds] at ht
    rw [ContinuousAt, (Level.withSeminorms J).tendsto_nhds]
    exact ht

private theorem approximate_level (hΞ : ∀ g, 0 < Ξ g) (hσc : Continuous σ)
    (hσC : ∀ (z : C) g, σ (z.val * g) = σ g)
    (hσK : ∀ k ∈ K.toSubgroup, ∀ l ∈ K.toSubgroup, ∀ g, σ (k * g * l) = σ g)
    (hσN : ∀ N : ℝ, ∃ D : Set G, IsCompact D ∧ {g | σ g ≤ N} ⊆ (C : Set G) * D)
    (f : Level Ξ σ C ζ K) :
    ∃ u : ℕ → Level Ξ σ C ζ K, Tendsto u atTop (𝓝 f) ∧
      ∀ n, (u n : G → ℂ) = truncate σ n f ∧ HasCompactSupportModulo C (u n) := by
  have hm (n : ℕ) : truncate σ n f ∈ levelSubmodule Ξ σ C ζ K.toSubgroup := by
    refine ⟨⟨f.isBiInvariant.truncate hσK n, fun r =>
      lt_of_le_of_lt (HarishChandraSchwartz.nu_truncate_le n r _) (f.nu_lt_top r)⟩, ?_⟩
    intro z g
    simp only [truncate, Set.indicator_apply, Set.mem_ofPred_eq, hσC z g, f.isEquivariant z g]
    split <;> simp
  let u : ℕ → Level Ξ σ C ζ K := fun n =>
    (⟨truncate σ n f, hm n⟩ : levelSubmodule Ξ σ C ζ K.toSubgroup)
  refine ⟨u, ?_, fun n => ⟨rfl, ?_⟩⟩
  · rw [(Level.withSeminorms K).tendsto_nhds]
    intro r ε hε
    let A := (nu Ξ σ (r + 1) f).toReal
    have hlim : Tendsto (fun n : ℕ => A * (1 / ((n : ℝ) + 1))) atTop (𝓝 (A * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul A
    rw [mul_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn
    refine lt_of_le_of_lt ?_ hn
    change (nu Ξ σ r (truncate σ n f - (f : G → ℂ))).toReal ≤ _
    rw [← neg_sub, HarishChandraSchwartz.nu_neg]
    have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (1 + (n : ℝ))⁻¹))
      (f.nu_lt_top (r + 1)).ne
    refine le_trans (ENNReal.toReal_mono hfin
      (HarishChandraSchwartz.nu_sub_truncate_le hΞ (Nat.cast_nonneg n) r _)) ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), one_div,
      add_comm (n : ℝ), mul_comm]
  · obtain ⟨D, hD, hs⟩ := hσN n
    refine ⟨D, hD, Set.Subset.trans (closure_minimal ?_ (isClosed_le hσc continuous_const)) hs⟩
    intro g hg
    exact le_of_not_gt fun h => hg (HarishChandraSchwartz.truncate_apply_of_lt h)

private theorem common_level [IsTopologicalGroup G] [Nonempty (CompactOpenSubgroup G)]
    (f g : CentralSchwartz Ξ σ C ζ) :
    ∃ (L : CompactOpenSubgroup G) (x y : Level Ξ σ C ζ L),
      ofLevel L x = f ∧ ofLevel L y = g := by
  obtain ⟨A, ha⟩ := CentralSchwartz.mem_submodule_iff.mp f.coe_mem
  obtain ⟨B, hb⟩ := CentralSchwartz.mem_submodule_iff.mp g.coe_mem
  let x : Level Ξ σ C ζ A := (⟨_, ha⟩ : levelSubmodule Ξ σ C ζ A.toSubgroup)
  let y : Level Ξ σ C ζ B := (⟨_, hb⟩ : levelSubmodule Ξ σ C ζ B.toSubgroup)
  exact ⟨A.inf B, refineLevel (A.inf_le_left B) x, refineLevel (A.inf_le_right B) y,
    CentralSchwartz.ext fun _ => rfl, CentralSchwartz.ext fun _ => rfl⟩

end Levels

theorem centralSchwartzExtension : CentralSchwartzExtensionStatement.{u,v} := by
  intro G _ _ _ C ζ Ξ σ hΞ hσc hσC K₀ hσK hσN W _ _ _ _ _ _ _ _ _ T hT
  have : Nonempty (CompactOpenSubgroup G) := ⟨K₀⟩
  choose L hL using hT
  let U (f : CentralSchwartz Ξ σ C ζ) : W :=
    limUnder atTop fun n : ℕ => T (truncate σ n f)
  have approx (K : CompactOpenSubgroup G) (f : Level Ξ σ C ζ K) :=
    approximate_level hΞ hσc hσC (fun k hk l hl g =>
      hσK k (K.inf_le_right K₀ hk) l (K.inf_le_right K₀ hl) g) hσN
        (refineLevel (K.inf_le_left K₀) f)
  let M (K : CompactOpenSubgroup G) : Level Ξ σ C ζ K →L[ℂ] W :=
    (L (K.inf K₀)).comp (refineLevel (K.inf_le_left K₀))
  have hU (K : CompactOpenSubgroup G) (f : Level Ξ σ C ζ K) : U (ofLevel K f) = M K f := by
    obtain ⟨u, hu, ht⟩ := approx K f
    apply Tendsto.limUnder_eq
    refine ((L (K.inf K₀)).continuous.continuousAt.tendsto.comp hu).congr ?_
    exact fun n =>
      (hL _ _ (ht n).2).trans (congrArg T (ht n).1)
  let A : CentralSchwartz Ξ σ C ζ →ₗ[ℂ] W :=
    { toFun := U
      map_add' := by
        intro f g
        obtain ⟨K, x, y, rfl, rfl⟩ := common_level f g
        rw [← map_add, hU, hU, hU, map_add]
      map_smul' := by
        intro c f
        obtain ⟨K, x, _, rfl, _⟩ := common_level f f
        rw [← map_smul, hU, hU, map_smul]
        rfl }
  have hA : Continuous A := by
    rw [CentralSchwartz.continuous_iff_continuous_comp]
    intro K
    have he : A ∘ ofLevel K = M K := funext (hU K)
    rw [he]
    exact (M K).continuous
  refine ⟨⟨A, hA⟩, ?_, ?_⟩
  · intro f hf
    obtain ⟨K, x, _, rfl, _⟩ := common_level f f
    exact (hU K x).trans (hL _ _ hf)
  · intro B hB
    ext f
    obtain ⟨K, x, _, rfl, _⟩ := common_level f f
    obtain ⟨u, hu, ht⟩ := approx K x
    refine Eq.symm (Tendsto.limUnder_eq ?_)
    have hc := B.continuous.comp (CentralSchwartz.continuous_ofLevel (K.inf K₀))
    refine (hc.continuousAt.tendsto.comp hu).congr ?_
    exact fun n =>
      (hB (ofLevel _ (u n)) (ht n).2).trans (congrArg T (ht n).1)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
