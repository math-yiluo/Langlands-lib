import Langlands.Analysis.FrechetStageGraph
import Langlands.Analysis.CompactTestCompleteness
import Langlands.Stabilization.Local.WeightedReal.CutoffExtensionProof
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

open TopologicalSpace Set Function
open scoped Manifold ContDiff Topology Distributions

namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.Analysis Langlands.Stabilization.Local.WeightedReal
open ManifoldTestFunction

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : Compacts E} {L : Compacts V}

theorem continuous_fixed_test_of_eval (T : 𝓓_{K}(E, ℂ) →ₗ[ℂ] 𝓓_{L}(V, ℂ))
    (h : ∀ x, Continuous (fun f => T f x)) : Continuous T := by
  let : CompleteSpace 𝓓_{K}(E, ℂ) := completeSpace_compactSmoothTests K
  let : CompleteSpace 𝓓_{L}(V, ℂ) := completeSpace_compactSmoothTests L
  let : FirstCountableTopology 𝓓_{K}(E, ℂ) :=
    (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ
      (E := E) (F := ℂ) (n := ⊤) (K := K)).isEmbedding.isInducing.firstCountableTopology
  let : FirstCountableTopology 𝓓_{L}(V, ℂ) :=
    (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ
      (E := V) (F := ℂ) (n := ⊤) (K := L)).isEmbedding.isInducing.firstCountableTopology
  let B : FrechetStages 𝓓_{L}(V, ℂ) := {
    E := fun _ => 𝓓_{L}(V, ℂ)
    map := fun _ => ContinuousLinearMap.id ℂ _
    covers := fun f => ⟨0, f, rfl⟩ }
  refine (B.continuous_of_coordinates T (fun x f => f x) ?_ h ?_).1
  · intro f g he
    ext x
    exact he x
  · intro i x
    change Continuous fun f : 𝓓_{L}(V, ℂ) => f x
    exact continuous_eval_const x

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ, V) ∞ M]

theorem continuous_test_of_chart_support
    (T : 𝓓_{K}(E, ℂ) →ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, V) M)
    (h : ∀ x, Continuous (fun f => (T f).val x)) (p : M)
    (hL : (L : Set V) ⊆ (extChartAt 𝓘(ℝ, V) p).target)
    (hs : ∀ f, tsupport (T f).val ⊆ (extChartAt 𝓘(ℝ, V) p).symm '' (L : Set V)) :
    letI := testTopology V M
    Continuous T := by
  let := testTopology V M
  let e := extChartAt 𝓘(ℝ, V) p
  let g := fun f => toChartTest 𝓘(ℝ, V) p L hL (T f) (hs f)
  have he (f x) : g f x = e.target.indicator ((T f).val ∘ e.symm) x := rfl
  let D : 𝓓_{K}(E, ℂ) →ₗ[ℂ] 𝓓_{L}(V, ℂ) := {
    toFun := g
    map_add' := by
      intro f f'
      ext x
      change g (f + f') x = g f x + g f' x
      by_cases hx : x ∈ e.target <;> simp [he, hx]
    map_smul' := by
      intro c f
      ext x
      change g (c • f) x = c * g f x
      by_cases hx : x ∈ e.target <;> simp [he, hx] }
  have hd : Continuous D := by
    apply continuous_fixed_test_of_eval
    intro x
    change Continuous fun f => g f x
    by_cases hx : x ∈ e.target
    · simp only [he, indicator_of_mem hx, comp_apply]
      exact h _
    · simp only [he, indicator_of_notMem hx]
      exact continuous_const
  have hl : (L : Set V) ⊆ openChartTarget 𝓘(ℝ, V) p := hL
  have ht : ⇑T = (ofOpenChartTest 𝓘(ℝ, V) p) ∘ (TestFunction.ofSupportedIn hl) ∘ D := by
    funext f
    rw [comp_apply, comp_apply, ofOpenChartTest_ofSupportedIn]
    exact (ofChartTest_toChartTest 𝓘(ℝ, V) p L hL (T f) (hs f)).symm
  rw [ht]
  exact (continuous_extend_chart V p).comp ((TestFunction.continuous_ofSupportedIn hl).comp hd)

variable [FiniteDimensional ℝ V] [SecondCountableTopology M] [LocallyCompactSpace M]

/-- A common compact bound allows a finite decomposition into chart tests. -/
theorem continuous_test_of_compact_support
    (T : 𝓓_{K}(E, ℂ) →ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, V) M)
    (h : ∀ x, Continuous (fun f => (T f).val x)) {S : Set M}
    (hS : IsCompact S) (hs : ∀ f, tsupport (T f).val ⊆ S) :
    letI := testTopology V M
    Continuous T := by
  classical
  let := testTopology V M
  have := testTopology_addGroup V (X := M)
  let U := fun p : M => (extChartAt 𝓘(ℝ, V) p).source
  have ho : ∀ p, IsOpen (U p) := fun p => isOpen_extChartAt_source p
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U ho
    (fun x _ => mem_iUnion_of_mem x (mem_extChartAt_source x))
  have hcover : S ⊆ ⋃ i : t, U i.val := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion_of_mem ⟨i, hi⟩ hix
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V) hS.isClosed
    (fun i : t => U i.val) (fun i => ho _) hcover
  let D (i : t) : 𝓓_{K}(E, ℂ) →ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, V) M := {
    toFun := fun f => ⟨(ρ i : M → ℝ) • (T f).val,
      ρ.contMDiff_smul (i := i) (g := (T f).val) (fun x _ => (T f).property.1 x),
      (T f).property.2.smul_left⟩
    map_add' := by
      intro f g
      apply Subtype.ext
      simp [smul_add]
    map_smul' := by
      intro c f
      apply Subtype.ext
      funext x
      simp [mul_left_comm] }
  have hd (i : t) : Continuous (D i) := by
    let e := extChartAt 𝓘(ℝ, V) i.val
    let A := S ∩ tsupport (ρ i)
    have ha : IsCompact A := hS.inter_right isClosed_closure
    have hu : A ⊆ e.source := inter_subset_right.trans (hρ i)
    let L : Compacts V := ⟨e '' A, ha.image_of_continuousOn
      ((continuousOn_extChartAt i.val).mono hu)⟩
    apply continuous_test_of_chart_support (L := L) _ _ i.val
      (image_subset_iff.mpr (fun _ hx => e.map_source (hu hx)))
    · intro f x hx
      have hx' : x ∈ A := ⟨hs f (tsupport_smul_subset_right (ρ i) (T f).val hx),
        tsupport_smul_subset_left (ρ i) (T f).val hx⟩
      exact ⟨e x, mem_image_of_mem e hx', e.left_inv (hu hx')⟩
    · intro x
      exact continuous_const.smul (h x)
  have he : ⇑T = fun f => ∑ i : t, D i f := by
    funext f
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    change (T f).val x = ∑ i : t, ρ i x • (T f).val x
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ S
    · have hr := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at hr
      rw [hr, one_smul]
    · have hz : (T f).val x = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hx (hs f h'))
      rw [hz, smul_zero]
  rw [he]
  exact continuous_finsetSum _ fun i _ => hd i

variable {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G]

theorem continuous_chart_eval (p : G) (hK : (K : Set E) ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    Continuous (fun q : 𝓓_{K}(E, ℂ) × G => (ofChartTest 𝓘(ℝ, E) p K hK q.1).val q.2) := by
  let e := extChartAt 𝓘(ℝ, E) p
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q.2 ∈ e.source
  · have hc : ContinuousAt e q.2 := (continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hq)
    have h : ContinuousAt (fun r : 𝓓_{K}(E, ℂ) × G => r.1 (e r.2)) q :=
      continuous_eval.continuousAt.comp
        (continuous_fst.continuousAt.prodMk_nhds
          (hc.comp continuous_snd.continuousAt))
    apply h.congr
    filter_upwards [continuous_snd.continuousAt (isOpen_extChartAt_source p |>.mem_nhds hq)]
      with r hr
    change r.2 ∈ e.source at hr
    exact (indicator_of_mem hr ((r.1 : E → ℂ) ∘ e)).symm
  · have hn : q.2 ∉ e.symm '' (K : Set E) := by
      rintro ⟨x, hx, he⟩
      exact hq (he ▸ e.map_target (hK hx))
    apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [continuous_snd.continuousAt
      ((isCompact_chartTestSupport 𝓘(ℝ, E) p K hK).isClosed.isOpen_compl.mem_nhds hn)]
      with r hr
    exact (image_eq_zero_of_notMem_tsupport
      (fun hm => hr (tsupport_ofChartTest_subset 𝓘(ℝ, E) p K hK r.1 hm))).symm

theorem continuous_test_of_chart_eval
    (T : ManifoldTestFunction 𝓘(ℝ, E) G →ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, V) M)
    (hs : ∀ S : Set G, IsCompact S → ∃ W : Set M, IsCompact W ∧
      ∀ f, tsupport f.val ⊆ S → tsupport (T f).val ⊆ W)
    (h : ∀ (p : G) (K : Compacts E) (hK : (K : Set E) ⊆ (extChartAt 𝓘(ℝ, E) p).target)
      (x : M), Continuous (fun f => (T (ofChartTest 𝓘(ℝ, E) p K hK f)).val x)) :
    letI := testTopology E G
    letI := testTopology V M
    Continuous T := by
  let := testTopology E G
  let := testTopology V M
  have := testTopology_addGroup V (X := M)
  have := testTopology_smul V (X := M)
  have := testTopology_locallyConvex V (X := M)
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨?_, isTopologicalAddGroup_induced T, continuousSMul_induced (T.restrictScalars ℝ),
    LocallyConvexSpace.induced (T.restrictScalars ℝ)⟩
  intro p
  rw [continuous_induced_rng]
  change Continuous (T.comp (ofOpenChartTest 𝓘(ℝ, E) p))
  apply (TestFunction.continuous_iff_continuous_comp _).mpr
  intro K hK
  obtain ⟨W, hW, hw⟩ := hs _ (isCompact_chartTestSupport 𝓘(ℝ, E) p K hK)
  have he := continuous_test_of_compact_support (T.comp (ofChartTest 𝓘(ℝ, E) p K hK))
    (h p K hK) hW (fun f => hw _ (tsupport_ofChartTest_subset 𝓘(ℝ, E) p K hK f))
  exact he.congr fun f => congrArg T (ofOpenChartTest_ofSupportedIn 𝓘(ℝ, E) p hK f).symm

end Langlands.TraceFormula.Local.ConstantTerm
