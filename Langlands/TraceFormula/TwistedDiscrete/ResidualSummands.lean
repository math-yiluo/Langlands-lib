import Langlands.TraceFormula.TwistedDiscrete.ResidualEigenbasis

/-! # Irreducible summands of the residual spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.CompactIwasawa Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

section Discrete

variable {V A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [Group A]

/-- Orthogonal decomposition of an arbitrary closed invariant part of the
unitary discrete spectrum, with no multiplicity bound. -/
theorem orthogonal_irreducibles_in (ρ : Representation ℂ A V) (hρ : ∀ a v, ‖ρ a v‖ = ‖v‖)
    (D : Submodule ℂ V) (hc : IsClosed (D : Set V)) (hi : ∀ a, ∀ v ∈ D, ρ a v ∈ D)
    (hd : D ≤ discretePart ρ) :
    ∃ B : Set (Submodule ℂ V), (∀ W ∈ B, IsIrreducibleSubrepresentation ρ W ∧ W ≤ D) ∧
      B.Pairwise (fun W W' => W ⟂ W') ∧ (sSup B).topologicalClosure = D := by
  let S : Set (Set (Submodule ℂ V)) := {B | (∀ W ∈ B,
    IsIrreducibleSubrepresentation ρ W ∧ W ≤ D) ∧ B.Pairwise (fun W W' => W ⟂ W')}
  have h0 : ∅ ∈ S := ⟨fun W hW => (Set.notMem_empty W hW).elim, Set.pairwise_empty _⟩
  obtain ⟨B, -, hB⟩ := zorn_subset_nonempty S (fun c hcS ht _ => by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun b hb => Set.subset_sUnion_of_mem hb⟩
    · rintro W ⟨b, hb, hW⟩
      exact (hcS hb).1 W hW
    · rintro W ⟨b, hb, hW⟩ W' ⟨b', hb', hW'⟩ hn
      rcases ht.total hb hb' with h | h
      · exact (hcS hb').2 (h hW) hW' hn
      · exact (hcS hb).2 hW (h hW') hn) ∅ h0
  let P := (sSup B).topologicalClosure
  have hp : P ≤ D := Submodule.topologicalClosure_minimal _
    (sSup_le fun W hW => (hB.prop.1 W hW).2) hc
  have hpi := topologicalClosure_sSup_invariant ρ hρ B fun W hW => (hB.prop.1 W hW).1.2.2.1
  have : CompleteSpace P := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨B, hB.prop.1, hB.prop.2, le_antisymm hp ?_⟩
  have hz : Pᗮ ⊓ D = ⊥ := by
    by_contra hn
    have hci : IsClosed ((Pᗮ ⊓ D : Submodule ℂ V) : Set V) := P.isClosed_orthogonal.inter hc
    obtain ⟨W, hW, hle⟩ := exists_irreducible_le_of_le_discretePart ρ hρ hci
      (fun a v hv => ⟨orthogonal_invariant hρ hpi a v hv.1, hi a v hv.2⟩) hn (inf_le_right.trans hd)
    have ho (Y : Submodule ℂ V) (hY : Y ∈ B) : W ⟂ Y := Submodule.isOrtho_iff_le.mpr
      ((hle.trans inf_le_left).trans (Submodule.orthogonal_le
        ((le_sSup hY).trans (Submodule.le_topologicalClosure _))))
    have hins : insert W B ∈ S := by
      refine ⟨?_, Set.pairwise_insert.mpr ⟨hB.prop.2, fun Y hY _ => ⟨ho Y hY, (ho Y hY).symm⟩⟩⟩
      rintro Y (rfl | hY)
      · exact ⟨hW, hle.trans inf_le_right⟩
      exact hB.prop.1 Y hY
    have hw : W ∈ B := hB.2 hins (Set.subset_insert W B) (Set.mem_insert W B)
    exact hW.2.1 (disjoint_self.mp (ho W hw).disjoint)
  intro v hv
  have hm : v - P.starProjection v ∈ Pᗮ ⊓ D :=
    ⟨P.sub_starProjection_mem_orthogonal v, D.sub_mem hv (hp (P.starProjection_apply_mem _))⟩
  rw [hz, Submodule.mem_bot, sub_eq_zero] at hm
  exact Submodule.starProjection_eq_self_iff.mp hm.symm

/-- Expansion into orthogonal projections on a closed sum that can be smaller
than the ambient space. -/
theorem hasSum_projections_of_mem {I : Type*} (W : I → Submodule ℂ V)
    [∀ i, CompleteSpace (W i)] (ho : Pairwise fun i j => W i ⟂ W j)
    {x : V} (hx : x ∈ (⨆ i, W i).topologicalClosure) :
    HasSum (fun i => (W i).starProjection x) x := by
  classical
  have h := orthogonalFamily_iff_pairwise.mpr ho
  have hr : LinearMap.range h.linearIsometry.toLinearMap = (⨆ i, W i).topologicalClosure := by
    simpa only [Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype] using h.range_linearIsometry
  rw [← hr] at hx
  obtain ⟨f, rfl⟩ := hx
  have hs : HasSum (fun i => (f i : V)) (h.linearIsometry f) := h.hasSum_linearIsometry f
  have he (i : I) : (W i).starProjection (h.linearIsometry f) = (f i : V) := by
    have hp := (W i).starProjection.hasSum hs
    have hd : (fun j => (W i).starProjection (f j : V)) =
        fun j => if j = i then (f i : V) else 0 := by
      funext j
      split_ifs with hji
      · subst j
        exact Submodule.starProjection_eq_self_iff.mpr (f i).property
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact Submodule.isOrtho_iff_le.mp (ho hji) (f j).property
    rw [hd] at hp
    exact hp.unique (hasSum_ite_eq i _)
  change HasSum (fun i => (W i).starProjection (h.linearIsometry f)) (h.linearIsometry f)
  simp_rw [he]
  exact hs

end Discrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {K : Subgroup (InfiniteAdelicGroupPoints F G)} {J : Finset (Fin n)}
  (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG
local notation "U₀" => FiniteAdelicGroupPoints F G

/-- The full discrete part orthogonal to the almost-everywhere cuspidal subspace. -/
def residualPart : Submodule ℂ E := discretePart π₀ ⊓ (Cusp)ᗮ

/-- The irreducible family is chosen independently of the level and frame. -/
theorem exists_residualSummands :
    ∃ B : Set (Submodule ℂ E), (∀ W ∈ B, IsIrreducibleSubrepresentation π₀ W ∧
      W ≤ residualPart hG) ∧ B.Pairwise (fun W W' => W ⟂ W') ∧
      (sSup B).topologicalClosure = residualPart hG := by
  have hρ := norm_canonicalL2RightAction hG
  have hi : ∀ g, ∀ y ∈ Cusp, π₀ g y ∈ Cusp := fun g _ hy =>
    (canonicalFullAEL2CuspidalSubrepresentation F G centralSplitTorusCharacter parabolicDynamic hG
      ).apply_mem_toSubmodule g hy
  exact orthogonal_irreducibles_in π₀ hρ _
    ((Submodule.isClosed_topologicalClosure _).inter (Submodule.isClosed_orthogonal _))
    (fun g y hy => ⟨discretePart_invariant π₀ hρ g y hy.1, orthogonal_invariant hρ hi g y hy.2⟩)
    inf_le_left

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
