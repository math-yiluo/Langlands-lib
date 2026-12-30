import Langlands.Analysis.HilbertSchmidtIntegralKernel
import Langlands.TraceFormula.Ordinary.BlockRestriction

/-! # Bases adapted to finite subspaces of a common Hilbert space -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open InnerProductSpace Langlands.Analysis.OperatorIdeals
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.BlockWeight

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- The selected basis vectors lie in `V`, and their finite projection fixes `V`. -/
structure AdaptedBasis (V : Submodule ℂ E) where
  Index : Type
  [countable : Countable Index]
  basis : HilbertBasis Index ℂ E
  block : Finset Index
  mem : ∀ i ∈ block, basis i ∈ V
  fixes : ∀ x ∈ V, project block basis x = x

namespace AdaptedBasis

theorem exists_basis [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] : Nonempty (AdaptedBasis V) := by
  let b := stdOrthonormalBasis ℂ V
  let I := Fin (Module.finrank ℂ V)
  let a : I → E := fun i => (b i).val
  have ha : Orthonormal ℂ a := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  obtain ⟨s,c,hs,hc⟩ := ha.toSubtypeRange.exists_hilbertBasis_extension
  have : Countable s := countable_of_hilbertBasis c
  obtain ⟨f,hf⟩ := exists_injective_nat s
  let e := Equiv.ofInjective f hf
  have hd : ⊤ ≤ (Submodule.span ℂ (Set.range (c ∘ e.symm))).topologicalClosure := by
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, c.dense_span]
  let d := HilbertBasis.mk (c.orthonormal.comp e.symm e.symm.injective) hd
  let j : I ↪ Set.range f := ⟨fun i => e ⟨a i, hs (Set.mem_range_self i)⟩,
    fun _ _ h => ha.linearIndependent.injective (congrArg (fun x : s => x.val) (e.injective h))⟩
  have hj (i : I) : d (j i) = a i := by
    simp only [d, HilbertBasis.coe_mk, Function.comp_apply, hc]
    change (e.symm (e ⟨a i, hs (Set.mem_range_self i)⟩)).val = _
    rw [e.symm_apply_apply]
  refine ⟨⟨Set.range f, d, Finset.univ.map j, ?_, ?_⟩⟩
  · intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
    rw [hj]
    exact (b i).property
  · intro x hx
    simp only [project, Finset.sum_map, _root_.sum_apply, rankOne_apply, hj]
    have h := congrArg V.subtype (b.sum_repr' ⟨x,hx⟩)
    rw [map_sum] at h
    exact h

variable {V : Submodule ℂ E} (b : AdaptedBasis V) (e : J ≃ₗᵢ[ℂ] E)

/-- Use the same indices on every unitarily identified space. -/
def pull : HilbertBasis b.Index ℂ J := .ofRepr (e.trans b.basis.repr)

theorem pull_apply (i : b.Index) : b.pull e i = e.symm (b.basis i) := rfl

theorem pull_fixes (x : J) (hx : e x ∈ V) :
    project b.block (b.pull e) x = x := by
  apply e.injective
  calc
    _ = project b.block b.basis (e x) := by
      simp only [project, _root_.sum_apply, rankOne_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.inner_map_map (b.pull e i) x, pull_apply, e.apply_symm_apply]
    _ = _ := b.fixes _ hx

theorem left (T : J →L[ℂ] J) (h : ∀ x, e (T x) ∈ V) :
    project b.block (b.pull e) ∘L T = T :=
  ContinuousLinearMap.ext fun x => b.pull_fixes e _ (h x)

theorem right [CompleteSpace J] (T : J →L[ℂ] J) (h : ∀ x, e (T.adjoint x) ∈ V) :
    T ∘L project b.block (b.pull e) = T := by
  apply ContinuousLinearMap.adjoint.injective
  have hp : (project b.block (b.pull e)).adjoint = project b.block (b.pull e) := by
    simp only [project, map_sum, adjoint_rankOne]
  rw [ContinuousLinearMap.adjoint_comp, hp]
  exact b.left e T.adjoint h

end AdaptedBasis
end Langlands.TraceFormula.Ordinary.BlockWeight
