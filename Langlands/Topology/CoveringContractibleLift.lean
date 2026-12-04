import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible

/-! # Lifting from a contractible space through a surjective covering -/

noncomputable section

open scoped unitInterval
open ContinuousMap

set_option autoImplicit false

namespace Langlands.Topology

variable {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X} (hp : IsCoveringMap p) (hSurj : Function.Surjective p)

include hp hSurj in
/-- A map from a contractible space lifts through a surjective covering. -/
theorem exists_coveringLift_of_contractible [ContractibleSpace A] (f : C(A, X)) :
    ∃ F : C(A, E), p ∘ F = f := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  obtain ⟨e, he⟩ := hSurj (f a)
  let H' : C(I × A, X) := f.comp H.symm.toContinuousMap
  let e' : C(A, E) := ContinuousMap.const A e
  have h0 (a' : A) : H' (0, a') = p (e' a') := by
    change f (H.symm (0, a')) = p e
    simp only [H.symm.apply_zero, ContinuousMap.const_apply, he]
  let F : C(I × A, E) := hp.liftHomotopy H' e' h0
  let t : C(A, I × A) := (ContinuousMap.const A 1).prodMk (ContinuousMap.id A)
  refine ⟨F.comp t, ?_⟩
  funext a'
  have he' := congrFun (hp.liftHomotopy_lifts H' e' h0) (1, a')
  change p (F (1, a')) = H' (1, a') at he'
  change p (F (1, a')) = f a'
  rw [he']
  change f (H.symm (1, a')) = f a'
  simp only [H.symm.apply_one, ContinuousMap.id_apply]

end Langlands.Topology
