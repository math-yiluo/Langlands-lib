import Mathlib.Topology.Covering.Quotient

/-! # Covering maps from local homeomorphisms with transitive deck actions -/

set_option autoImplicit false

namespace Langlands.Topology

open Topology Set

variable {X E G : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- A surjective local homeomorphism with a simply transitive, continuous deck action
on each fibre is a quotient covering map. A neighborhood of injectivity for the
local homeomorphism is disjoint from all of its nonidentity translates. -/
theorem isQuotientCoveringMap_of_isLocalHomeomorph {p : E → X} (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p) (hmap : ∀ (g : G) (x : E), p (g • x) = p x)
    (ht : ∀ x y : E, p x = p y → ∃! g : G, g • x = y) :
    IsQuotientCoveringMap p G where
  __ := hp.isOpenMap.isQuotientMap hp.continuous hs
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit {x y} := by
    constructor
    · intro h
      obtain ⟨g, hg, _⟩ := ht y x h.symm
      exact ⟨g, hg⟩
    · rintro ⟨g, rfl⟩
      exact hmap g y
  disjoint x := by
    obtain ⟨e, hx, hp'⟩ := hp x
    refine ⟨e.source, e.open_source.mem_nhds hx, ?_⟩
    rintro g ⟨y, ⟨z, hz, rfl⟩, hgz⟩
    have he : g • z = z := e.injOn hgz hz (by rw [← hp', hmap])
    obtain ⟨k, _, hk⟩ := ht z z rfl
    exact (hk g he).trans (hk 1 (one_smul G z)).symm

end Langlands.Topology
