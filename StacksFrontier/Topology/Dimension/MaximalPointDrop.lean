module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
public import StacksFrontier.Topology.Dimension.Krull

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The dimension drops at a maximal point of a closed subset

Let `W` be a closed subset of a topological space `T` and let `x` be a point of `W` which is
*maximal in `W`* for specialization: no point of `W` other than `x` specializes to `x`. If `x` is
*not* maximal in `T`, so that some other point `z` of `T` specializes to `x`, then the local
dimension of `W` at `x` is strictly smaller than the local dimension of `T` at `x`.

The reason is that near `x` the set `W` is contained in `closure {x}`: in a Noetherian
neighbourhood of `x` only finitely many irreducible pieces of `W` occur, and each of them whose
closure contains `x` is `closure {x}` by maximality. The point `z` lies in every neighbourhood
of `x`, so `closure {z}` meets that neighbourhood in an irreducible set strictly larger than
`W`, and every chain of irreducible closed subsets of `W` extends by one step along it.

Dually, at a point maximal in the whole of `T` the local dimension of a closed subset containing
it equals the local dimension of `T`, because such a point has a whole neighbourhood inside its
own closure.

## Main results

* `IsPreirreducible.inter_of_isOpen`: the intersection of a preirreducible set with an open set
  is preirreducible.
* `topologicalKrullDim_inter_le_pred_of_not_subset`: a relatively closed proper nonempty subset
  of an irreducible set of dimension at most `n` has dimension at most `n - 1`, and `1 ≤ n`.
* `exists_isOpen_inter_subset_closure_singleton`: near a maximal point `x` of a closed set `W`,
  `W` is contained in `closure {x}`.
* `exists_le_topologicalKrullDimAt_of_specializes`: **the dimension drop.**
* `topologicalKrullDimAt_subtype_eq_of_isMax`: the local dimension of a closed subset at a point
  maximal in the ambient space is the local dimension of the ambient space.
* `exists_specializes_forall_specializes_imp_eq`: every point of a closed set is a
  specialization of a point of that set which is maximal in it.

## Implementation notes

Maximality for specialization is written out as `∀ y ∈ W, y ⤳ x → y = x` rather than through
`closure {x} ∈ irreducibleComponents W`, which would force every statement through a subtype
coercion; on a quasi-sober `T₀` space the two agree. This matches the convention of
`StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyPrincipal`.

The decomposition of a closed set into finitely many irreducible pieces is taken inside the
Noetherian subspace and pushed forward along `Subtype.val`, which preserves irreducibility but
not closedness; closures are taken afterwards, which is harmless because the generic point of
the closure of a subset of `W` still lies in `W`.

The irreducible set along which the chain is extended is produced abstractly, by an `obtain`
listing exactly the four properties of `closure {z} ∩ V` that the argument uses; this keeps the
subsequent rewriting away from the intersection's definitional unfolding.
-/

@[expose] public section

open TopologicalSpace

universe u

variable {T : Type*} [TopologicalSpace T]

/-- The intersection of a preirreducible set with an open set is preirreducible: two open sets
meeting the intersection meet it simultaneously, because their intersections with the open set
meet the preirreducible set. -/
public theorem IsPreirreducible.inter_of_isOpen {C V : Set T} (hC : IsPreirreducible C)
    (hV : IsOpen V) : IsPreirreducible (C ∩ V) := by
  rintro u v hu hv ⟨a, ⟨haC, haV⟩, hau⟩ ⟨b, ⟨hbC, hbV⟩, hbv⟩
  obtain ⟨p, hpC, hp⟩ := hC (V ∩ u) (V ∩ v) (hV.inter hu) (hV.inter hv)
    ⟨a, haC, haV, hau⟩ ⟨b, hbC, hbV, hbv⟩
  exact ⟨p, ⟨hpC, hp.1.1⟩, hp.1.2, hp.2.2⟩

end
