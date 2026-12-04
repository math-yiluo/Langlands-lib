# Compatible neighbourhoods on paracompact Hausdorff spaces

This module proves the point-set step in the classical argument that, on a
paracompact Hausdorff space, a presheaf satisfying the gluing axiom (but not
necessarily the locality axiom) maps onto the global sections of its
sheafification (Bredon, *Sheaf Theory*, Chapter I, Theorem 6.2).

## Statement

Let `X` be a paracompact Hausdorff space. Let `Agree : Set X → A → A → Prop` be a
relation that passes to smaller sets (`hanti`). Each point `x` carries an open
neighbourhood `U x` and a datum `a x : A`. The data of any two points agree on a
neighbourhood of every point of the intersection of their neighbourhoods (`H`).

`Langlands.Topology.exists_compatible_nbhds` produces open sets `W y ∋ y` and
indices `j y` with `W y ⊆ U (j y)`, such that `Agree (W y) (a (j y)) (a (j z))`
holds whenever `W y` meets `W z`.

In the application (`Langlands.Cohomology.SingularCochainSheaf.GlobalSectionsProof`),
`a x` is a cochain and `Agree O a b` says that two cochains take the same values on
the simplices lying in `O`.

## Proof

`precise_refinement` gives a locally finite open refinement `v` of `U` with the
same index set, so `v i ⊆ U i`. `exists_iUnion_eq_closure_subset` shrinks it to an
open cover `w` with `closure (w i) ⊆ v i`, and the closures `closure (w i)` are
still locally finite. Choose `j y` with `y ∈ w (j y)`.

For each `y`, take a neighbourhood `N` of `y` meeting only finitely many
`closure (w i)`. Then `W y` is an open neighbourhood of `y` such that:

* `W y ⊆ N ∩ w (j y)`;
* `W y` avoids every one of these finitely many closures that does not contain
  `y`;
* `W y` lies in the agreement neighbourhood, given by `H`, of every pair
  `i, i'` among them with `y ∈ closure (w i) ∩ closure (w i')`.

These are finitely many open conditions at `y` (`eventually_all_finite`).

If `W y` meets `W z` at `p`, then `p ∈ w (j z) ⊆ closure (w (j z))`, so `W y`
meets `closure (w (j z))`, which therefore contains `y`. Also
`y ∈ closure (w (j y))`. Both closures lie in the corresponding sets `U`, so `W y`
lies in the agreement neighbourhood of `a (j y)` and `a (j z)` at `y`, and `hanti`
concludes.
