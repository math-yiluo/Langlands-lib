# Tail subgroups of the adelic points

Let `G` be an affine group scheme over a number field `F` and fix open subgroups `U v` of
`G(F_v)` at all finite places `v`. For a finite set `Σ` of finite places the module defines
two subgroups of `G(𝔸_F)`:

* `tail U Σ`: the adelic points whose component at every finite place `v ∉ Σ` lies in `U v`;
* `compactTail U Σ`: the adelic points with trivial archimedean component, trivial component
  at each place of `Σ`, and component in `U v` at every finite place `v ∉ Σ`. It is the
  coordinate subgroup (`CoordinateCompactAssembly.coordinateSubgroup`) cut out by the local
  subgroups `compactTailLocal U Σ`.

`mem_compactTail` unfolds membership, using `infinite_eq_one_iff`: the archimedean component
is trivial exactly when every infinite-place component is trivial. The compact tails decrease
as `Σ` grows (`compactTail_anti`) and lie in the tails (`compactTail_le_tail`); the tails
increase with `Σ` (`tail_mono`).

## Compactness and shrinking

When every `U v` is compact and the family `v ↦ U v` (extended by `⊤` at the infinite places,
`extendFinite`) is uniformly integral, `compactTail U Σ` is compact (`isCompact_compactTail`).
The proof changes the uniformly integral family at finitely many places
(`IsUniformlyIntegral.of_eventuallyEq`) and applies the compact product lift
(`IsUniformlyIntegral.compactProductLift`) to the coordinate subgroup.

Under the same hypotheses every neighbourhood of `1` contains some `compactTail U Σ`
(`exists_compactTail_subset`). The sets `compactTail U Σ \ O`, for an open `O ∋ 1`, are closed
in the compact set `compactTail U ∅`, form a directed family and have empty intersection,
since an adelic point `g ≠ 1` has a nontrivial component at some place, which either is
archimedean or lies in `Σ = {v}`. Hence one of them is empty.

## Openness

The tails are closed (`isClosed_tail`). Assume now that `G` is locally of finite type over `F`
(`LocallyOfFiniteType G.X.hom`) and that every adelic point has its components in `U v` at
all but finitely many finite places. Then the countably many tails cover `G(𝔸_F)`. For `G`
locally of finite type, `G(𝔸_F)` is Polish (the Library module `AdelicGroupPolish`), hence a
Baire space, so some tail has nonempty interior and is then an open subgroup. Removing one place from `Σ` intersects the tail with one open preimage
(`tail_erase_eq`), so `tail U ∅` is open, and every tail contains it; thus every tail is open
(`isOpen_tail`).
