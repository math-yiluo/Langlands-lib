# Compatible based sections of covering torsors

## Based sections

`exists_basedCoveringSection` states the following. Let `A` be contractible
and `p : E → A` a surjective covering map. Let `G` act on `E` by
homeomorphisms preserving the fibres, transitively on each fibre. Then for
every point `e` over `a` there is a continuous section `s` with `p ∘ s = id`
and `s a = e`. The proof lifts the identity of `A` with
`exists_coveringLift_of_contractible` (module
`Langlands.Topology.CoveringContractibleLift`). It then translates the lift by
the group element carrying its value at `a` to `e`.

## Towers of coverings

Let `T : I ⥤ TopCat` be a diagram over a category `I`, and `q` a natural
transformation from `T` to the constant diagram at `A` whose components are
covering maps. Let `e₀ i` be points over `a` that are compatible with the
transition maps, and `hs` a choice, for each `i`, of the existence of a
section through `e₀ i`. `coveringSections a T q e₀ hs i` chooses such a
section. `coveringSections_proj` and `coveringSections_base` record that it
is a section and passes through `e₀ i`.

`coveringSections_naturality` states that the chosen sections commute with
every transition map `T.map f`. Here `A` is contractible, hence preconnected.
Both `T.map f ∘ s_i` and `s_j` lift the identity of `A` through `q.app j` and
agree at `a`. They are therefore equal by uniqueness of lifts through a
covering map on a preconnected space (`IsCoveringMap.eq_of_comp_eq`).
