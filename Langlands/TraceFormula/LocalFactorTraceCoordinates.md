# Character traces of local factors in matrix coordinates

## Setting

Let `G` and `M` be Hausdorff, locally compact, totally disconnected topological groups
with their Borel σ-algebras, and let `d : G ≃ M` be an isomorphism of topological
groups. In the application `G` is a group of local points of a group scheme and `M` a
matrix group. Let `m` be a Haar measure on `M` and `ν = (d⁻¹)_* m` its pushforward to
`G`, which is a Haar measure on `G`.

Let `ρ` be a complex representation of `G` and `π` a complex representation of `M`, both
admissible (`IsAdmissible`). Admissibility is what makes the operators of test functions
of finite rank, so that the traces below are defined. The tests are Schwartz–Bruhat
functions, meaning compactly supported locally constant complex functions; for such a
function `f` on `M`, its pullback `f ∘ d` is a Schwartz–Bruhat function on `G`.
`Character.distribution` is the trace of the operator of a test for a given Haar
measure, and `twistedDistribution` is the trace of that operator composed with a given
linear map.

## Ordinary traces

`localFactor_distribution_eq`: if `E` is an equivalence of representations of `G`
between `π ∘ d` and `ρ`, then for every Schwartz–Bruhat function `f` on `M`

`tr ρ(f ∘ d)` (for `ν`) `= tr π(f)` (for `m`).

## Twisted traces

`LocalFactorTwistedTraceCoordinatesStatement d m ρ hρ π hπ` says: if `π ∘ d` and `ρ` are
equivalent representations of `G`, then for all group automorphisms `θ` of `G` and `η`
of `M` with `d ∘ θ = η ∘ d`, and for every chosen intertwining isomorphism `A` from `ρ`
to `ρ ∘ θ`, there is an intertwining isomorphism `B` from `π` to `π ∘ η` such that for
every Schwartz–Bruhat function `f` on `M`

`tr(ρ(f ∘ d) A)` (for `ν`) `= tr(π(f) B)` (for `m`).

`localFactorWeightedTraceCoordinates` uses the same representation equivalence for a character `ω` of `M`. A nonzero endomorphism `A` of `ρ` satisfying `ρ(g) A = ω(d g) A ρ(g)` is conjugated to a nonzero endomorphism `B` of `π` satisfying `π(y) B = ω(y) B π(y)`. The twisted traces agree on the same pair of tests with the same Haar measures. For both twisted identities, `localFactor_twistedDistribution_conj` gives the trace transport for conjugate endomorphisms.

The theorem `localFactorTwistedTraceCoordinates` proves it, with `B = E⁻¹ A E` the
conjugate of `A` by the equivalence `E` of the hypothesis.

## Proof

The compatibility `d ∘ θ = η ∘ d` and the intertwining properties of `E` and `A` show
that `E⁻¹ A E` intertwines `π` with `π ∘ η`. The representation `π ∘ d` of `G` is
admissible (`isAdmissible_comp_continuousMulEquiv`). Traces of finite-rank operators are
invariant under conjugation by `E`, which replaces `ρ` and `A` by `π ∘ d` and `B`
(`Character.distribution_eq_of_equivariant`, `twistedDistribution_eq_of_equivalent`).
Change of variables along `d` (`distribution_comp_equiv`,
`twistedDistribution_comp_equiv`) then passes from `π ∘ d` on `G` to `π` on `M`: the
pushforward of `ν` by `d` is the original measure `m`, and the pullback of `f ∘ d` by
`d⁻¹` is the original test `f`.

These equalities allow local trace factors given on scheme local points to be read in
matrix coordinates with the Haar measure `m`.
