# Concordant unit tests outside a level above which the extension is unramified

Module `Langlands.TraceFormula.UnramifiedUnitConcordanceAtLevel` gives the unit
concordance of `UnitConcordanceOutsideLevel` at a prescribed finite level, and
names the finite set of ramified places.

## Declarations

Throughout, `K` and `L` are number fields with `L` a finite-dimensional
`K`-algebra, `r : ℕ`, `σ : L ≃ₐ[K] L` and `l : ℕ`.

* `unitConcordanceOutsideLevel_of_unramified`: if `IsCyclicAlgebra σ l` and
  `s` is a finite set of finite places of `K` such that every place `q` of `L`
  above every finite place `v ∉ s` has ramification index one
  (`q.1.asIdeal.ramificationIdx (𝓞 K) = 1`), then
  `UnitConcordanceOutsideLevel K L r s σ l` holds: at every finite place outside
  `s`, the indicator of the integral subgroup of `GL_{r+1}(L ⊗_K K_v)` and the
  indicator of the integral subgroup of `GL_{r+1}(K_v)` are concordant for the
  twist `localGalois K L σ` of order `l`, whenever the two Haar measures give
  these integral subgroups mass one.
* `ramifiedFinitePlaces K L`: the finite set of finite places `v` of `K` such
  that some place of `L` above `v` has ramification index different from one.
  It is finite by `eventually_ramificationIdx_eq_one`.
* `ramificationIdx_eq_one_of_notMem_union_ramified`: for every finite set `s`
  and every finite place `v ∉ s ∪ ramifiedFinitePlaces K L`, every place of `L`
  above `v` has ramification index one. Thus `s ∪ ramifiedFinitePlaces K L`
  satisfies the hypothesis of `unitConcordanceOutsideLevel_of_unramified`.
* `notMem_union_ramified`: conversely, a finite place `v ∉ s` above which every
  place of `L` has ramification index one lies outside
  `s ∪ ramifiedFinitePlaces K L`.

## Proof

The local argument is the one of `Langlands.TraceFormula.UnramifiedUnitConcordanceLevel`,
whose local lemmas are private there and are repeated here. At a finite place
`v` with every place above it unramified, the lower integral subgroup is the
canonical spherical subgroup (`FiniteAdelicGL.localIntegral_eq_sphericalSubgroup`).
Uniqueness of Haar measure with mass one on it identifies the lower Haar measure
with `sphericalHaar`, and the zero diagonal index in the spherical Hecke algebra
gives the integral indicator (`standardHeckeElement_zero`). The unramified
fundamental lemma for the unit element, in the form
`localUnramifiedUnitConcordance`, then gives the concordance for the
coefficient topology of `CompletionPadic.padicField v`, and
`CompletionPadic.completion_topology_eq` transports it to the completion
topology used in the adelic tests. The two finiteness lemmas unfold the
definition of `ramifiedFinitePlaces` through `Set.Finite.mem_toFinset`.

## Origin

`UnramifiedUnitConcordanceLevelStatement` (in
`Langlands.TraceFormula.UnramifiedUnitConcordanceLevel`) enlarges a given level
by the ramified places and states only that some enlargement works. Here the
level is prescribed, with the unramifiedness outside it as hypothesis; its proof
of the unramified case is the same. In Arthur–Clozel, *Simple Algebras, Base
Change, and the Advanced Theory of the Trace Formula* (Annals of Mathematics
Studies 120, 1989), Chapter I, §6.3 (printed pp. 54–55), the finite set of
places outside which the test functions are unramified contains the places
where the cyclic extension ramifies. In the Library's comparisons the matched
tests at the finite places outside the level are the normalized indicators of
the integral subgroups, matched by the fundamental lemma for the unit element.
