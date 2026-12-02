# The sum of the traces of a family of summands at Hecke tests

Let `F` be a number field, `G` a connected reductive group over `F` whose local points at the
finite places are totally disconnected, `U p` compact open subgroups of the `G(F_p)`, `μp p`
Haar measures on the `G(F_p)` and `μinf` a Haar measure on the archimedean points `G(F_∞)`.
Let `R` be the right regular representation of `G(𝔸_F)` on the canonical `L²([G])`.

Let `P i` (`i : I`) be a family of closed subspaces of `L²([G])`, each with factorization data
`D i : SummandFactorization hG U hU μp μinf (P i)`: local components `ρ_{i,p}` with
distribution characters `Θ_{i,p}`, an archimedean component `σ_i`, a constant `c_i`, and, when
the `U p`-fixed vectors of `ρ_{i,p}` form a line, the character `χ_{i,p}`
(`SummandFactorization.heckeCharacter`) by which the Hecke algebra of `U p` acts on that line.

## `hasSum_summandTraces_heckeTests`

Let `T₀ ⊆ S` be finite sets of finite places such that for every `p ∉ T₀`

* `μp p (U p) = 1`, and
* for every `i` the space of `U p`-fixed vectors of `ρ_{i,p}` has dimension `0` or `1`.

Let `h p` be elements of the Hecke algebras of the `U p`, let `f_∞` be an integrable function
on `G(F_∞)` such that every `σ_i(f_∞)` is of trace class, let `fs p` be locally constant
compactly supported functions on the `G(F_p)` with `fs p` the function of `h p` for
`p ∈ S \ T₀`, and let `f` be the restricted tensor product

`f(x) = f_∞(x_∞) ∏_{p ∈ S} fs p (x_p)` if `x_p ∈ U p` for all `p ∉ S`, and `f(x) = 0` otherwise.

Suppose `f` is integrable, the compression of `R(f)` to every `P i` is of trace class, and the
family of the traces of these compressions has sum `t`. Then the family

`c_i · tr σ_i(f_∞) · ∏_{p ∈ T₀} Θ_{i,p}(fs p) · ∏_{p ∈ S \ T₀} χ_{i,p}(h p)`,

indexed by the `i` such that `ρ_{i,p}` has a line of `U p`-fixed vectors for every `p ∉ T₀`,
has sum `t`.

### Proof

By `SummandFactorization.operatorTrace_compression_heckeTests` the trace of the compression of
`R(f)` to `P i` equals the displayed product when `ρ_{i,p}` has a line of fixed vectors at
every `p ∉ T₀`, and equals `0` otherwise. So the family of traces is supported on the indices
of the first kind, and a family has the same sum as its restriction to a set containing its
support (`hasSum_subtype_iff_of_support_subset`).

In applications the family `P i` is a decomposition of `L²([G])`, or of its cuspidal part,
into irreducible summands, `t = tr R(f)`, and the hypothesis on the sum of the traces of the
compressions is the spectral expansion of `tr R(f)`.

## `heckeTestFamily` and `hasSum_summandTraces_heckeTestFamily`

For a finite set `T₀` of finite places, local test functions `fs₀ p` and Hecke elements `h x`
indexed by the finite places `x ∉ T₀`, `heckeTestFamily U hU μp T₀ fs₀ h` is the family of local
test functions equal to `fs₀ p` at `p ∈ T₀` (`heckeTestFamily_of_mem`) and to the function of
`h p` at `p ∉ T₀` (`heckeTestFamily_of_notMem`).

`hasSum_summandTraces_heckeTestFamily` is the form of `hasSum_summandTraces_heckeTests` used
for the separation of Hecke characters. Let `T` be a finite set of finite places off `T₀`
(a `Finset` of the subtype of places not in `T₀`), `S = T₀ ∪ T`, and let `f` be the restricted
tensor product with archimedean factor `f_∞`, local factors `heckeTestFamily … p` at `p ∈ S`
and the indicator functions of the `U p` at `p ∉ S`. Under the hypotheses of
`hasSum_summandTraces_heckeTests` on `T₀`, on `f_∞` and on the traces of the compressions, the
family

`c_i · tr σ_i(f_∞) · ∏_{p ∈ T₀} Θ_{i,p}(fs₀ p) · ∏_{x ∈ T} χ_{i,x}(h x)`,

indexed by the `i` with a line of `U p`-fixed vectors at every `p ∉ T₀`, has sum `t`.

It follows from `hasSum_summandTraces_heckeTests` applied to `S` and the Hecke elements
extended by `0` to the places of `T₀`: at `p ∈ T₀` the test function is `fs₀ p`, and the
places of `S \ T₀` are in bijection with `T`.
