# Spherical weights of a restricted product of local twisted traces

## Setting

The statement `RestrictedSphericalTraceWeightsStatement` is about a family of
local groups and one abstract global relation. Its data, in four universes
(for the index type, the global set, the groups and the representation
spaces), are the following.

* An index type `ι` with decidable equality and an arbitrary type `A` with
  maps `coord p : A → G p`, a function `w : A → ℂ` and an arbitrary relation
  `Q` between functions `A → ℂ` and complex numbers. No structure on `A` and
  no property of `Q` other than the factorization hypothesis below is
  assumed.
* For each index `p`, a topological group `G p` that is Hausdorff, locally
  compact and totally disconnected, with a Borel measurable structure and a
  Haar measure `μ p`.
* For each `p`, a complex representation `ρ p` of `G p` on a vector space
  `V p` with an admissibility witness `hρ p` (smooth, with finite-dimensional
  fixed vectors under every open subgroup), an open subgroup `U p` of `G p`
  that is compact, and an arbitrary linear endomorphism `T p` of `V p`. No
  intertwining property of `T p` is assumed.
* A finite set `Ebad` of indices and a complex number `c`.

The twisted trace `twistedDistribution (μ p) (ρ p) (hρ p) (T p) f` of a
Schwartz–Bruhat function `f` on `G p` is the trace of the finite-rank
operator \(\rho_p(f)\circ T_p\). The restricted test function
`restrictedTest coord U ev w places fs` of the module
`Langlands.TraceFormula.RestrictedTraceSphericalPadding`, here with `ev` the
evaluation of Schwartz–Bruhat functions, is
\[a\mapsto w(a)\cdot\prod_{p\in\mathrm{places}} fs_p(\mathrm{coord}_p\,a)\cdot
\mathbf 1\bigl[\forall v\notin\mathrm{places},\ \mathrm{coord}_v\,a\in U_v\bigr].\]

## Hypotheses

1. For every `p ∉ Ebad`: the measure `μ p (U p)` is one, the space of
   `U p`-fixed vectors of `ρ p` has dimension one, and `T p` fixes every
   `U p`-fixed vector.
2. Factorization: for every finite set `places ⊇ Ebad` and every family `fs`
   of Schwartz–Bruhat functions indexed by `places`, the relation `Q` holds
   between the restricted test function of `fs` and
   \[c\cdot\prod_{p\in\mathrm{places}}
     \operatorname{tr}\bigl(\rho_p(fs_p)\circ T_p\bigr).\]
3. `B` is a finite set of indices with `μ p (U p) = 1` for every `p ∉ B`.
4. For every `p` there is a function `χ p` from the corner Hecke algebra
   `HeckeAlgebra.Corner (μ p) (U p) (hU p)` of `U p`-bi-invariant functions
   to `ℂ` such that, for every `p ∉ B`, every corner element `h` acts on the
   `U p`-fixed vectors of `ρ p` (`cornerAction`) as multiplication by
   `χ p h`. Nothing is assumed about `χ p` for `p ∈ B`, and `χ p` is not
   assumed to be additive or multiplicative.

## Conclusion

For every finite set `S` disjoint from `B`, every family `fs` of
Schwartz–Bruhat functions indexed by `B` and every choice of corner elements
`h p`, let the family on `B ∪ S` be `fs` on `B` and the Schwartz–Bruhat
function underlying `h p` (`HeckeAlgebra.Corner.toHeckeAlgebra`) at each
`p ∈ S`; it is written with `padFamily`. Then `Q` holds between the
restricted test function of this family on `B ∪ S` and
\[c\cdot\prod_{p\in \mathrm{Ebad}\setminus B}
   \operatorname{tr}\bigl(\rho_p(\mathbf 1_{U_p})\circ T_p\bigr)\cdot
  \prod_{p\in B}\operatorname{tr}\bigl(\rho_p(fs_p)\circ T_p\bigr)\cdot
  \prod_{p\in S}\chi_p(h_p).\]
The first two factors do not depend on `S` or on the elements `h p`, and
`Ebad` need not be contained in `B ∪ S`.

For `T p = 1` the local factors are the ordinary character distributions, by
`twistedDistribution_one`, and hypothesis 1 then asks only for measure one
and a line of fixed vectors.

## Proof

`restrictedSphericalTraceWeights` proves the statement by applying
`restrictedTraceSphericalPadding` (module
`Langlands.TraceFormula.RestrictedTraceSphericalPadding`) with local tests the
Schwartz–Bruhat functions, default test the indicator
`TestFunction.subgroupIndicator (U p)` of `U p`, local value `D p` the
twisted trace, unit value `m p` the twisted trace of the indicator, and
embedded elements the corner Hecke elements. Its two local hypotheses come
from `unitTwistedTrace` (module `Langlands.BaseChange.UnitTwistedTrace`).

* For `p ∉ Ebad`, the first part of `unitTwistedTrace` gives
  \(m_p=\mu_p(U_p)\cdot\dim V_p^{U_p}\), which is one by hypothesis 1.
* For `p ∉ B` and a corner element `h`, the second part gives
  \(\operatorname{tr}(\rho_p(h)\circ T_p)=\chi_p(h)\,\mu_p(U_p)^{-1}m_p\),
  which is \(\chi_p(h)\,m_p\) by hypothesis 3.

## Use and provenance

The statement is internal; it is not taken from a source. Its shape is that
of the trace clauses of
`GroupSchemeCuspidalRestrictedTraceFactorizationStatement`, in which a
cuspidal summand has a trace factorization for the finite sets of places
containing an exceptional set that depends on the summand. Taking `Q f t` to
say that the operator of `f` on the summand has trace `t` gives each summand
one coefficient for all finite spherical variations outside `B`: the
exceptional places outside `B` contribute only the traces of the indicators
of the subgroups `U p`. This is the uniformity in the set of places used to
separate Hecke eigenvalues in Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §6.3,
printed pp. 55–57. This module does not construct that instance.
