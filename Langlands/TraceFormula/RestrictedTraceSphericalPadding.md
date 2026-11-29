# Padding a restricted trace factorization with unit tests

This module is elementary finite-product algebra. It has no analytic or
arithmetic hypotheses: places form an arbitrary type `ι` with decidable
equality, the global object is an arbitrary type `A` with a coordinate map
`coord p : A → X p` for each place, `U p` is an arbitrary subset of `X p`,
and local tests at `p` form an arbitrary type `T p` with an evaluation
`ev p : T p → X p → ℂ`.

## Definitions

`restrictedTest coord U ev w places fs` is the function on `A`
\[g\mapsto w(g)\cdot\prod_{p\in\mathrm{places}} \mathrm{ev}_p(fs_p)(g_p)\cdot
\mathbf 1\bigl[\forall v\notin\mathrm{places},\ g_v\in U_v\bigr],\]
for a weight `w : A → ℂ`, a finite set `places` and a family `fs` of local
tests indexed by `places`. Its shape is that of the test function in the
trace clauses of `GroupSchemeCuspidalRestrictedTraceFactorizationStatement`,
where `w` is the archimedean factor.

`padFamily dflt places places' fs` is the family indexed by `places'` which
is `fs` at the places of `places` and the default test `dflt p` elsewhere.

## Lemmas

`prod_padFamily`: for `places ⊆ places'` and any local values
`G p : T p → ℂ`, the product of the values of the padded family is the
product over `places` of the values of `fs` times the product over
`places' \ places` of the values of the default tests.

`restrictedTest_padFamily`: assume that every default test evaluates to the
indicator of `U p`. Then for `places ⊆ places'` the restricted test of the
padded family equals the restricted test of `fs`. If a point satisfies the
old tail condition, the new tail condition holds and every added factor is
one. If the old condition fails at a place of `places'`, the added
indicator at that place is zero. If it fails at a place outside `places'`,
both tail indicators are zero.

`restrictedTrace_pad`: let `Q` be any relation between functions on `A`
and complex numbers, `D p : T p → ℂ` local values, `Ebad` a finite set and
`c` a scalar, and assume
`Q (restrictedTest … places fs) (c * ∏ p : places, D p (fs p))` for every
finite `places ⊇ Ebad` and every `fs`. With unit default tests as above,
for every finite set `places` and every `fs`,
\[Q\Bigl(\mathrm{restrictedTest}\ \mathrm{places}\ fs,\;
c\cdot\prod_{p\in\mathrm{places}}D_p(fs_p)\cdot
\prod_{p\in \mathrm{Ebad}\setminus\mathrm{places}}D_p(\mathrm{dflt}_p)\Bigr).\]
The proof pads to `places ∪ Ebad`.

## The statement

`RestrictedTraceSphericalPaddingStatement`, proved by
`restrictedTraceSphericalPadding`, has these hypotheses.

* The default tests evaluate to the indicators of the sets `U p`.
* `Q`, `D`, `Ebad`, `c` satisfy the factorization hypothesis above for all
  finite `places ⊇ Ebad`.
* `B` is a finite set of places and `m : ι → ℂ` with
  `D p (dflt p) = m p` for all `p` and `m p = 1` for `p ∉ Ebad`.
* For every place `p` there are a type `Hk p`, a map
  `emb p : Hk p → T p` and a function `χ p : Hk p → ℂ` with
  `D p (emb p h) = χ p h * m p` for every `p ∉ B` and `h`.

Conclusion: for every finite `S` disjoint from `B`, every family `fs` of
local tests on `B` and every choice `h p ∈ Hk p`, the restricted test on
`B ∪ S` with `fs` on `B` and `emb p (h p)` on `S` is `Q`-related to
\[c\cdot\prod_{p\in \mathrm{Ebad}\setminus B} m_p\cdot
\prod_{p\in B}D_p(fs_p)\cdot\prod_{p\in S}\chi_p(h_p).\]
The coefficient `c * ∏_{p ∈ Ebad \ B} m p` does not depend on `S`, although
`Ebad` need not be contained in `B ∪ S`.

The proof applies `restrictedTrace_pad` to `B ∪ S`. The product over
`B ∪ S` splits by `prod_padFamily` into the product over `B` and the
product of `χ p (h p) * m p` over `S`. Since `m` is one outside `Ebad`,
the product of `m` over `S` is the product over `S ∩ Ebad`, and
`Ebad \ B` is the disjoint union of `Ebad \ (B ∪ S)` and `S ∩ Ebad`.

## Use and provenance

The intended instance takes `Q f t` to be the assertion that the trace of
the operator defined by `f` on a fixed cuspidal summand is `t`, `D p` the
local ordinary or twisted trace of the summand, `U p` the tail compact
open subgroups, `Hk p` a spherical Hecke algebra and `χ p` the scalar by
which it acts on the fixed vectors. The unit trace `m p` is one outside the
exceptional set when the fixed vectors form a line fixed by the twisting
operator, and it vanishes when the local factor has no fixed vectors. The
statement then gives every summand of the cuspidal spectral expansion one
coefficient for all finite spherical variations outside `B`. This is the
uniformity in the finite set of places used to separate Hecke eigenvalues
in Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula* (1989), Chapter 1, §6.3, printed pp. 55–57. The module
itself is internal: it proves only the stated product identities and does
not construct the instance.
