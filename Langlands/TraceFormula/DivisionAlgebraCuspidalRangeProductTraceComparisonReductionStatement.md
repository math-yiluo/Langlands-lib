# The trace comparison for restricted products with a cuspidal factor, from its two inputs

`Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonReductionStatement`
is the implication

`DivisionAlgebraCuspidalSimpleTraceComparisonStatement →
 DivisionAlgebraRestrictedTestRegularityStatement →
 DivisionAlgebraCuspidalRangeProductTraceComparisonStatement`.

The module states the implication and does not prove it.

## The two premises

- `DivisionAlgebraCuspidalSimpleTraceComparisonStatement` concerns a central division algebra
  `A` of dimension `n²` over a number field `F`, the group `G = GL_n` and the unit group `G'`
  of `A`. The split test `f` is a finite sum of tensors of a smooth compactly supported
  archimedean kernel and a compactly supported locally constant finite function. For each
  summand the integrals of the finite factor over the two-block unipotent subgroups at one
  finite place vanish after all translations, and at a common finite place the support of
  every summand is regular elliptic. The test `f'` on `G'(𝔸)` is an adelic test function.
  Three conditions relate the canonical averages `f¹`, `f'¹` on the norm-one groups: `f'¹`
  vanishes on the conjugates of rational points with inseparable reduced characteristic
  polynomial; at rational points `r`, `r'` with `r` regular elliptic and the characteristic
  polynomial of `r` equal to the reduced characteristic polynomial of `r'`, the orbital
  integrals of `f¹` and `f'¹` agree for compatible measures giving equal covolumes to the
  rational centralizers; and the orbital integrals of `f¹` vanish at the regular elliptic
  rational points whose characteristic polynomial does not occur in `A`. The conclusion is
  that both tests are integrable and that the canonical integrated actions on the two full
  quotient `L²` spaces are trace class with equal traces.
- `DivisionAlgebraRestrictedTestRegularityStatement` concerns the unit group `G'` of a
  finite-dimensional algebra and a family `U'` of subgroups of its local points with three
  properties: the family is uniformly integral (`IsUniformlyIntegral`); `U' p` is compact and
  open at every finite place `p`; and for every adelic point `x` of `G'`, the component `x_p`
  belongs to `U' p` for all but finitely many finite places `p`. Under these hypotheses a
  restricted product (`IsAdelicInfiniteFactorization`) made of a smooth compactly supported
  kernel on `GL_n(F_∞)` read in a matrix chart at infinity, of locally constant compactly
  supported functions at the places of a finite set `S` and of the indicators of the `U' p`
  outside `S`, is an adelic test function. The third property is independent of the other
  two and cannot be omitted: for the idèles of `ℚ` and `U' p = 1 + pℤ_p`, the first two hold,
  and the restricted product with `S` empty and an archimedean kernel that does not vanish
  at `1` is not continuous at the identity, since it vanishes at the idèles with component
  `-1` at one odd prime and `1` elsewhere, which converge to the identity.

## The conclusion

`DivisionAlgebraCuspidalRangeProductTraceComparisonStatement` concerns an algebra `A` that is
a division algebra at two finite places `p₁ ≠ p₂` and splits at all other places. It
produces a finite set `S₀` of places, charts, a family `U'` of subgroups of the local points
of `G'` and a constant `c > 0`. The family `U'` is uniformly integral, compact and open at
every finite place, and every adelic point `x` of `G'` has its component `x_p` in `U' p` for
all but finitely many finite places `p`; these are the three properties required by the
regularity premise. For restricted products `f` on `GL_n(𝔸)` and `f'` on `G'(𝔸)`
with the same factors in the split charts, with matching factors (`AreMatching`) at `p₁` and
`p₂`, with a split factor at `p₁` having vanishing constant terms and with regular elliptic
support at `p₂`, both are adelic test functions, the canonical integrated actions are trace
class, `tr R'(f') = c · tr R(f)`, and the image of `R(f)` is cuspidal.

## Why the implication holds

The restricted product `f` is one tensor, so the first premise applies to `f` and to a
constant multiple of `f'` once its three orbital conditions are verified. In the product
coordinates of the norm-one groups given by the two division places, the orbital integral of
a restricted product at a rational point is governed by the local orbital integrals at `p₁`
and `p₂` and by a factor away from these places, on which the two adelic groups are
identified by the charts. Matching of the local factors gives the equality of the orbital
integrals at corresponding rational points up to one positive constant, which depends only
on the Haar measures and the charts; the constant `c` of the conclusion is its inverse. The
vanishing at rational points that do not come from `A` holds because such a point fails to
be elliptic at `p₁` or `p₂`, where the local orbital integrals vanish off the elliptic set.
The second premise is applied to the family `U'` produced by the conclusion, which satisfies
uniform integrality, compact openness and the eventual membership of every adelic point, and
to the local factors of `f'`, which are locally constant and compactly supported because
they are Schwartz–Bruhat functions read in the charts; it gives the regularity of `f'`. The
cuspidality of the image of `R(f)` comes from the vanishing constant terms at `p₁`.

## Sources

- Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*,
  1984, §B.1.a and §B.2.a (printed pp. 78 and 83): the comparison of the global traces of
  locally corresponding tests, and the local correspondence as equality of orbital integrals
  for associated centralizer measures.
- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, 1989, Chapter 1, §4 (printed pp. 42–44), equations (4.4)–(4.6): global orbital
  integrals of product tests as products of local orbital integrals for product measures,
  and the resulting global trace identity with one constant. The book treats twisted cyclic
  base change; the same product-measure argument applies to the untwisted comparison with a
  division algebra.
