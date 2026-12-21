# Invariant spectral descent on central level tests

For a fixed family of levels and character data, `invariantCharacterLinear`
packages the recursion of `InvariantCharacter` as a complex linear form on
`L.Tests N`. Induction on the upper Levi proves compatibility with
$c f+g$ because each lift to a smaller Levi is linear. A character indexed
by a Levi outside $N$ is zero by convention.

The remaining results implement the descent step in Arthur, *A stable
trace formula I. General expansions and asymptotic formulae*, §3, pp. 38–39,
46 and 49–50, equations (3.13), (3.15) and (3.16). Take a measure on the
unitary classes of each Levi with the specified central character and a
complex coefficient $a^M$ on these classes. At a fixed radius assume

* integrability of $a^M(\pi)J_M^N(\pi,f)$ for every $M\subseteq N$ and
  every test on $N$,
* the expansion (3.15) for the projected $J_t^N$ on each of these test
  spaces, with the same measures and coefficients when $N$ varies.

`integrable_invariantCharacterOn` and `integrable_norm_invariantCharacter`
use the first input alone. They apply the finite descent on integrable
functions of `SpectralDescent` and take norms. With both inputs,
`invariantAt_expansion` applies `spectralDescent` with the very lifts used
in the definition of `invariantAt`. Thus the final coefficient of the
integral for $M$ is $|W_0^M|/|W_0^G|$.

`invariantAt_split` separates `unitaryContribution`, the term $M=G$,
using the diagonal character identity and the unit Weyl weight. This
integrates the **full** coefficient against the ordinary trace, so it can
include contributions induced from proper Levis. If almost every class at
each proper Levi lies among the trace coordinates, the proper terms vanish
by the character recursion (`invariantAt_of_ae_coordinate`). This last
hypothesis is an extra restriction. The module does not establish the
analytic inputs or identify a particular measure or coefficient.
