# Integrating the split chamber trace at one radius

This is the split $\mathrm{SL}_2$ calculation for the outside factors of
Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.10)
and Lemma 3.2, as used when regrouping the spectral terms in (3.14)–(3.15).
It treats one radius over a number field. Both the mixed expression and
its Levi pieces are integrated over the full twist axis
$X=\mathfrak a_M\cap 0^\perp$ with the same additive Haar measure.

For a norm-one test $f$, `sectionVisibleAt` consists of the supported
classes $p$ for which the test action is nonzero at some twist. Assume a
cocharacter basis for the discrete data and the maximal compact hypotheses
of `finite_sectionVisibleAt`. The visible set is then finite. The union
of the ramified places of its characters is finite too. Thus
`exists_visible_level` enlarges any prescribed set of finite places to
one outside which all these characters are unramified.

`RadiusOperators` supplies a chamber operator family $T_{p,x}$ on the
induced sections at every class and twist. `HasSectionRaysAt` asks for
`SectionRays` with conull domain for each visible class and Levi. This
includes the finite matrix family condition and the forward intertwining
comparisons of `OutsideSplitForward`. There is no common exceptional set
hypothesis. The results here are conditional on these comparisons and
do not construct the global intertwining operators.

For Levi $U$, `mixedAtPiece` is

$$
a_{\rm disc}(p)\,r_U(p,x)\,
\operatorname{tr}\bigl(W_U(T_{p,x}) A_{p,x}(f)\bigr).
$$

Here $r_U$ is `axisCoefficient`, $W_U$ is `chamberAtWeight` on the finite
test block and $A_{p,x}$ is the induced action. `integrable_mixedAtPiece`
uses `outsideAt_axis_estimate` and `integrable_weightedTrace` for the
controlled `rayWeight`. On the conull domain this weight equals the
uncut chamber weight. Integrability transfers by almost-everywhere equality.

Suppose $V$ contains the ramified places of all visible characters.
`ae_mixedAtTerm_eq` identifies `mixedAtTerm`, the discrete coefficient
times the mixed trace limit, with the sum of the Levi pieces almost
everywhere for each class. On a visible class the ray data for the
ambient group give the test families needed by `ae_mixedTrace_eq`.
On every other class the test action vanishes for all twists, so both
the mixed limit and every Levi piece vanish.

`mixedAtPiece_absolute` and `mixedAt_absolute` give integrability for
each class, summability of the integrals of the norms, and exchange of
the class sum with integration. The proof reduces the class sum to the
finite visible set. `mixedAtPairing_split` integrates the almost-everywhere
identity using integrability of the pieces and exchanges the two finite
sums. It expresses `mixedAtPairing` as the sum over the Levis of the
corresponding `weightedAtPairing` values.
