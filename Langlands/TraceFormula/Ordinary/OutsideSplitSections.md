# Induction from the norm-one diagonal torus of SL₂

Let $F$ be a number field, $G=\mathrm{SL}_2$ and $M$ its split diagonal
torus. Fix `TestCompacts` $C$ for $G$ with $C.K$ maximal compact. Suppose
$\pi$ is a unitary class of $M(\mathbb A_F)^1$ in the range of `classOf`
for the torus `mainTerm`. Write $\chi$ for `discreteCharacter` of this
class. For each real twist parameter $x$, `Upper.discreteSections` gives
`InducingSections` for the diagonal map on norm-one points and $\pi$.

On $M(\mathbb A_F)^1$ the character logarithm vanishes, so both the
half modulus and the twisting character are one. Thus `principalWeight`
restricts to $\chi$. The canonical projection back to norm-one points
fixes this subgroup. Applying `discreteCharacter_action` there gives the
required scalar action on every vector of the chosen irreducible model.
`InducingKernel.realization` now supplies the dense sections in the
principal series compact picture. Pulling them back by `ambientEquiv`
uses `testChart_embed` to identify the inducing map with the actual
norm-one diagonal map.

Let $dg$ be any Haar measure on $G(\mathbb A_F)^1$ and $c$ the factor
`ambientScale` comparing its pushforward with the ambient Haar measure.
For $f\in C.\mathrm{ordinary}.\mathrm{space}$, `discreteSections_action`
identifies the integrated action on the restriction of $f$ with $c$ times
`principalOp` on $f$. This uses `pullback_action_haar` and
`realization_action`. By `principalOp_trace` and `principalOp_character`,
`discreteSections_trace` gives trace class and the trace
\[
 c\,\mathrm{testTransform}(\chi,f_M,x),
\]
where $f_M$ is the normalized constant term in the upper Iwasawa chart
with the indicated Haar measures and scalar one. Every norm-one test
is the restriction of an ordinary one, giving `discreteSections_traceClass`.

This derives the section model for the split example of induction paired
with the outside factors in Arthur, *A stable trace formula I. General
expansions*, §3, (3.7)–(3.10), Lemma 3.2 and the discussion of induction
on p. 45. The result computes the unweighted induced test action and its
trace. It does not construct an intertwining weight operator.
