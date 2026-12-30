# Outside sums on norm-one sections over the rationals

Take the diagonal torus of $\mathrm{SL}_2$ over $\mathbb Q$, a compact
test datum $A$ with $A.K$ maximal compact, a Haar measure $dg$ on the
norm-one ambient group and a torus `DiscreteComponent` $D$. For
$f\in A.\mathrm{normOne}$, `Upper.sectionTerm` assigns to a radius $t$,
a class $\pi$ in the support at $t$ and $x\in\mathrm{axis}\cap L^\perp$
the product
\[
 a_{\rm disc}(\pi)\,r(t,\pi,x)\,
 \operatorname{tr}\bigl(\mathrm{discreteSections}(\pi,x)(f)\bigr).
\]
The section action uses $dg$. The class lies in the torus main term by
`occurs_main`. The operator is trace class by `discreteSections_traceClass`.

For an ordinary test $a$ restricting to $f$, `sectionTerm_eq` identifies
this function with `principalTerm` at $ca$, where $c$ is `ambientScale`.
Indeed, `principalOp_smul` moves the factor into the test by linearity of
the vector integral. The resulting operator equals the one on norm-one
sections by `discreteSections_action`. Such a lift exists by surjectivity
of `toNormOne`, and the definition of the summand uses only $f$.

The comparison transfers the results of `OutsideSplitPrincipalSum`.
For any scalar weight and any measure on the parameter space,
`sectionTerm_hasSum` groups the integrated terms by radius. For additive
Haar measure and $L$ a Levi space, `sectionTerm_absolute` gives termwise
integrability for `radiusWeight`, summability of the integrals of the
norms over all radius-class pairs, integrability of the sum and exchange
of sum and integral. Given finite sets of finite places $V\subseteq T$,
`sectionChange_absolute` gives these properties for each `changeWeight`
indexed by two Levi spaces in the subsystem at $L$. `sectionTerm_split`
equates the total at $V$ to the finite double sum of the corresponding
change terms.

This specializes the outside coefficient calculation associated with
Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.10)
and Lemma 3.2, to scalar weights times these induced traces. The result
concerns the specified torus contribution.
