# Change of places under the split torus integral

This is an application of the outside coefficient splitting associated with
Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and Lemma 3.2, to a
single orbit on the split diagonal Levi of $\mathrm{SL}_2$. The integral
`testIntegral` pairs `outsideAt` with `testTransform` on the quotient
$X_L=\mathfrak a\cap L^\perp$ in real coordinates. It takes an arbitrary
measure there. The convergence and splitting results use an additive Haar
measure and a character attached to a class in the support of a discrete
component at a fixed radius. The full adelic test on the Levi is smooth and
compactly supported.

Let $V\subseteq T$ be the exceptional sets of finite places. Write $r_T$
for `outsideAt` at $T$ and $c_{V,T}$ for `correctionAt` on $T\setminus V$.
For Levi spaces $M,B$ of the root subsystem at $L$, `changeTerm` is

$$
d^L(M,B)\,r_T(x,M)\,c_{V,T}(x,B), \qquad x\in X_L.
$$

For a unitary character unramified outside $V$, `outsideAt_values` and
`correctionAt_values` express the two factors by evaluating the determinant
coefficients on the projections to $X_M$ and $X_B$. Indeed the axis twist
and the radical subgroups are unchanged by rebasing. The translation
identities for the two class values then apply, since pairing with the
axis weight recovers the real parameter.

`changeTerm_estimate` applies `estimate_summand` using $L\le M,B$. When the
measure factor is nonzero, the joint projection is an isomorphism. The two
estimates used here are `normalizing_estimate`, via the determinant comparison,
and `finiteDeterminants_estimate`. If the character is ramified outside $V$,
the correction vanishes, even when the ramification lies inside $T$.

`integrable_changeTerm` uses the rapid decay of the height pairing to obtain
absolute integrability after multiplication by the test transform. Finally
`testIntegral_split` expands `outsideAt_split` and interchanges each of the
two finite sums with the integral using that integrability. The original
integrand is integrable by `integrable_outsideAt`. These assertions are
per orbit and give no bound on the sum over discrete classes.
