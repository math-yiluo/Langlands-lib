# The twisted elliptic expansion with simultaneous transfer

`EllipticStabilizationStatement` gives the expansion of Labesse, *Stable
twisted trace formula* (2004), Theorem V.4.2, pp. 528–529, with an explicit
compatibility hypothesis for the averaging step. It uses the split
components and the average $f^0$ of p. 521. The rational origin is
quasi-semisimple, the action on the quotient of split components satisfies
`SplitRegular`, and the unitary character $\omega$ is trivial on rational
points. The last condition includes characters trivial on $A_G G(F)$ as
in the discussion on p. 521.

## Transfer and its quantifiers

Fix representatives $Q$ of the elliptic endoscopic pairs with bracket
$\omega$. Fix a test function $f$ and one family $(g_E)_{E\in Q}$ of test
functions on the associated endoscopic spaces. For each $E$, the condition
`OrbitalAverage.MatchesTranslates` requires, for **every** $z\in A_L$,
$$
 O^1_\gamma\bigl(g_E(n_\theta(z)\,\cdot)\bigr)
 = O^{\kappa^*}_{\delta^*}\bigl(f(z\,\cdot)\bigr)
$$
at all the original rational conorms specified by `MatchesAtConorms`.
The same $g_E$ works for every $z$. Only the functions move. In particular,
there is no rationality assertion about $z\delta^*$ or $n_\theta(z)\gamma$.
No existence theorem for transfers is part of this implication.

Definition V.4.1 on p. 528 asks for existence of a rationally matching
function. `OrbitalAverage.at_one` recovers that unaveraged comparison for
the given pair. When $A_L$ is trivial, `OrbitalAverage.of_trivial_centre`
gives the converse. In general the simultaneous comparison is an extra
hypothesis for the proof here.

### Why specifying the family matters

Take the untwisted split torus $G=\mathbb G_m$ over $\mathbb Q$, the
trivial character and $f=0$. In the identity endoscopic space take
$$
 g(x)=b(x_\infty)\,\mathbf 1_{\prod_p\mathbb Z_p^\times}(x_{\rm fin}),
 \qquad 0\le b\in C_c^\infty((2,3)),\quad b\ne 0,
$$
extending $b$ by zero. Take zero on any other summands. On this torus
conjugacy and stable conjugacy are equality, orbital integrals are point
evaluations, every rational point is elliptic modulo the centre and the
identity conorm is the identity. The only rational numbers that are units
at every finite prime are $1$ and $-1$. Thus $g$ vanishes at every rational
point and gives rational matching. But the split component acts through
$\mathbb R_{>0}$ at infinity. In particular
$$
 g^0(1)=\int_{\mathbb R_{>0}} b(t)\,d^\times t>0.
$$
Only $1$ contributes to the averaged rational sum, since $-1$ stays
negative. Its weight is positive. Consequently the proposed identity
cannot hold for **every** family satisfying only the rational equalities.
This observation concerns the quantifier over families. Compatible
transfer exists in this example, since the zero function works for all
translates. The example is an explanation of the hypothesis, outside the
Lean proof.

## Formula and reduction

The assertion includes existence of the measures and representative
systems. The proof of `EndoscopicAutomorphismStatement` used to form the
stable quotients is existentially quantified in the conclusion. For each
choice of normalized measures and representatives the coefficients are
positive. With the simultaneous comparison one obtains
$$
 O^1_\gamma(g_E^0)=c(L,H)O^{\kappa^*}_{\delta^*}(f^0),\qquad
 T_e(f,\omega)=\sum_{E\in Q} a(E)\,ST^E_e(g_E),\qquad
 a(E)=\frac{\tau(L)}{\lambda(E)c(L,H)\tau(H)}.
$$
The stable sum in `EndoscopicExpansion.Identity` ranges over elliptic
stable conorm classes coming from admissible triples, as on p. 528. The
rational sum, each such stable sum and the outer sum are summable. The
range includes singular elliptic terms.

`EllipticStabilization.of_inputs` is a conditional proof. Its `Inputs`
records the earlier geometric, measure and expansion results that remain
necessary. The rational expansion and prestabilization supply the ambient
measures. Endoscopic transport gives representatives, and the conorm,
Tamagawa, split Haar and orbital results supply endoscopic measures.
Positivity also uses the elliptic index and Weyl group results.

For the transfer step `OrbitalAverage.averaged` uses integrability on both
orbit products to apply Fubini. The measured conorm converts the integral
over $A_H$ into $c(L,H)$ times the integral over $A_L$. There the two
integrands agree by the given comparison for every $z$. The separate
`EndoscopicExpansion.of_averaged_matching` starts from this averaged
identity. It applies the geometric partition, index comparison and pair
expansion, cancels the ratio against its inverse in $a(E)$, and gives the
stable sums and their convergence. The rational expansion supplies the
remaining summability assertion.
