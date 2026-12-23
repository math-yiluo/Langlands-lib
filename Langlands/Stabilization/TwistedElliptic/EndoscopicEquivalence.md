# Equivalence of elliptic endoscopic pairs

Labesse, *Stable twisted trace formula: elliptic terms* (2004), Definition IV.3.1 and Lemma IV.3.2, pp. 517–518, compares pairs using the pre-endoscopic group and then varies the elliptic maximal torus of the endoscopic group. `EndoscopicEquivalenceStatement` formulates the two conclusions of the lemma with the torus comparisons in its proof made explicit.

## The relation

An `EllipticEndoscopy` consists of an elliptic pair `E`, its character descent `D`, the geometric and root system properties, and a realization `H` for the same geometric character `D.κ`. The projections `I` and `M` recover the pre-endoscopic index and the endoscopic attachment. The lemma `exists_of_pair` constructs such a presentation under the torus, adelic coefficient, duality, root system, pre-torus, character descent and realization statements, by using `descent_exists` first and realizing its geometric character.

For two presentations $A,B$, `A.Carries B w` uses the comparison of `EndoscopicTransport` from $A$ to $B$. Thus $w$ is induced by conjugation $t\mapsto xtx^{-1}$, with $x$ the inverse of the element in Labesse's display if the pairs are taken in that order. The root pairs must correspond and $w\sigma(w)^{-1}$ must belong to the endoscopic Weyl group on the target side. If $C$ is the canonical map on the adelic class groups of the two pre-endoscopic complexes, the character condition is
$$
  \chi_B(Cz)=\chi_A(z) \qquad\text{for every }z.
$$
`Equivalent` quantifies over $w$. The proof `equivalence` uses `EndoscopicTransportStatement`. The identity belongs to the endoscopic Weyl group and transports with the identity on classes. For symmetry, evaluate the character condition at $C^{-1}z$. For transitivity, compose the two canonical maps and use the two character equalities successively. This relation makes no reference to the markings of the two endoscopic groups.

## Comparison and variation of tori

The first clause of `EndoscopicEquivalenceStatement` asks for an $F$-isomorphism $e:H_A^*\to H_B^*$ compatible with each witnessing $w$. On the marked tori its geometric action is $i_A(a)\mapsto y i_B(w a)y^{-1}$ for some geometric point $y$ of $H_B^*$. This allows the geometric conjugation used in the proof of IV.3.2 even when $w$ itself is not defined over $F$.

The second clause asks that every elliptic maximal $F$-torus $i:U\to H_A^*$ occur. `EllipticTorus` expresses ellipticity by requiring all $F$-cocharacters to have central image on geometric points, since these cocharacters generate the split part of $U$ in characteristic zero. In `Occurs`, a presentation $B$ carries to $A$ by $w$, and there are a compatible $e:H_B^*\to H_A^*$ and an $F$-isomorphism $f:T_{B,\theta}^*\to U$ such that $e\circ i_B=i\circ f$.

The central form comparison follows in Lean from the first clause. `Compatible.preserves` applies `EndoscopicTorus.Carries.centralTwist` to the central cocycle and then removes the conjugation by $y$ using centrality. `Equivalent.compare` consequently supplies an isomorphism preserving the twist for any given twisted inner form. The descent and rational-point compatibility lemmas in `EndoscopicSpace` apply to this isomorphism.
