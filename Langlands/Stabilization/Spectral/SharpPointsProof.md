# Descent of the sharp action

`sharpPoints` proves `SharpPointsStatement` by computing on geometric
lifts. Write \(Z=Z(G(\bar F))^\theta\) for `Sharp.fixedCenter θ`. If two
elements of \(G(\bar F)\) have the same image modulo \(Z\), then one is
\(z\) times the other for some \(z\in Z\). In the endpoint
\(x^{-1}p\,\theta(x)\) of a lift \(x\), replacing \(x\) by \(zx\) gives
\(x^{-1}z^{-1}p\,z\,\theta(x)\), because \(\theta(z)=z\). Since \(z\) is
central, this is the old endpoint, so the endpoint depends only on the
coset of the lift.

For an element \(\sigma\) of the absolute Galois group, the rational
point \(p\) is fixed and \(\theta\) commutes with \(\sigma\) on
geometric points. So \(\sigma\) sends the endpoint of \(x\) to the
endpoint of \(\sigma x\). As \(\sigma x\) represents the same coset as
\(x\), the endpoint is Galois fixed.
`GaloisPoint.mem_range_extend_iff_algebraic` and the equivalence
`GaloisPointComparison.rationalCoeffEquiv` descend it to a rational
point \(q\). The hypotheses of characteristic zero and affineness are
used only in this descent. Uniqueness of \(q\) follows from
`GaloisPoint.extend_injective` and injectivity of the comparison
equivalence. The identity rule is the endpoint of the lift \(1\), which
is \(p\). For the product rule, the endpoint of \(xy\) at \(p\) is the
endpoint of \(y\) at the endpoint of \(x\) at \(p\).

For the final assertion, take lifts \(x,y\) of \(a,b\). Replacing them
by \(zx\) and \(wy\) with \(z,w\in Z\) does not change
\(xyx^{-1}y^{-1}\) in \(G(\bar F)\), since \(z\) and \(w\) are central.
Every Galois conjugate of \(x\) or \(y\) represents the same coset, so
this commutator is Galois fixed. The same descent gives a point of
\(G(F)\), and its image under `Sharp.rational θ` is
\(aba^{-1}b^{-1}\). These are the rational conjugation and commutator
facts used in Mœglin–Waldspurger I, §2.7 and II, X.6.1.
