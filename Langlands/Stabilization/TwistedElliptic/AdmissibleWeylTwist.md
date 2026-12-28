# Realizing a Weyl twist of an admissible torus

Let $S$ be an endoscopic torus satisfying `Geometric` in a quasi-split
chart over a number field $F$. Write $C$ for its coinvariant torus and
$\theta$ for the chart automorphism. Suppose that an $F$-torus $U$ has a
geometric isomorphism to $C$ with point map $w$. For every $\sigma$ in the
absolute Galois group, the equation

$$ r_\sigma(\sigma(w(a)))=w(\sigma(a)) $$

for all geometric points $a$ of $U$ specifies a unique automorphism of
$C(\bar F)$. Assume all these automorphisms belong to `S.weyl`, the image
on the quotient of the ambient normalizer actions commuting with the twist
on the full torus.

`AdmissibleWeylTwistStatement` asks for a single $x$ in the geometric
points of the ambient group, fixed by $\theta$, such that
$x^{-1}\sigma(x)$ induces $r_\sigma$ in the sense of `S.Carries S` for
every $\sigma$. This is a statement about realizing the discrepancy on
the quotient. The witnesses of membership in `S.weyl` need not be chosen
in advance.

`MarkedFrameOfTwistStatement` asserts that this realization property
implies `MarkedFrameStatement`, with its `EndoscopicPairStatement`
premise. The reduction is motivated by conjugating the prescribed torus
of the endoscopic group onto the old marking. This supplies $w$, with
discrepancy in the endoscopic Weyl group, hence in the ambient one. The
choice of order in the displayed equation makes the resulting Galois
action on the quotient of the conjugated ambient torus agree with the
one on $U$. The realization property is formulated for arbitrary $U$
so that it can be studied independently of endoscopic characters.
