# The normalized character of the split centre

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1203–1205, single out the unitary character $χ_G$ on
$A_G$ trivial on $A_{\widetilde G}=A_G^τ$ and satisfying
$$χ_G(τz)=χ_G(z)ω(z).$$
Here $τ$ acts by conjugation in the forward direction. This convention
also gives $χ_G(z^{-1}τz)=ω(z)$, as in the description of the inducing
character on p. 1205. The subgroup `canonicalSubgroup F G` is the
positive split centre, using the identity component at infinity.

`splitCentreExtension` extends **any** circle character $χ$ of this subgroup
by composing with the projection $H_G|_{A_G}^{-1}\circ H_G$. The isomorphism
`positiveCentreLogEquiv` in `Langlands.Global.AdelicPrincipalQuotientProduct`
supplies the inverse. This is a choice of extension to the adelic group,
derived from the split central decomposition. It allows one to multiply
functions by a character with exactly the prescribed central transformation.

`SplitCentreTwistStatement` states existence and uniqueness of the resulting
continuous unitary character $ξ$ on $G(\mathbb A_F)$ for a connected reductive
$G$. It requires triviality on the common kernel of the rational character
norms, the normalization on $A_G^τ$, the displayed relation on $A_G$, the
projection formula and realization as `heightTwist F G p` for a real linear
form $p$. It also states that *every* circle character of $A_G$ with the two
central identities equals the restriction of $ξ$.

The statement takes a continuous group automorphism preserving $A_G$ with
some positive power acting trivially there, and a continuous circle character
$ω$ trivial on the fixed subgroup. The last condition is necessary by the
displayed identity. No rationality of the automorphism or automorphy of $ω$
is needed for this central calculation. In the ordinary case $τ=1$, the
normalization forces $ξ=1$. For the contragredient twist of $\mathrm{GL}_2$
acting by inversion on the positive scalars, the equation becomes
$χ_G(z)^2=ω(z)^{-1}$.

One way to see the normalization is to write the centre additively in
logarithmic coordinates. For a period $n>0$, put
$B=\frac1n\sum_{j=0}^{n-1}jτ^j$ and $P=\frac1n\sum_{j=0}^{n-1}τ^j$.
Then $B(τ-1)=1-P$ and $P$ has fixed image. Composing $ω$ on the centre
with $B$ gives the required character. The quotient of two solutions is
invariant under $τ$ and trivial on fixed points, hence trivial by the same
identity. The realization by a linear parameter uses the classification of
unitary characters of the split centre. This file states the result and
defines the projection extension. It does not compare inducing characters on
all of $A_M$ for a proper Levi.
