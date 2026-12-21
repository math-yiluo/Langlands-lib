# Adelic prenorms and connected enlargement

Let \(F\) be a number field and put \(B=\bar F\otimes_F\mathbb A_F\).
Write \(H=G^*\) for the group of the quasi-split chart. The special
point \(q\theta^*\) is geometric. In particular the descent in
`StableModel` concerns the subgroup \(I^*\) of \(H\) and does not require
\(q\) to be rational. Equality after extension to \(\bar F\) is equality
of the represented subgroup functors.

## A connected pair

Labesse, *Stable twisted trace formula*, IV.2, pp. 513–514, embeds the
pair into a connected pair by adjoining a torus \(Z_0\) containing the
fixed centre \(Z_L\). In `Enlargement` the inclusions \(j:H\to H_1\)
and \(z:Z_0\to H_1\) are closed, the second is central, their intersection
pulled back to \(H\) is \(Z_L\), and multiplication is an fppf cover.
These conditions express the central product construction. The enlarged
stable group \(I_1\) contains \(Z_0\) and pulls back to \(I^*\).
The twist extends the original twist and fixes \(Z_0\).

For a resolution `R` of \(I^*\to H\) as in IV.1, the enlarged maximal
torus \(T_1\) restricts to \(T\). The intersection \(S_1=T_1\cap I_1\)
is a torus and the fppf quotient \(T_1\to V\) restricts to the original
\(T\to V=T/S\). This records compatibility in the coordinates of the
three-term complex. One can thus use the maps of the original simply
connected covers followed by \(j\), and take degree-zero values in the
original \(V\). In the definition of \(E\) in `AdelicCohomology`, the
ambient map still comes from \(H\).

`ConnectedEnlargementStatement` states existence of a descent for every
special point, a resolution for every such descent, and an enlargement
for every such resolution. This is the model existence assertion extracted
from III.4.3–4, IV.1 and the construction on p. 513. This file does not
prove the assertion.

## Transporters

`TwistedInnerForm.phiAdelic` uses the actual geometric group isomorphism
on \(B\)-points and multiplies by the diagonal image of the origin.
`Enlargement.LocallyEverywhere` expresses the adelic hypothesis of IV.2.
It requires a special point and an \(x\in H_1(B)\) satisfying
\[
 x j(\phi(\delta))\theta_1(x)^{-1}=j(q),\qquad
 x j(u_\sigma)\sigma(x)^{-1}=j(b_\sigma)i_1(c_\sigma)
\]
with locally constant cochains in \(Z_J(\bar F)\) and \(I_1(B)\),
respectively. Diagonal embeddings into \(B\) are implicit here. This uses
the adelic formulation directly, including the enlargement for disconnected
stable centralizers. No equivalence with a separate family of local tests
is asserted here.

`TwistedInnerForm.HasGlobalPrenorm` asks for an adelic conjugate under
\(G(\mathbb A_F)\) that is rational and has \(q\) as a special prenorm.
The existential choice of special pair allows all witnesses with this
point, as in the definition immediately before III.4.9.
