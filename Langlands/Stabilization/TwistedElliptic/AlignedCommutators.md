# Commutators for an aligned torus

`AlignedCommutatorsStatement` isolates the calculation behind the two
[commutators](AlignedFactorization.md) used in the comparison of Labesse,
*Stable twisted trace formula, elliptic terms*, IV.1 and IV.2.1,
pp. 509–510 and 513–514. This is a derived statement. It separates a
calculation with a diagonal point from the choice of a factorization of
a transporter.

Assume [`EnlargedCorrectionStatement`](EnlargedCorrection.md).
Take an alignment $A$ into a stable model, a correction $B$ inducing the
class transport $\varphi$, an adelic pair $Q$ on the source and
[comparisons of the covers](AdelicCoverChange.md) $E$. Suppose an
isomorphism $d$ of the geometric point groups agrees on the original torus
with the aligned map $A.t$. For each $\sigma$ suppose the target stable
cover point $k_\sigma$ is the image under $E$ of a diagonal point $m$.
Write $g$ for the image under $d$ of the projection of $m$ into the source
ambient group. Conjugation by $g$ must carry the projection of
$\sigma(A.t(x))$ to that of $A.t(\sigma x)$ for every geometric point $x$
of the original torus.

Then a single toral extension $K$ of $\varphi$ works for both actions.
Acting on $k_\sigma$ by the Galois translate of an enlarged stable torus
point $s$ multiplies it on the right by the image of a stable covering
torus point of class $K.Z_\sigma([s])$, using the inclusion of $s$ into
the enlarged ambient torus. For an enlarged ambient torus point $t$ the
analogous action on the lift of $k_\sigma$ gives a right factor from the
ambient covering torus of class
$f(K.Z_\sigma([t]))\,\varphi.V_\sigma([Q.v(t)])$.
The two classes come from the two summands in the discrepancy formula
of the [correction](RationalTransport.md). On the stable torus the quotient
coordinate is trivial.
