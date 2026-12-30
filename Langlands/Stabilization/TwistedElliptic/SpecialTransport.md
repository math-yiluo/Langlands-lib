# Transport of stabilizer measures at a special point

In Labesse, *Stable twisted trace formula*, §V.3, p. 526, the stabilizer
of an adelic endpoint need only be defined over the adeles. Labesse uses
its local inner identifications with the stable centralizer of the special
point to transport the Tamagawa normalization. This module specifies
the transport using the connected enlargement of §IV.2, pp. 513–514, and
the local density convention of Labesse, *Nombres de Tamagawa des groupes
réductifs quasi-connexes*, §1.2, pp. 409–410.

Write \(I_1^*\subset G_1^*\) for the enlarged pair. `Enlargement.Inner`
is a connected reductive group \(B\) with a geometric isomorphism
\(\psi_1:B\to G_1^*\) whose descent uses the given cochain \(u\).
For an admissible \(x\), `Inner.stabilizer` is the subgroup of
\(B(\mathbb A_F)\) defined by
\[
 x\psi_1(g)x^{-1}\in I_1^*(\overline F\otimes_F\mathbb A_F).
\]
`mem_stabilizer` gives this test directly.

## Relative Haar normalization

`Inner.IsTransport` compares a two-sided Haar measure \(m\) on this
subgroup with the connected Tamagawa measure \(di\) of \(I_1^*\).
It requires a finite set of places \(s\) and the following data.

* Use one homeomorphism \(e\) from the outside stabilizer onto the
  outside part of the adelic image of \(I_1^*\). For every \(v\notin s\),
  choose \(y_v\in I_1^*(\overline F\otimes_F F_v)\) such that for every
  \(g\) in its domain,
  \[
    (eg)_v=\operatorname{Int}(i(y_v)x_v)\psi_{1,v}(g_v).
  \]
  Thus the correction can vary with the place and is fixed for all inputs
  there. The homeomorphism condition controls the adelic topology as
  well as the image of the entire outside subgroup.
* Choose closed matrix embeddings of \(B\) and \(G_1^*\) intertwined
  over the algebraic closure via \(\psi_1\). At each \(v\in s\), choose
  charts at the identity of the two one-place subgroups, with the same
  parameter dimension. Write \(U_v(r),V_v(r)\) for the images of balls
  of radius \(r\), and \(a_v\) for the ratio of their trace densities
  from `AdelicTransport`. The Gram determinants must be nonzero.
  `LocalRatio.pos` proves positivity by division of positive densities.
* For every compact identity neighborhood \(C\) away from \(s\), require
  \[
    \lim_{r\downarrow 0}
    \frac{m(C\prod_{v\in s} U_v(r))}
         {di(e(C)\prod_{v\in s} V_v(r))}
    =\prod_{v\in s}a_v.
  \]
  The definition requires such neighborhoods to exist. The products use
  any one enumeration of the distinct places, whose factors commute.

This test compares the scales of invariant forms. The trace form is
preserved by geometric conjugation, and taking the square root of the
absolute Gram determinant gives the Jacobian of a basis change. The
local Artin factors are the same for inner forms. Thus the formula uses
only the ratio at the exceptional places, with no extra global scale.

`SpecialTransportStatement` asks for existence of the ambient inner
model and, in every such model, closedness of each stabilizer and existence
and uniqueness of its measure under this test. It includes stabilizers
at points with no rational representative.

## Coefficients in the outside comparison

`GeometricTransport.specialize` is the map
\[
 \overline F\otimes_F\mathbb A_F\longrightarrow \overline F\otimes_F F_v,
 \qquad a\otimes t\longmapsto a\otimes t_v.
\]
The target is `LocalCoefficients v`. The factor on the left supplies
its \(\overline F\)-algebra structure. The right inclusion extends
\(F_v\)-points. Applying `specializePoint` to `Y.wide` therefore evaluates
\(\psi_1\) and \(x\) over the same coefficients. In particular no embedding
of the global algebraic closure into a local one is chosen. Any further
coefficient map preserves the formula by functoriality. A different witness
\(y_v\) for the same \(e\) cannot change the test, since the measured sets
use only \(e\). Independence of the resulting measure even when varying
\(e\), the exceptional set and charts is part of the uniqueness assertion.

`GlobalOutsideMap` is the stronger requirement of a single point over
\(\overline F\otimes_F\mathbb A_F\). `GlobalOutsideMap.outsideMap` takes its
specializations as the local witnesses. A separate correction at each
place is consistent with the local inner forms used by Labesse in §V.3.
The following example explains the significance of this distinction.

## A finite-level obstruction to a uniform correction

This is a worked mathematical example. The counterexample has not been
formalized in Lean.

Over \(\mathbb Q\) take the quasi-split unitary group in six variables for
\(E=\mathbb Q(i)\). Write \(R_n\) for the reversal matrix and \(K_n\) for
reversal with alternating row signs starting with \(+\). Put
\[
 J=\operatorname{diag}(R_4,R_2),\qquad K=\operatorname{diag}(K_4,K_2).
\]
In split coordinates complex conjugation acts by
\(c(g)=J\bar g^{-t}J\). Use the pinned twist
\(\theta(g)=Kg^{-t}K^{-1}\) and trivial inner data. In the order
\(1,2,5,6,3,4\), the matrices are \(R_6,K_6\). Each simple root vector
\(i E_{j,j+1}\) is taken to the vector with reflected index by both the
Galois action and the twist. This gives the compatible pinning with
upper triangular Borel and diagonal torus.

Let \(A=\operatorname{diag}(R_2,R_2,K_2)\), \(q=AK^{-1}\), and put
\(d=\operatorname{diag}(I_4,-I_2)\). The automorphism
\(\operatorname{Int}(q)\theta\) is \(g\mapsto Ag^{-t}A^{-1}\), with
square \(\operatorname{Int}(d)\). The diagonal torus belongs to a preserved
pair, as seen by ordering the paired basis vectors of \(A\) in opposite
positions. Every preserved Borel pair has \(d\) in its torus, since its
normalizer is that torus. Thus \(J_q\) lies in the block diagonal group
\(\mathrm{GL}_4\times\mathrm{GL}_2\) and contains the diagonal torus.
The full fixed group is \(\mathrm O(R_2\oplus R_2)\times\mathrm{Sp}(K_2)\),
since a fixed element commutes with \(d\). Its identity component
\(I=\mathrm{SO}(R_2\oplus R_2)\times\mathrm{Sp}(K_2)\) already contains the
fixed central \(\mu_2\), so this is the stable group. We have \(c(q)=-d q\).
The conjugate automorphism is the inverse of the given one. Hence the
preserved pairs are permuted by Galois, \(I\) descends, and
\(q c(q)^{-1}=-d\) belongs to \(Z(J_q)\).

The diagonal tori in the two groups give the compatible tori for the
resolution. In split coordinates the diagonal torus of \(I\) has weights
\(t_1,t_1^{-1},t_2,t_2^{-1},t_3,t_3^{-1}\) on the six lines, so its
centralizer in the ambient group is the diagonal torus. Both tori are
Galois stable. Use the simply connected covers \(\mathrm{Spin}_4\times
\mathrm{Sp}_2\) and \(\mathrm{SL}_6\) in split coordinates, with the map
induced by the determinant-one inclusion and the inverse images of the
respective maximal tori. Adjoin a split \(\mathbb G_m\) to each group,
dividing the product by the common diagonal \(\mu_2\). The twist acts
trivially on the added factor. The added torus is in the enlarged
stabilizer and cancels from the quotient of the two enlarged tori.
In particular
\[
 Z(I_1)=(\mu_2\times\mu_2\times\mathbb G_m)/\mu_2,
 \qquad \chi([\epsilon_1,\epsilon_2,t])=\epsilon_1/\epsilon_2.
\]
Multiplying both signs by the same sign leaves the ratio unchanged.
The blocks are Galois stable, so this character descends to \(\mathbb Q\).

Take \(x=\operatorname{diag}(1,-1,1,1,1,1)\), viewed diagonally in the
enlargement. On the nontrivial element of \(\operatorname{Gal}(E/\mathbb Q)\)
take
\[
 a=x c(x)^{-1}=\operatorname{diag}(1,-1,-1,1,1,1),\qquad
 b=\operatorname{diag}(iI_4,I_2),\qquad m=b^{-1}a.
\]
Use value one on the identity and inflate the cochains. Block scalars
give \(b\in Z(J_q)\). Direct multiplication gives \(m A m^t=A\), with
determinant one on both blocks, and
\[
 c(q)=b^{-1}q\theta(b)=a^{-1}q\theta(a),\qquad
 a c(a)=1,\qquad m c(m)=-d.
\]
Thus \(a\) defines a special pair, acting on \(I\) by \(m\), and \(b\)
witnesses admissibility of \(x\). The element \(-d\) has relative sign
\(-1\) in the enlargement.

Suppose a single geometric adelic correction \(y\) worked in the identity
inner model. There is a finite Galois extension \(N/\mathbb Q\) containing
\(E\) over which \(y\) is defined. Indeed the affine coordinate algebra is
finitely generated and the images of the generators involve only finitely
many geometric coefficients. Fix complex conjugation on the algebraic
closure. Chebotarev gives an unramified finite place \(v\) outside the
exceptional set with Frobenius in the conjugacy class of \(c|_N\). Choose
\(w\mid v\) by conjugating a place over \(v\) so that its Frobenius is
exactly \(c|_N\). In particular \(c\) acts on this same completion \(N_w\)
with square one. Evaluate via \(N\otimes\mathbb A_{\mathbb Q}\to N_w\),
using the selected place and projection to \(\mathbb Q_v\).

Each \(h\in I_1(\mathbb Q_v)\) gives a target adele supported at \(v\).
By surjectivity, \(h=(yx)g_v(yx)^{-1}\) for a rational local input
\(g_v\). Applying \(c\) shows that \(y a c(y)^{-1}\) centralizes \(h\).
As \(b\) centralizes \(I_1\), so does \(k=y m c(y)^{-1}\) on all rational
local points. These are Zariski dense, since the group is smooth and
connected over a local field of characteristic zero. More explicitly,
local analytic coordinates at the identity give a full-dimensional open
ball, on which a regular function vanishing on all points has zero power
series. Injectivity into the completed local ring and irreducibility give
vanishing on the group. Density persists after scalar extension by
expanding coefficients in a basis. Hence \(k\in Z(I_1)(N_w)\), giving
\(\chi(k c(k))=\chi(k)^2=1\). On the other hand
\(k c(k)=y m c(m)y^{-1}=-d\), of sign \(-1\). This contradiction uses the
finite level common to all places. With local witnesses there is no such
level at which to prescribe Frobenius before choosing the place.
