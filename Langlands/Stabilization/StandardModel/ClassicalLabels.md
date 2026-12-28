# Classical parameter factors and their pairings

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 213–216, (4.6.1)–(4.6.3), Lemma 4.6.1 and Corollary 4.6.2, uses
Rankin–Selberg representations, symmetric squares and exterior squares
as the standard parameter factors of the adjoint representation.
`ClassicalLabelsStatement` derives the `Paired` and `Polarized` conditions
of `AdjointTensors` for those actions from `TensorDualityStatement` and
invariant pairings of the individual parameter representations.

For matrix representations $A,B$ of a group $P$, `rankin A B` acts by
$Z\mapsto A(t)Z B(t)^t$. The `rectangle` label has plane slot
$0\le j\le\min(m,n)$ and power $q=m+n-2j$. For the `diagonal` label the
two degrees equal $m$ and `signed` restricts the square action to
$$
 Z^t=\eta(-1)^j Z.
$$
Here $\eta$ is the required transpose sign on the combined parameter and
plane coordinates. Thus $+1$ in the displayed eigenspace gives the
symmetric square and $-1$ gives the exterior square. This uses ordinary
transpose and complex bilinear forms throughout.

Write $X,Y$ for invertible pairing matrices. Duality of $A,C$ means
$A(t)^t X C(t)=X$ for every $t$. Given this relation and its counterpart
for $B,D$ with $Y$, the two rectangles for $A,B$ and $C,D$ are paired
in each common slot. The two square labels for $A,C$ are paired for a
common $\eta$ with $\eta^2=1$.

For a multiplicity cell with leg signs $s_a,s_b$, the following conditions
give the required polarization at a fixed block.

* When $A,B$ are self-dual with transpose signs $\epsilon,\delta$ on
  $X,Y$, suppose $s_a\epsilon(-1)^m=s_b\delta(-1)^n=\tau$, with
  $\tau^2=1$. The rectangle pairing has sign $\epsilon\delta$.
* When $A$ is self-dual with sign $\epsilon$, the square pairing is
  symmetric for $\epsilon^2=\eta^2=1$ and $s_as_b=1$.
* For $A,C$ dual and of equal plane degree the rectangle admits a
  symmetric invariant form. Here too assume $s_as_b=1$.

In each case the product of the multiplicity sign, the parameter sign
and $(-1)^q$ is one. `SignRules` includes the arithmetic of these signs
and perfectness of nondegenerate bilinear forms in finite dimension. The
statement concerns these label conditions and leaves the indexing of the
global parameter and the realization in its tangent space separate.
