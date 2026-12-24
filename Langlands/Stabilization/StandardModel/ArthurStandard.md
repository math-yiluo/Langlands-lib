# Plane powers in standard representations

The second step of Arthur, *The Endoscopic Classification of
Representations*, §4.6, Lemma 4.6.1, p. 215, separates the two plane
powers in (4.6.3) from the coefficient spaces of a standard representation.
Mok, *Endoscopic classification of representations of quasi-split unitary
groups*, §5.8, Lemma 5.8.1, pp. 141–142, makes the corresponding separation
in (5.8.9). `ArthurStandardStatement` gives the underlying matrix identities
assuming `ArthurPowerStatement` and `ArthurTensorStatement`.

Let $V_m$ be the plane power of degree $m$ with action $P_m$. For finite
index types $I,J$, the coefficient matrix of a tensor in
$(\mathbb C^I\otimes V_m)\otimes(\mathbb C^J\otimes V_n)$ has rows
indexed by $I$ and a plane index and columns indexed by $J$ and a plane
index. `Compatible` gives one linear change of coordinates $e$ from the
sum of matrices $x_j$ on $I,J$ with entries in $V_{m+n-2j}$, for
$0\le j\le\min(m,n)$, to these full matrices. For every pair of square
matrices $A,B$ on $I,J$ and every $g\in\mathrm{SL}_2(\mathbb C)$, it
intertwines

$$
 x_{j,ab}\longmapsto \sum_{c,d} A_{ac}B_{bd}\,P_{m+n-2j}(g)x_{j,cd}
 \quad\text{with}\quad
 Z\longmapsto(A\otimes P_m(g)) Z (B\otimes P_n(g))^t.
$$

In particular the two coefficient actions in a Rankin–Selberg tensor
are unchanged.

When $I=J$ and $m=n$, `Diagonal` gives two further properties of the same
change of coordinates. The condition $Z^t=\eta Z$ for $Z=e(x)$ is equivalent
to $x_j^t=\eta(-1)^j x_j$ for every $j$. Thus taking $A=B$ and $\eta=\pm1$
gives the alternation between symmetric and exterior squares. Also, replacing
$Z$ by $\eta Z^t$ before applying the two coefficient actions amounts to
replacing each $x_j$ by $\eta(-1)^j x_j^t$ before its action. Both formulas
hold for arbitrary complex $\eta$.

## Tensor induction convention

The signed transpose is the interchange in tensor induction, as in
`Langlands.Endoscopy.ClassicalReflection.Unitary.asai` in `ReflectionInduction`.
With this literal interchange of both legs the sign on summand $j$ is
$\eta(-1)^j$. Mok p. 142 describes a factor $c$ determined by the parity
of the dimension of the input $\nu_k$. That constant alone would not give
the signed transpose on all summands in these coordinates. Already for
$V_1\otimes V_1$ the flip acts by $+1$ on $V_2$ and $-1$ on $V_0$.
The formula here uses the actual interchange on each summand. Both signs
are allowed standard representations, and every diagonal plane dimension
is odd by `ArthurTensorStatement`, as needed in Lemma 5.8.1 and Arthur's
Corollary 4.6.2. The statement concerns the coordinate identities. It leaves
the identification of the original adjoint action with standard blocks
and the duality of those blocks separate.
