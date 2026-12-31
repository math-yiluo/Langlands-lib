# Norms for a maximal torus cut out by opposite Borels

`Adelic.QuadraticOppositeNormStatement` concerns a simply connected semisimple group
$G/F$ and a maximal torus $T$ whose base change to a quadratic Galois separable
closure $E/F$ is the intersection of a geometric Borel subgroup with its conjugate.
For the nonidentity $\sigma$ of $E/F$, every invariant $x\in X_*(T_E)$ is of the
form $y+\sigma y$ with $y\in X_*(T_E)$. This supplies the norm equation at a real
place in `CriterionArchimedeanTorus`.

## Proof of `quadraticOppositeNorm`

The construction of a base follows the regular cocharacter argument of
`Langlands.GroupScheme.Rational.QuadraticOppositeBorelPinning`. Here the extension
already splits the torus. The dynamic description of the opposite Borels gives a
cocharacter $\nu$ whose centralizer is $T_E$, with the unipotent subgroup of
$\sigma\nu$ equal to that of $-\nu$. The automorphism in the description must be
$\sigma$ by quadraticity. The centralizer condition makes $\nu$ regular, so we use
the base of the root datum in which a root is positive precisely when its pairing
with $\nu$ is positive.

Write $A$ for the Galois action of $\sigma$ on the root datum. The pairing of
$A\alpha$ with $\sigma\nu$ equals that of $\alpha$ with $\nu$. Equality of the
unipotent subgroups identifies the roots pairing positively with $\sigma\nu$ and
those pairing positively with $-\nu$. Thus $-A$ preserves positive roots, hence
permutes simple roots. Applying the corresponding identity on coroots gives
$\sigma b_j=-b_{e(j)}$ for the simple coroots and a permutation $e$. Simple
connectedness gives full integral coroot span, so the simple coroots form a basis
of the cocharacter lattice.

`norm_negative_permutation` finishes the proof in this basis. If $x$ is fixed,
then $x_{e(j)}=-x_j$. Set $y_j=\max(x_j,0)$. The coordinate of $y+\sigma y$ at
$e(j)$ is $\max(-x_j,0)-\max(x_j,0)=-x_j=x_{e(j)}$. This produces the preimage
in the integral lattice even on the fixed indices of the permutation.
