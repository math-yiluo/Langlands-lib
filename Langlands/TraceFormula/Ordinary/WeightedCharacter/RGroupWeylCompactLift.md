# Semistandard Weyl intertwiners on the unitary torus

`RGroup.WeylCompactLiftStatement` concerns an actual Weyl comparison family
$T$ for two semistandard parabolics with the same compact subgroup. The
ambient group is connected reductive over a nonarchimedean local field. A
compact lift $n$ transports the Levi of the source to that of the target.
The source has a Levi model $m$ and an irreducible admissible inducing
representation $\pi$. The comparison uses the given cocharacter presentations
and source normalization as specified by `WeylSections.IsActualFamily`.

For a parameter $z$ on the unitary torus of $m$, take the literal twist
$A_z$ of $\pi$ and its conjugate $B_z$ by $n$. The assertion gives
equivalences $U_z$ from the normalized induction of $A_z$ to that of $B_z$,
and $V_z$ between the inductions of their smooth contragredients. In the
coordinates `intrinsicTensor` the comparison acts by $U_z\otimes V_z$.
This factorization holds on the full torus.

One can choose these equivalences with the following local regularity.
For every fixed section $x$ in the compact picture of $\pi$, every target
compact point $k$ and every algebraic linear functional $\varphi$ on the
space of $\pi$, the function
\[
 z\longmapsto \varphi\big((U_z(\kappa_z^{-1}x))(k)\big)
\]
is continuous on a single open neighborhood of $1$ independent of the
three tests. Here $\kappa_z$ is compact restriction for the source twist.
Conjugation and twisting retain the vector space of $\pi$.

This is a step in applying the Weyl dimension criterion to fixed vectors.
In particular one can use $k=1$ for the Jacquet quotient map. The assertion
combines intrinsic tensor factorization with finite smoothness in the
compact comparison charts. Contracting one factor supplies a local choice
of scale for the other. No global regularity of the individual factors is
asserted.
