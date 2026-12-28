# Endoscopic pairs and the conorm torus

Labesse, *Stable twisted trace formula* (2004), §III.3 (p. 500) and
§IV.3 (pp. 516–519), starts with a maximal torus $T$ over the ground
field that belongs over the algebraic closure to a Borel pair preserved
by $\theta^*$. `QuasiSplitChart.Admissible` imposes this condition by
equality of subgroup functors after base change.

## The two quotients

`EndoscopicTorus L` includes the scheme of fixed points $I=T^{\theta^*}$
inside $G^*$, characterized on every test scheme. Its `TorusResolution`
has toral subgroup $I$, trivial simply connected term for $I^\circ$,
and maximal torus $T$. Thus `EndoscopicPair.character` belongs to the
Pontryagin dual of the relative degree zero hypercohomology for
$$[T_{\rm sc}\longrightarrow V],\qquad V=T/T^{\theta^*},$$
with $V$ in degree zero. This is the reduced complex of IV.3, p. 516,
obtained by eliminating the fixed group from
$[T^{\theta^*}\times T_{\rm sc}\to T]$. The construction uses the
Galois cochains of `AdelicCohomology` and the class group topology of
`EndoscopicCharacters`. The fixed group may be disconnected.
The restriction of the lift of $\theta^*$ on the simply connected
cover defines `Usc`, the fixed torus of $T_{\rm sc}$. Ellipticity
means that `Usc` has split rank zero.

The homomorphism $t\mapsto t\theta^*(t)^{-1}$ factors through a closed
inclusion of $V$ in $T$. The second quotient is the coinvariant torus
$T_{\theta^*}=T/V$, called `coinv`. Both quotients are fppf quotients.
The geometric point map `conorm` sends $t\theta^*$ to the image of $t$
in $T_{\theta^*}$. This is the torus intended for the endoscopic group.

## Geometry and descent

`EndoscopicPairStatement` asserts existence of these models for every
admissible torus over a number field, and `Geometric` for every model.
The latter covers injectivity of the inclusion, containment of central
points, compatibility of the twist with inclusion, exactness of the
resolution on geometric points, and the surjectivity, kernel and
factorization properties of the two quotient maps. For a connected
reductive ambient group and an elliptic `SpecialData` with point $q$,
the statement asks for an elliptic admissible torus $Y$ and a
representative $r$ in $Y(\bar F)$ with `D.Identifies q r y`. This gives
$r=y^{-1}q\theta^*(y)$ and special $L$-pairs at both ends whose
cochains satisfy the comparison in $I_q$ for this same $y$.
For any special point supplied with `SpecialData` and **already in**
an admissible torus, the descent equation can be realized at that point
by torus conjugators (`ToralDescent`). This last assertion isolates the
application of III.4.4 to rationality of the conorm in IV.3.

### Why the choice of representative matters

The containment language following Labesse IV.3.3 (p. 519) is used
here at the level of pair classes, as in the reindexing on p. 529.
Literal containment of every given elliptic special point would fail.
For example, take $G=G^*=\mathrm{SL}_2\times\mathrm{SL}_2$ over
$\mathbb Q$ with the swap automorphism and the trivial inner twist.
Put
$$
a=\operatorname{diag}(2,1/2),\qquad
b=\begin{pmatrix}1&1\\1&2\end{pmatrix},\qquad q=(a,b).
$$
The rational conjugator $y=(1,b)$ sends $q$ to $(ab,1)$ by twisted
conjugacy. The characteristic polynomial of $ab$ is $t^2-3t+1$. Its
centralizer in $\mathrm{SL}_2$ is the anisotropic norm-one torus of
$\mathbb Q(\sqrt5)$. Over the algebraic closure choose a Borel containing
this torus and take the same Borel pair in each factor. It is preserved
by $(ab,1)$ times the swap, proving quasi-semisimplicity. The twisted
centralizer there is the diagonal copy of the norm-one torus, hence
connected and equal to the stable centralizer. Its split component and
that of the swap-fixed centre $\mu_2$ are both trivial. Rationality of
$q$ makes the collection of preserved pairs Galois stable and the central
translation trivial, so the constant cochain $1$ gives a special
$L$-pair. To supply the extra choices in `SpecialData`, one can apply
`SpecialData.exists_of_special` under `ConnectedEnlargementStatement`
and `SpecialMeasureStatement` for this connected reductive group.
Every swap-stable maximal torus over the algebraic closure is a product
$S\times S$, since maximal tori of a product are products. Membership
of $q$ would imply $ab=ba$, contradicted by the upper right entries
$2$ and $1/2$. The representative $(ab,1)$ does lie in the product of
the two norm-one tori.

### Conorm fibres and rationality

Under `Geometric`, `conorm_one_iff` lifts an element of the kernel
through $T\to V$ and identifies it with $a\theta^*(a)^{-1}$.
`conorm_eq_iff` applies this to $xy^{-1}$ to identify equality of
conorms with twisted conjugacy by the torus. `conormEquiv` is the
induced isomorphism out of the quotient by the kernel.

For an inner twist $D$, `centralTwist` takes the conorm of the lift of
$z_\sigma$ to $T$. It is locally constant by composition. The defect
of $z$ is $b\theta^*(b)^{-1}$ for the central defect $b$ of $u$.
Lifting this equality into $T$ and applying the conorm proves the
cocycle law in `centralTwist_cocycle`. A point $c$ is `Rational` when
$[z_\sigma]^{-1}\sigma(c)=c$ for all $\sigma$. `rational_iff` rewrites
this using the description of the conorm fibres. Applying the conorm
to the toral descent equation proves `rational_of_descent`, and
`rational_of_special` specializes it under `EndoscopicPairStatement`.
