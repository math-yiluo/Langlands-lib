# Adelic points of the stable homogeneous space

For a quasi-semisimple rational point $p\theta$, put $I=I_p$ and let
$i:I\to G$ be the inclusion. Labesse (2004), V.2, p. 524, integrates over
$H^0(\mathbb A_F,I\backslash G)$. An adelic point of the quotient can have
no representative in $G(\mathbb A_F)$. There is also a distinction between
adelic cohomology and the Galois cohomology computed directly on geometric
adeles, explained in Labesse (1999), §1.4, pp. 24–25.

## Local representatives

`AdelicCoset i` describes an adelic point of the fppf quotient. For every
$U\to\operatorname{Spec}\mathbb A_F$ it specifies the subset of $G(U)$
representing that point on $U$. These subsets pull back, membership descends
along faithfully flat maps locally of finite presentation, and a local
representative exists over such a cover of $\operatorname{Spec}\mathbb A_F$.
If $x$ is a representative on $U$, then $y$ is one exactly when
$yx^{-1}\in I(U)$. Thus the sections describe an $I$-torsor inside $G$.
`HasEndpoint` specifies an element of the original adelic chart by requiring
that its pullback be $x^{-1}p\theta(x)$ on every local representative.

## Connected model

`AdelicPair R` uses the construction of Labesse (2004), IV.2, p. 513, for
the rational pair. The ambient group $H$ is generated fppf locally by $G$
and a central torus $Z$ intersecting $G$ in $Z(G)\cap I$. The connected
reductive subgroup $A\subset H$ contains $Z$ and pulls back to $I$ in $G$.
In particular the two homogeneous spaces have the same local cosets.
The enlarged maximal torus and its intersection with $A$ have quotient
the torus $V$ of the original resolution `R`, with the quotient map extending
$T\to V$. The enlargement permits the connected calculation of adelic
cohomology in Labesse (1999), Proposition 1.4.1.

Write $B=\bar F\otimes_F\mathbb A_F$. `Fixed` consists of left cosets
$A(B)x$ in $H(B)$ with $x\sigma(x)^{-1}\in A(B)$ for every Galois element.
`Presents` compares $x$ to an intrinsic point $c$ by testing on every
$U\to\operatorname{Spec} B$. For $g\in G(U)$ the condition is
$$
g\in c(U)\quad\Longleftrightarrow\quad j(g)x_U^{-1}\in A(U).
$$
`Comparison` requires an equivalence with exactly this graph.

`AdelicCosetStatement` states existence and uniqueness of the endpoint,
existence of a connected model for each torus resolution, and the comparison
for every such model. It concerns the sets underlying the integration spaces.
