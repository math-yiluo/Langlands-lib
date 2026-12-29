# Convergence on the quotient by the stable centralizer

`orbitalConvergence_of_proper` reduces `OrbitalConvergenceStatement` of
[`RationalExpansionInputs`](RationalExpansionInputs.md) to two geometric facts.
Write $H$ for the adelic image of the stable centralizer of an elliptic point $p$,
$X=H\backslash G(\mathbb A_F)$ and $A$ for `positiveTwistedCentre θ`.
The hypothesis says that the endpoint $e$ on $X$ is proper and that
$e(Hx)=x^{-1}p\theta(x)$. The argument uses the averaging lemmas of
[`KappaOrbitGeometryProof`](KappaOrbitGeometryProof.md) and
[`KappaOrbitalReductionProof`](KappaOrbitalReductionProof.md) on this particular
space $X$. It does not require the rational expansion.

For each $y$, right translation by $y$ carries the closed inclusion of $A$
to the closed embedding $z\mapsto zy$. Pulling the continuous compactly
supported test $f$ back along this proper map gives a continuous compactly
supported function on $A$. This proves integrability for the Haar measure
`M.dz` and defines the average $f^0(y)$.

Suppose $\omega$ is trivial on $H$. If $r$ is the chosen representative of
$Hx$, then $xr^{-1}\in H$, so $\omega(r)=\omega(x)$ by `character_out`.
Together with the endpoint identity this gives the required descent formula.
The descended character is continuous because its pullback along the quotient
map is the continuous character $\omega$. No continuity of the choice of
representatives is needed.

Write $L$ for the real character logarithm and $D=\theta_*-1$ for
`splitDifference θ`. Additivity and functoriality give `endpoint_log_sub`,

$$
L(x^{-1}p\theta(x))-L(p)=D L(x).
$$

With `SplitRegular θ`, `Kappa.proper_centre_mul` now gives properness of
$(z,q)\mapsto z e(q)$ on $A\times X$. Indeed the projection onto the fixed
space along the image of $D$ recovers $L(z)$ from $L(z e(q))-L(p)$, and the
positive centre has a continuous logarithmic section.

The closed immersion of the stable centralizer gives a closed adelic image,
so $X$ is Hausdorff. The open quotient map passes second countability to $X$.
`Kappa.fixedAverage_comp` applies to the joint proper map. The inverse image
of the support of $f$ is compact. Its projection to $A$ bounds the integration
region uniformly, giving continuity by dominated convergence, and its projection
to $X$ contains the support of $f^0\circ e$. Thus the pullback to $X$ is
compactly supported even though averaging need not preserve compact support on
$G(\mathbb A_F)$. Multiplication by the descended character preserves continuity
and compact support. The regularity in `M.quotient p` gives finiteness on compact
sets, hence integrability for `M.dq p`.
