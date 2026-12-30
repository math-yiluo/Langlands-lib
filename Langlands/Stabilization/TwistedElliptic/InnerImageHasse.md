# Triviality of the projected Hasse class

`InnerImage.trivial_projection` concerns a connected reductive group $G$ over a
number field $F$. Write $C\to G_{\rm der}\to G$ for the simply connected
cover followed by the inclusion. Let $\xi$ be a $C$-cocycle on the cover
coming from an intermediate field of $\bar F/F$. If its image in $G$ is
locally trivial at all places, that image is globally trivial. The hypothesis
and conclusion both concern the image of $\xi$.

The proof combines `zExtensionExistence` with the torus quotient criterion in
`Langlands.GroupScheme.Rational.DerivedQuotientHasseKernel`. The extension
allows us to apply that criterion without assuming that $G_{\rm der}$ is
simply connected.

Choose a $z$-extension $p:H\to G$. Its kernel is an induced torus, and
$J=H_{\rm der}$ is simply connected. The map on derived groups is a central
isogeny by `IsDerivedSubgroup.isCentralIsogeny_map`. The universal property
of $C$ therefore gives a lift $C\to J$. Let $\eta$ be the image of $\xi$ in
$H$. Its image under $p$ is the given locally trivial cocycle.

To see that $\eta$ itself is locally trivial, fix a completion $K$ and write
$U$ for the base change of the original cover to $K$. Choose a trivializing
point $x\in G(U)$ for $p(\eta)$. The pullback $V=U\times_{x,G,p}H$ is
affine and faithfully flat over $K$. Its projections $r$ and $g$ satisfy
$p(g)=x\circ r$. For two maps $a,b$ from the same test scheme to $V$, the
twisted cocycle has value

$$
(g\circ a)^{-1}\,\eta(r\circ a,r\circ b)\,(g\circ b).
$$

Applying $p$ gives the identity by the coboundary formula for $x$, so these
values define a cocycle of the kernel on $V$. Its Weil restriction
presentation, base changed to $K$, gives triviality on this same cover by
`Cocycle.isTrivial_of_weilPresentation_of_semilocal`. Undoing the twist and
descending triviality along $r$ proves local triviality. This argument
requires no embedding of the intermediate field into the completion.

Finally form the cocenter torus $H/J$. Its quotient map is smooth with simply
connected kernel, and the product of $J$ with a maximal torus surjects onto
$H$. Thus the maximal torus surjects onto $H/J$. After refinement to
$\bar F$, the image of $\eta$ in the quotient is identically trivial because
it factors through $J$. Now `Cocycle.isTrivial_of_isTrivial_map_torus` gives
triviality in $H$. Descending along the refinement and applying $p$ proves
the assertion.
