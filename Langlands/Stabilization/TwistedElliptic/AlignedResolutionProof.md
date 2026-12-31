# A stable centralizer resolution on the prescribed torus

`alignedResolution` proves `AlignedResolutionStatement`. For a geometric special point
$q$ on the admissible elliptic torus $T$, the resolution of the stable centralizer
can use the very same ambient cover, torus, inverse image and quotient as `T.R`.
The construction works without using ellipticity or choosing a measure.

Labesse, *Stable twisted trace formula: elliptic terms*, §IV.1, pp. 509–510,
describes the square of covers and the quotient $V=T/S$. Section IV.3, p. 518,
uses a torus obtained from the connected centralizer in the surjection on adelic
cohomology. The result here supplies the common torus terms starting from the
given $T$ containing $q$. The argument adapts `AlignmentReduction` and
`AlignmentConstruction` to the algebraic data available before choosing a
Tamagawa volume.

## Choosing the torus on the stable cover

`connectedEnlargement` gives a stable model $M$ of $I_q$ over the number field,
an initial resolution $R$ and a connected enlargement $P$ for $R$. Write
$H=T^\theta$ for the full fixed subgroup, represented by `T.i`.

`EndoscopicTorus.exists_coverTorus_centralizer` first puts $H$ in $I_q$.
By `fixedTorusGeneration` and `fixed_le_of_generation` it suffices to include
the twisted center and the image of $U_{\rm sc}=T_{\rm sc}^\theta$.
The model contains the twisted center by `StableModel.twistedCenter_le`.
The image of $U_{\rm sc}$ lies in $H$ by `fixedCover_le`. Since $q$ lies on
$T$, `connected_le_neutral` puts this image in $I_q^\circ$.

Now `exists_maximal_of_generation` extends this image to a maximal torus of
$I_q^\circ$ mapping into $T$. Its inverse image in the simply connected derived
cover of $I_q^\circ$ is a maximal torus $A$ by `derivedCoverMaximalTorusComap`.
The range formula `range_comp_eq_inf` shows that $A$ maps into the chosen torus
and hence into $T$. Thus $H$ centralizes the image of $A$. Conversely,
`toralCentralizer_eq` uses $P$ to show that this centralizer in $I_q$ commutes
with $H$, so lies in $C_{G^*}(H)=T$ and therefore in $I_q\cap T\subseteq H$.
The resulting equality of subgroup functors identifies the toral centralizer
with `T.R.S` by `T.toral`.

## Reusing the ambient maps

`EndoscopicTorus.exists_alignedResolution` applies `derivedCoverLift` to
$I_q^\circ\to G^*$ with the stable cover from $R$ and the ambient cover from
`T.R`. By the covering square, the image of $A$ in $G^*$ lies in its toral
centralizer, hence in $H\subseteq T$. The preimage property of $T_{\rm sc}$
gives the factorization $f:A\to T_{\rm sc}$ of the lift restricted to $A$.

Keep $r:T_{\rm sc}\to T$ and $v:T\to V$ from `T.R`. The centralizer equality
transfers the fppf quotient property for $v$. The composite $r\circ f$ maps into
$\ker v$ because its image in $G^*$ lies in $H$. Applying `mem_range_kernelι_iff`
on every test scheme proves the complex relation. The identity isomorphisms on
$G^*_{\rm sc}$, $T$, $T_{\rm sc}$ and $V$ commute with the projection to $G^*$,
the two torus inclusions, $r$ and $v$ by the category identity laws.
