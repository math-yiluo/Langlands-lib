# The central factor over a splitting field

Let $E/F$ be a finite Galois level splitting $T_{\rm sc},T,V$ in
an elliptic endoscopic torus resolution. Let $M$ be a full lift of a
representative of the absolute Weil class of a character $\chi$.
For $\chi$ trivial on the image of the ambient adelic abelianization,
`TorusDual.FullLift.finiteFactor` is the unique function on
$\operatorname{Gal}(E/F)$ whose inflation is the central cocycle of $M$.

## Evaluation on the field subgroup

For $w$ over $E$, let $a$ be an idèle representing the image of $w$
in the idèle class group of $E$. For a geometric cocharacter $x$ of
$T$, let $\nu$ be its descent at this level. Then `factor_field` gives
$$
c_w(x)=\chi\left(\operatorname{ambientToClasses}
  \left(\operatorname{ambientEdge}
  \left(N_{E/F}(\nu(a))\right)\right)\right)^{-1}
$$
with the circle included in the complex units.

Indeed `barValue_map` and `finite_push` make the norm evaluation
natural under $v:T\to V$. Applying `normValue_adelic` to the source
identifies the edge for $v_*x$ with the displayed ambient image.
The twist coordinate of the lift cancels on $w$ because the Galois
action on $x$ is trivial. The inverse of the remaining coordinate is
computed by the pairing on the field bar for $v_*x$ and the transfer
formula `transfer_fieldBar`.

## Finite descent

The field subgroup maps onto the idèle class group. Hence triviality of
the factor there is equivalent to triviality of $\chi$ on the indicated
norm edges. Membership in `K₁` suffices, since these edges come from
actual adelic points. The cocycle law then gives constancy on each
fiber of the finite projection. Surjectivity of the Weil tower supplies
lifts and gives uniqueness of the descended function.

Centrality and the cocycle law descend by lifting both arguments.
The action in `finiteFactor_cocycle` can use any absolute Galois lift
of the first argument, as the action on the cocharacter lattice factors
through the splitting level. The finite cocycle can still represent a
nontrivial cohomology class.
