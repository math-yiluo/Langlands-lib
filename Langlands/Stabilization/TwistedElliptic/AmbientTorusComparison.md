# Comparison of the geometric ambient rows

A torus resolution gives a two-term row $r_R:T_{R,\mathrm{sc}}\to T_R$.
Suppose the ambient groups of two resolutions $R,S$ are identified over
$\overline F$ by an isomorphism whose Galois conjugates are inner translates.
`AmbientComparison.exists_comparison` gives isomorphisms $a,b$ of the covering
and ordinary geometric tori, respectively, and a locally constant family
$d_\sigma:T_R\to T_{S,\mathrm{sc}}$ over $\overline F$. Writing composition
in functional order and writing the hom groups additively, the equations are

$$
 r_S a=b r_R,\qquad {}^\sigma b-b=r_S d_\sigma,\qquad
 {}^\sigma a-a=d_\sigma r_R,\qquad
 d_{\sigma\tau}=d_\sigma+{}^\sigma d_\tau.
$$

These data are a comparison up to homotopy for the Galois actions. The
construction derives the correction from the description of the algebraic
fundamental group in `Singular.InnerFundamentalProof`.

## Lifting through the covering torus

Use the maximal torus, derived group and simply connected cover in each
resolution as a `Choice` of presentation of the algebraic fundamental group.
As in `AmbientTate`, the torus supplied by the resolution and the preimage
in `Choice` represent the same subgroup. Their identifying isomorphism
respects the maps to the maximal torus. Thus $X_*(r_R)$ is injective with
image the coroot image of this presentation, and similarly for $S$.

A map from a geometric torus to $T_S$ with cocharacters in this image lifts
uniquely to $T_{S,\mathrm{sc}}$. Indeed, the unique lifts of the individual
cocharacters form an additive map by injectivity. The source is split over
$\overline F$, so `IsSplitTorus.exists_hom_of_cocharacterMap` realizes the map,
and testing on cocharacters gives the required equality and uniqueness. This
argument uses cancellation only on maps out of tori.

## Matching the tori

`Singular.exists_matchesTori` gives $b$ after an inner conjugation.
`MatchesTori.mem_corootImage` applies in both directions. Lifting $b r_R$
and $b^{-1}r_S$ as above yields mutually inverse maps of the covering tori
by uniqueness. Take the forward map for $a$.

`twist` is descent conjugation on geometric homomorphisms. Its effect on
cocharacters is characterized by $({}^\sigma b)(\sigma x)=\sigma(bx)$.
`MatchesTori.exists_galois` therefore identifies ${}^\sigma b$ with another
matching through the same ambient identification. The two matchings agree
modulo the coroot image by `MatchesTori.projection_eq`, so their difference
lifts uniquely to $d_\sigma$. Composing the remaining two equations with
$r_S$ reduces them to the square and the Galois action law. Uniqueness of the
lift then proves both equations.

Finally, the two cocharacter actions are locally constant since they become
trivial over finite extensions. Their values determine ${}^\sigma b$ on all
cocharacters and hence determine $d_\sigma$. This proves local constancy of
the family of maps itself.
