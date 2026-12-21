# Fixed centres on the support of stable splitting

`Langlands.Stabilization.Vanishing.CentreSplittingStatement` isolates two consequences of the support condition in James Arthur, *A stable trace formula I. General expansions*, §9, p. 116 after (9.2). They are the finiteness used above (9.3) on p. 117 and the factorization used in the proof of Lemma 9.3 on p. 126. The statement formulates the common linear algebra and torus argument independently of the realization of the centres by Levi subgroups.

## The quotient map

Let $U\subseteq W_i\subseteq E$ be real vector subspaces for each $i$ in a nonempty index type. `splittingDiagonal` sends the class of $x$ modulo $U$ to the tuple of its classes modulo $W_i$. Assume this map is bijective.

In the application $E=\mathfrak a_R^*$, $U=\mathfrak a_{G^*}^*$ and $W_i=\mathfrak a_{L_i}^*$. Restriction of linear forms identifies $E/W_i$ with the dual of $\mathfrak a_R^{L_i}$, the kernel of the projection from $\mathfrak a_R$ to $\mathfrak a_{L_i}$, and similarly for $U$. Thus for a finite tuple the diagonal map is the dual of Arthur's sum map $\bigoplus_i\mathfrak a_R^{L_i}\to\mathfrak a_R^{G^*}$. The nonzero coefficient forces that sum map to be an isomorphism. No choice of volume or formula for the value of the coefficient enters here.

## Coordinates and conclusions

For a based datum $D$, `CentreChart D U W` takes subgroups $G\subseteq L_i\subseteq R$ in the same complex dual torus. Each is cut out by character equations (`IsTorusKernel`). These letters stand for the full fixed centres. A real linear map from $E$ onto the directions of $R$ pulls the directions of $G$ and $L_i$ back to $U$ and $W_i$ respectively. This formulation allows a projection killing central directions when using the simply connected cover of the derived dual group. It assumes the direction identifications and makes no assertion that an arbitrary tuple of subgroups has such coordinates.

Under these hypotheses the statement gives both

* finiteness of `LeviCharacterQuotient`, the group $(\bigcap_i L_i)/G$ using the subgroup of the intersection induced by $G$, and
* for each $i$, the inclusion $R^\circ\subseteq L_i^\circ\cdot(\bigcap_{j\ne i}L_j^\circ)$, with identity components computed by `dualNeutral`.

The second conclusion suffices to represent every element of $R^\circ$ as a product as on p. 126. In a one-element tuple the empty intersection in Lean is the ambient torus, so inclusion expresses the required factorization also in that case. Neither the statement nor its hypotheses require the full fixed centres to be connected.
