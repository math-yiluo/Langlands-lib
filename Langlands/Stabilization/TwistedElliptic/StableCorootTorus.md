# Compatible tori in the connected stable centralizer

This module prepares the two torus squares used in `StableCorootImageProof`. Write $H=I_q^\circ$ for the connected stable centralizer, $T$ for the prescribed ambient torus and $U_{\rm sc}$ for the fixed cover torus.

`lift_torus_intersection` treats a connected reductive subgroup $H$ with a maximal torus $S$ mapping into $T$. A homomorphism into $T$ whose composite into the ambient group lands in $H$ lifts to $H$. Its image centralizes $S$, since both images lie in $T$ and the inclusion of $H$ is monic. The centralizer of $S$ in $H$ is $S$. Factoring through it and cancelling the inclusion of $T$ gives the required map to $S$.

`Alignment.stable_square` computes the composite from $S_{\rm sc}$ through the derived cover of $H$ into the ambient group. The resolution square, the alignment square and the compatibility of $g:S_{\rm sc}\to U_{\rm sc}$ identify it with the composite through $g$ and $U_{\rm sc}\to T$.

`Alignment.exists_stable_torus` uses `fixedTorusGeneration` and `exists_maximal_of_generation` to choose a maximal torus $S$ of $H$ mapping into $T$. The image of $U_{\rm sc}$ lies in $H$ by connectedness and fixedness at $q$. Applying the intersection lemma gives $w:U_{\rm sc}\to S$ whose composite into $T$ is the original map. Cancelling the closed inclusion of $H$ in the stable square shows that $w\circ g$ is compatible with the map from the derived cover of $H$.
