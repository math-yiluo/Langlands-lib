# Coroots of an admissible torus lift to the simply connected torus

The resolution `T.R` provides a maximal torus $T_{\rm sc}$ of the simply connected
cover $C$ of the derived group, with $r : T_{\rm sc} \to T$ and with the points of
$T_{\rm sc}$ equal to the preimage of the points of $T$ (`TorusResolution.preimage`).

* `choice`: the corresponding `AlgebraicFundamentalGroup.Choice` (torus, derived
  group, cover).
* `scIso`, `scIsoC`: $T_{\rm sc}$ is isomorphic to the preimage torus `choice.scTorus`
  (the fibre product of $C$ and $T$ over $G$), compatibly with $r$ and `scToTorus`.
  The inverse is obtained with `exists_lift_of_range_le` from the preimage property,
  and `grp_cancel_mono` checks the two composites.
* `r_injective`: $y \mapsto r\circ y$ is injective on geometric cocharacters of
  $T_{\rm sc}$ (`AlgebraicFundamentalGroup.Choice.corootMap_injective`).
* `exists_coroot_lift` (characteristic zero): every coroot of the geometric root datum
  is $r \circ y$ for a cocharacter $y$ of $T_{\rm sc}$. This comes from
  `Choice.corootImage_eq_corootSpan`: the image of the cocharacters of the preimage
  torus is the coroot span.
