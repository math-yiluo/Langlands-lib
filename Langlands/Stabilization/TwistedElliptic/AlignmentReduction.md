# Alignment from generation of the fixed subgroup

`SpecialData.resolutionAlignment_of_generation` is a conditional construction for the choice of common torus terms in Labesse, *Stable twisted trace formula: elliptic terms*, §IV.3, p. 518. It starts with a special datum, hence with a stable model $I_q$, a resolution of it and a connected enlargement. For any admissible torus $T$ containing $q$, it constructs another resolution of this same model aligned with $T$, assuming `FixedTorusGenerationStatement`. No ellipticity is needed for this construction.

Write $H=T^\theta$ and $u:U_{\rm sc}\to G^*$ for the map from the fixed torus of the simply connected cover torus. The twist compatibilities `r_twist` and `j_twist` give `fixedCover_le`, which puts the image of $u$ in $H$.

## Closed subgroups and the stable model

`fixed_le_of_generation` proves that a closed subgroup containing the twisted center and the image of $u$ contains $H$. Indeed, by generation each geometric point of $H$ is a product of a central point and a point in the image. The central point is fixed since the other two points are fixed. Smoothness of $H$ allows `range_le_of_algebraicClosurePoints` to extend the containment to subgroup functors.

To put $u$ in $I_q^\circ$, `connected_le_neutral` first extends scalars to the algebraic closure. The image lies in the full fixed group for $\operatorname{Ad}(q)\theta$ by `mem_fixed_iff_of_torus`. Its source is connected, so the map factors through the identity component of the full group. That component maps into the identity component of the stable group by `range_identityComponent_full_le`. The geometric comparison `StableModel.identityGeometricIso` and fpqc descent give the required containment over the ground field. Together with `StableModel.twistedCenter_le`, generation now gives $H\subset I_q$.

## Choosing the torus

Take the schematic image of $U_{\rm sc}$ in $I_q^\circ$. This is a torus, which extends to a maximal torus $S_0$ of $I_q^\circ$. Its centralizer in the ambient group is closed and contains the twisted center and the image of $u$. By generation it contains $H$. Reversing the commutation relation gives $S_0\subset C_{G^*}(H)=T$. This is the argument of `torus_le_of_generation` and `exists_maximal_of_generation`.

`derivedCoverMaximalTorusComap` gives a maximal torus over $S_0$ in the simply connected derived cover of $I_q^\circ$. Its image lies in $T$ by construction. The inclusion $H\subset I_q$ and `EndoscopicTorus.toralCentralizer_eq` identify its toral centralizer with $H$. Finally `SpecialData.resolutionAlignment_of_toralCentralizer` builds the aligned resolution.
