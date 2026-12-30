# Constructing the quasi-split frame

`MW.Splitting.frame` constructs the data used on pp. 749–750 of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.1.1.

Take the Galois-compatible pinning preserved by the twist in the quasi-split chart. The inclusion of the descended torus is closed by faithfully flat descent, and maximality follows after comparison with the pinning torus over the algebraic closure. A fixed regular dominant cocharacter defines a preserved Borel containing this torus. For `rational_chamber`, transport the cocharacter through the descended torus. The action on the simple roots permutes the strictly positive pairings. The translated cocharacter is regular and dominant, so its dynamic parabolic is unchanged. The comparison of Galois transport with coefficient conjugation gives rationality of the Borel on points.

Apply `endoscopicTorusModel` to the descended admissible torus. The geometric and Weyl properties follow from `EndoscopicTorus.geometric`, `Geom.orbitProperties` and `EndoscopicTorus.weylProperties`. Equality of subgroup functors after base change identifies its geometric image with the torus of the preserved pair.

Finally, any representative of the ambient Weyl action normalizes the pinning torus and commutes with the twist on it. The neutral fixed group is reductive by `fixedNeutralReductive`. Thus `DynamicBorel.pinned_factor` expresses the representative as a product of a neutral fixed point and a torus point. Removing the torus point leaves the Weyl action unchanged. The resulting representative is twist-fixed as required.
