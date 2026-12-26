# Connected covolumes and outer automorphisms in the coefficient comparison

The two Tamagawa numbers in Labesse (2004), V.1 and V.4, come from
measures on the ambient and endoscopic groups over the number field.
[ConnectedTamagawa](ConnectedTamagawa.md) uses Labesse (2001), Corollary
3.6, p. 425, to express the connected normalization by an order in
adelic-class cohomology divided by the order of a localization kernel.
The [coefficient formulas](../Coefficient/Global.md) use complex dual
centres. This module derives the comparison of both normalizations
under explicit duality and automorphism hypotheses.

For a connected reductive group $G$ and a Galois module $X$ giving the
characters of its dual centre, `CentreDuality` asks for two identifications.

* On one resolution of the identity inclusion it identifies
  $H^1_{\rm ab}(\mathbb A_F/F,G)$ with the torsion in $X_\Gamma$ as a group.
* It identifies the set of locally trivial classes in $H^1(F,G)$ with
  the complex characters of $\ker^1(F,\widehat Z)$, where $\widehat Z$
  has character module $X$. This formulation requires no group operation
  on nonabelian cohomology.

`component_card` uses the resolution independence in
`ConnectedTamagawaStatement` and [component duality](../../Endoscopy/LocalDuality/Components.md).
The latter identifies the components of the fixed dual centre with
the characters of the finite torsion group. `kernel_card` uses
`kerOneFacts` for finiteness. In both arguments the complex character
group of a finite abelian group has the order of the original group.
Division gives `order`. For the converse direction in `tamagawa_iff`,
the resolution in the first identification serves as the witness for
`HasConnectedOrder`. Thus the equivalence applies to an arbitrary adelic
measure, with `IsCovolume` retaining its fundamental domain and logarithmic
strip conditions. `fixed_covolumes` uses `fixedCoordinates` to express
both numerators as component counts of the actual matrix centres.

For the outer factor of Kottwitz–Shelstad (1999), §2.1, (2.1.8),
`AutomorphismLifts` asks for a common group mapping onto the geometric
automorphisms and generating the matrix automorphisms together with the
kernel of their outer action. Membership in the geometric Weyl group
must detect membership in that kernel. The two pulled-back subgroups
then coincide. Surjectivity preserves the geometric index, and normality
of the matrix kernel identifies its relative index in the image with
its index in the generated group. This proves `AutomorphismLifts.outer`.

`invariants` applies these arguments to the two chosen measures in
[CoefficientConversion](CoefficientConversion.md). The construction of
the duality identifications for the actual character lattices and the
construction of the compatible lifts remain hypotheses. The comparison
of the split Haar ratio and the cohomological index is separate.
