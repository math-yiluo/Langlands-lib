# Endoscopic characters of a stable centralizer

For a number field \(F\), let \(I\) be the stable centralizer of a
rational quasi-semisimple element in the twisted chart of a connected
reductive group \(G\). Fix a resolution `R` with complex
\([S_{\rm sc}\to T_{\rm sc}\to V]\) in degrees \(-2,-1,0\).

## Topology

Evaluate regular functions on \(V(\mathbb A_F)\) in the topological
adele ring. Give each of the two groups
\[
 H^0_{\rm ab}(\mathbb A_F,I\backslash G),\qquad
 H^0_{\rm ab}(\mathbb A_F/F,I\backslash G)
\]
the finest group topology making its edge map from
\(V(\mathbb A_F)\) continuous. The edge takes a point to a cocycle
supported in the last term, using the coefficient projection for
adelic classes. The ambient group \(H^0_{\rm ab}(\mathbb A_F,G)\)
uses the same construction with \(T\) in degree zero.

This choice extends the open subgroup convention in Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, Appendix C.1, pp. 146–147. Their
two-term complex has its last torus in degree one. For adelic classes,
the ordinary adelic points modulo rational points are open in the
Galois invariants of the adelic-class coefficient of a torus. Consequently
using the edge from adelic points gives the same convention in the
two-term case. In the three-term model the construction still uses
translates of this edge image. Openness of the two edge maps and the
Hausdorff and local compactness assertions are included in the statement.

## Dual groups

Following Labesse, *Cohomologie, stabilisation et changement de base*,
§1.8, p. 43, and *Stable twisted trace formula*, IV.3, pp. 516 and 518,
and V, pp. 524–525, define
\[
 \mathfrak K(I,G;F)=
 \operatorname{Hom}_{\mathrm{cts}}
 \bigl(H^0_{\rm ab}(\mathbb A_F/F,I\backslash G),\mathbb S^1\bigr).
\]
`TorusResolution.K` uses the Pontryagin dual with its compact-open
topology. `AdelicK` uses adelic coefficients. `K₁` is the subgroup
annihilating the image of `ambientToClasses`.

`EndoscopicCharacterStatement` asserts the topology properties above,
continuity of the projection to adelic classes and of the map from
ambient cohomology, closedness of the ambient image, and compactness of
its cokernel \(E(I,G;\mathbb A_F/F)\). Pullback from this cokernel is
asserted to identify its Pontryagin dual topologically with `K₁`.
For two resolutions of the same inclusion the statement also asks for
topological group isomorphisms on both cohomology groups that commute
with projection and preserve the ambient image in adelic-class
cohomology. This expresses independence up to compatible isomorphism,
without asserting uniqueness. The file gives the constructions and
the statement, without proving these properties.
