# The degree-one comparison from geometric cocharacter data

`RelativeCentre.LatticeSquare` gives sufficient lattice hypotheses for
the comparison in `DegreeOneSquare` between the degree-one index of
Labesse, *Stable twisted trace formula, elliptic terms*, IV.1, p. 511,
and the image on components in Kottwitz–Shelstad, *Foundations of
twisted endoscopy*, §6.4, pp. 99–100, following (6.4.13).

Write \(X\) for geometric cocharacters. The two integral presentations
identify the cokernels of
\[
 X(T_{\rm sc})\xrightarrow{X(r)} X(T),\qquad
 X(T_{\rm sc})\xrightarrow{X(vr)} X(V)
\]
with the ambient and relative character groups, respectively. They
must carry the map induced by \(X(v)\) to `difference A`. The remaining
hypothesis is rational. Each Galois-fixed element of the second kernel
must have a nonzero natural multiple in the image of \(X(S_{\rm sc})\).
The file does not construct these presentations.

## Proof

The derived cover is finite and the derived subgroup inclusion is a
closed immersion. Restriction of their composite to the tori, followed
by base change, gives a finite map. Thus `cocharacterMap_r_injective`
holds. Evaluating the resolution identity at the identity morphism of
\(S_{\rm sc}\) and applying base change gives `cocharacterMap_complex`.

`LatticeSquare.degreeOne` uses `torsionEquiv` for the ambient row and
`toTorsion` for the pair. Naturality under postcomposition by \(v\)
gives commutativity. The complex identity and the lifting hypothesis
allow `toTorsion_eq_one_iff_cover` to identify the classes mapping to
one with the image from the covering torus. This supplies the kernel
condition in `DegreeOneSquare`. With reductivity of the matrix model
and the diagonal Cartan condition on the endoscopic dual group,
`LatticeSquare.comparison` applies `degreeOneComparison` to give a
bijection from the image on central components to the degree-one
cokernel.
