# Matrix realizations and the normalization of the elliptic trace

The conventions are those of Labesse, §§V.1 and V.4, pp. 521 and 528–529,
Kottwitz–Shelstad, §6.4 and §7.4, pp. 97–101 and 114–115, and
Mœglin–Waldspurger, VI.5.1 and VI.6.2, pp. 693 and 706. The comparison
below is a deduction from the character diagram and the two matrix
realizations in `MatrixPairing`. The number field belongs to `Type`.

## One marked representative

Let $A$ be a geometric representative with measures $m$ and let $P$ pair
its ambient and endoscopic groups with a matrix datum $U$. Use the global
coefficient model `P.globalData`. In addition to the hypotheses in $P$,
`comparisonWitness` assumes the following.

* `Cartan` and `Transports` hold at the marked torus. These give control of
  normalizers and of the actions of geometric and matrix automorphisms on
  the marking.
* Characters annihilating all coroots extend from each of the two marked
  tori. `InnerCentreDualityStatement` supplies the duality between adelic
  cohomology and the dual centre for inner forms.
* `HasDiagram hG θ U` means that at some rational elliptic point with a
  resolution there is a `RestrictionIndices` diagram. This includes the
  comparison involving the degree-one cokernel of the resolution. The
  point and resolution may depend on $U$.

The ambient extension gives the integral rational pairing via `P.pairing`.
Both extensions together give equality of the ranges in the marked
character lattice by `ranges_of_annihilators`, hence a conorm identification
for the measures $m$. Apply inner-form duality with the torus choice in
the ambient group and its quasi-split specialization with `P.choiceH` in
the endoscopic group. `P.diagonal` gives the diagonal Cartan and
`P.automorphismLifts` supplies the common group of lifts. These constructions
and the given diagram fill `CoefficientConversion.ComparisonWitness`.

With a reductive matrix model and the connected Tamagawa, split measure
and elliptic index statements, `coefficients` applies the formulas for this
witness. The Jacobian $J(L)$ is positive and equals the split determinant
$j$ of the global model. For the given elliptic and stable measures,

\[
 a(E)=\iota_{\rm KS}=J(L)\,i_{\rm MW},\qquad
 a(E)/J(L)=i_{\rm MW},\qquad
 a(E)=i_{\rm MW}\ \Longleftrightarrow\ J(L)=1.
\]

## A fixed family

`family` assembles a model for every representative from the supplied
pairings. `of_matching` applies `NormalizedExpansion.of_matching` with the
witness just constructed at each representative. It assumes the elliptic
stabilization statement, the comparisons above, quasi-semisimplicity,
split regularity, a character trivial on rational points, a system of
representatives and rational elliptic classes, and a fixed family of test
functions matching on all corresponding central translates. It gives
averaged matching and summability, the trace expansion with the KS
coefficients and the expansion of the rational sum with the MW coefficients.
The result does not assert existence of the matrix pairings, diagrams or
matching family.
