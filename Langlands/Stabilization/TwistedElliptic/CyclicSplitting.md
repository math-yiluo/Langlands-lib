# A cyclic splitting field for a maximal torus

Let \(G\) be connected reductive over a number field \(F\) and \(i:T\to G\)
a maximal torus over \(F\). Suppose that \(T\) splits over a normal extension
\(E/F\) inside the chosen algebraic closure and that \(\operatorname{Aut}_F(E)\)
is cyclic. Then `cyclic_of_torus_splitting` shows that the absolute Galois
group modulo the kernel of its action on \(\pi_1(G)\) is cyclic. For a split
maximal torus `cyclic_of_split_maximal_torus` takes \(E=F\).

## Passing from cocharacters to the fundamental group

The construction `torusProjection` replaces the torus in `chosenChoice` by
\(T\), takes the quotient of \(X_*(T_{\bar F})\) by the coroot image, and
compares that quotient to the one for the original choice. Surjectivity and
Galois equivariance follow from the quotient map and
`algebraicFundamentalGroupComparison`. The number field hypothesis provides
the separable closure needed in this comparison.

Every geometric cocharacter descends to \(E\) by
`cocharacterLattice.towerExtension_bijective`. Compatibility of extension
with Galois action shows that an automorphism fixing \(E\) fixes all such
cocharacters. Projecting gives `restriction_ker_le_fundamental`. The
quotient by the restriction kernel is isomorphic to a subgroup of
\(\operatorname{Aut}_F(E)\), hence cyclic. It surjects onto the quotient
for the fundamental group.

## Arithmetic application

By `shaOrder_iff_hasse_of_cyclic`, under these same splitting assumptions
the equality of the orders of `ShaOne G` and `Singular.DualCentreSha hG`
is equivalent to triviality of `NumberFieldHasseKernel F G`. The module
deduces the equality for adjoint groups and for the indicated norm-one
isometry groups of nondegenerate quadratic forms using `ClassicalHasse`.
For a simply connected derived subgroup it transports simple connectivity
to the derived subgroup in `chosenChoice` by uniqueness and applies
`shaOrder_of_cyclic` from `CocenterOrder`.
