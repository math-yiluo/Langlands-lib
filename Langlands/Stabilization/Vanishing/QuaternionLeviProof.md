# Proof of the missing Levi for the diagonal torus of GL₂ against GL₁(D)

`Langlands.Stabilization.Vanishing.quaternionLevi` proves `QuaternionLeviStatement` of
[DivisionLevi](DivisionLevi.md). The global and local assertions are applications of
`divisionLevi` ([DivisionLeviProof](DivisionLeviProof.md)); the Levi assertion is a
computation with the dynamic subgroups of $\mathrm{GL}_2$.

## Base change of the unit group

For a field extension $L/K$ and an $L$-algebra $E$, `tensorCancel` is the isomorphism of
$E$-algebras $E\otimes_K A\to E\otimes_L(L\otimes_K A)$, $e\otimes a\mapsto
e\otimes(1\otimes a)$. It is the inverse of Mathlib's linear
`TensorProduct.AlgebraTensorModule.cancelBaseChange`, shown to be multiplicative on pure
tensors; Mathlib's algebra version requires commutative factors, and $A$ need not be
commutative. It is natural for maps of $L$-algebras (`tensorCancel_naturality`).

`unitsBaseChangePointsEquiv` identifies the points of the base change of
$\mathrm{GL}_1(A)$ to $L$ over an $L$-scheme $T$ with the units of
$\Gamma(T)\otimes_L(L\otimes_K A)$: it composes the base-change adjunction
`GroupScheme.baseChangePointsEquiv`, the point model `FiniteAlgebraUnits.pointsEquiv`
over $K$ and `tensorCancel`. Its naturality and that of the point model of
$\mathrm{GL}_1(L\otimes_K A)$ give `unitsBaseChangeIso` by the Library construction
`isoOfPointModels`. The section algebra structures are those of
`CentralSimpleUnits.Splitting`.

`unitsComponents_local`: every local component of a global K-group whose components are
$\mathrm{GL}_1(D)$ is isomorphic to $\mathrm{GL}_1(F_v\otimes_F D)$. A local index is
the localization of a global index by `GlobalKGroup.onto` applied to $\{v\}$; the
isomorphism is the inverse of the localization isomorphism, the base change of the
global isomorphism and `unitsBaseChangeIso`.

## Noncommutativity

`exists_mul_ne_of_central`: if a central algebra $D$ with a basis indexed by `Fin 4` were
commutative, every element would be central, hence a scalar, and $D$ would be contained in
the span of $1$, of dimension one. `exists_mul_ne_baseChange` passes noncommutativity to
$L\otimes_F D$ through `exists_units_ne_of_noncomm`.

## The diagonal torus is a Levi subgroup

Let $\zeta$ be the diagonal cocharacter of $\mathrm{GL}_2$ with the injective weight
`regularWeight` $k\mapsto k$. For an injective weight the block Levi subgroup functor
consists of the diagonal points, so the diagonal torus represents the centralizer
$Z(\zeta)$ (`range_diagonalTorus_eq_blockLevi`): a diagonal invertible matrix is the
image of the family of its diagonal entries (`diagUnits`). The Library represents the
dynamic parabolic and unipotent subgroups by the block parabolic and block unipotent
group schemes. `isLeviIn_diagonalTorus` factors the diagonal torus and the block unipotent
group through the block parabolic, obtains the geometric unipotent radical from
`dynamicGeometricUnipotentRadical`, the reductivity of the split torus from
`IsSplitTorus.isConnectedReductive`, and the rational Levi property from
`Dynamic.isRationalLeviSubgroup_of_geometricUnipotentRadical`. The block parabolic is
parabolic by `isParabolicSubgroup_of_range_eq_dynamicParabolic`.

`isLeviIn_diagonalLevi` transports this to the quasi-split component through the inverse
of $e$. The rational Levi property of $l\colon T\to P$ does not involve the ambient
group. The composite $P\to\mathrm{GL}_2\to G^*$ is closed, and its range is the dynamic
parabolic of $\zeta$ composed with $e^{-1}$ by `Dynamic.parabolic_eq_comap_of_iso`, so it
is parabolic by `isParabolicSubgroup_of_range_eq_dynamicParabolic` for the connected
reductive group $G^*$.

## Assembly

The global assertion is `divisionLevi` over $F$ for the components of $G$, with
noncommutativity from `exists_mul_ne_of_central`. The local assertion at a place $v$ is
`divisionLevi` over $F_v$ for the algebra $F_v\otimes_F D$ with the base-changed basis,
using the hypothesis that its nonzero elements are units, `exists_mul_ne_baseChange` and
`unitsComponents_local`.
