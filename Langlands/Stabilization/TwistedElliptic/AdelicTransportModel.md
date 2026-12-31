# A local model and simultaneous charts for the stabilizer

`AdelicPair.transportCharts` constructs the data of
[AdelicTransportCharts](AdelicTransportCharts.md) for any representative
$x$ and place $p$. Write $k=F_p$ and take $E$ to be an algebraic closure
of $k$ with a chosen $F$-embedding of $\bar F$. Write $z$ for the
evaluation of $x$ in $H(E)$.

## The descended subgroup

Use the identity comparison of $H_{\bar F}$ with itself in
[InnerGeometricInclusion](InnerGeometricInclusion.md). The induced
transport on $E$-points is the identity, by cancellation of the base
change equivalence with its inverse. The comparison inclusion therefore
has image $z^{-1}A(E)z$ in $H(E)$.
[AdelicStabilizerTest](AdelicStabilizerTest.md) proves that this image
is stable under the Galois group of $E/k$. Apply
[InnerPointDescent](InnerPointDescent.md) to the smooth closed subgroup
to obtain a smooth closed subgroup $j:J\to H_k$ and a recovery
isomorphism $J_E\simeq A_E$.

The point criterion for this descent and naturality of the
base change equivalence identify the image of $J(k)$ with the group
`stabAt` at $p$. The placewise description of the adelic stabilizer
and [TraceDensityLocalModel](TraceDensityLocalModel.md) give topological
group isomorphisms from $J(k)$ and $A_k(k)$ to the respective one-place
subgroups of the stabilizer and the ordinary image.

## Differentials and charts

For a morphism $j:J\to H_k$ over a commutative $F$-algebra $k$ with
$J$ affine over $k$, `AdelicPair.CompatibleTransport` asks for a field
$E$ with compatible $F$- and $k$-algebra structures and a single
$E$-linear identification of the Lie kernels of $J$ and $A$ over $E$.
For every matrix representation of $H$, this identification must
intertwine the differentials of its restrictions along $j$ and the
inclusion of $A$, up to a conjugating matrix that may depend on the
representation.

For the descended subgroup, the recovery isomorphism on dual numbers
supplies the linear identification. For each matrix
representation $\rho$ of $H$, use the identity matrix to intertwine
$\rho$ with itself over $\bar F$. The tangent comparison of
[InnerTangentTransport](InnerTangentTransport.md) then conjugates the
two restricted differentials under that identification.

Compose the identification with the inverse base change isomorphism
for the Lie kernel of $A$. Since $A$ is connected reductive and the
restriction of a closed embedding to $A$ is closed, the pulled back
trace form on $A_k$ is nondegenerate. The matrix maps on the two slices
realize the two restrictions by the point formulas for $j$ and the
inclusion of $A$. Now
[TraceDensityCommonRegular](TraceDensityCommonRegular.md) provides
parameters and a tangent comparison matrix independent of $\rho$.
Apply this construction with the complete normed field at each kind
of place. Finally `exists_sliceComparison` uses the simultaneous
charts to normalize all the slice measures at once.
