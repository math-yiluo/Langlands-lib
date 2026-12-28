# Galois-fixed geometric adelic cosets

`adelicComparison` proves `AdelicComparisonStatement`. For a connected
enlargement with ambient group $H$ and stabilizer $A$, it identifies the
original adelic cosets with the Galois-fixed classes of geometric adelic
points of $H$ modulo left multiplication by $A$. The identification detects
exactly the representatives in `AdelicPair.Presents`.

Let $p:H\to Y$ be the smooth surjective quotient by right multiplication
given by `smoothSubgroupQuotientExistence`. The description of its fibers
identifies the pullback of $p$ along itself with the projection
$H\times A\to H$ via $(h,a)\mapsto(h,ha)$. This is the pullback square of
`QuotientCell.multiplication_isPullback`. The connected group $A$ is
geometrically connected, so the projection has geometrically connected
fibers. This property descends along the surjection $p$.

The group $H$ is affine and its identity gives an adelic point. Together
with the quotient geometry these facts allow `GeometricLocalTensor.lift_adelic`
to lift the scalar extension of every adelic point of $Y$. Inverting the
source turns $p$ into a presentation $q$ for left cosets. A lift for $p$
becomes a lift for $q$ by inversion. Local sections for $q$ come from the
smooth surjective cover obtained by pulling back $p$.

`comparison_of_lifts` uses the descent argument of
`AdelicComparisonReductionProof` with these lifts. Each adelic coset has
a unique quotient value $d$ by restriction of the presentation. The class
of a lift of $d$ is fixed, and equality of classes is precisely equality
of geometric quotient values. Faithfulness of scalar extension on quotient
points gives injectivity. Conversely, a representative of a fixed class
has Galois-invariant quotient value. `exists_adelicPoint_of_fixed` descends
it, and the restricted presentation gives a coset with that value. Finally
`presents_iff_value` gives the required criterion on representatives.
