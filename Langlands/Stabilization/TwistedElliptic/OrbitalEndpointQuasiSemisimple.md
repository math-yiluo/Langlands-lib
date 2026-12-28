# Extending a preserved Borel pair to adelic endpoints

`orbitalEndpointQuasiSemisimple` proves
[`OrbitalEndpointQuasiSemisimpleStatement`](OrbitalEndpointQuasiSemisimpleStatement.md)
in `Langlands.Stabilization.TwistedElliptic`. The proof first works over
an arbitrary extension $K/F$ in the same universe. For the steps involving
adeles, $F$ is a number field and a choice of $F$-algebra map
$\varphi:\mathbb A_F\to K$ specifies the projection.

## Extension of the pair

`IsQuasiSemisimple.fieldExtension` starts with a pair $(B,T)$ preserved
by the twisted adjoint action at $p$ over $\bar F$. The Borel is geometric
because the algebraic closure map of an algebraically closed field is
bijective. `IsGeometricBorelSubgroup.baseChange` and
`maximalTorusBaseChangeForward` thus extend the two subgroups to $\bar K$
along `algebraicClosureEmbedding`. The map $T\to B$ extends as well.

The comparison `algebraicClosureBaseChangeIso` identifies this ambient
group with $(G_K)_{\bar K}$. Its naturality and compatibility of inner
automorphisms with base change identify the transported action with the
one defined by $\theta_K$ and $p_K$. For each member of the pair,
`preserved_range` uses compatibility of the subgroup range with base
change and then postcomposition by the comparison isomorphism. The
diagonal projection is $p_K$ by `OrbitalSign.projected_adelicPoint`.

## Geometric twisted conjugacy

For any geometric point of the adele spectrum, `OrbitalSign.endpoint_geometric`
lifts it to the cover in `AdelicCoset.localSection`. The cover is surjective
and locally of finite presentation, so `exists_lift_of_surjective` applies
over the algebraically closed coefficient field. Pulling the representative
back to this point gives the endpoint equation there.

`OrbitalSign.projected_endpoint_geometric` takes the point determined by
$\mathbb A_F\to K\to\bar K$. The pullback equivalence `baseChangePointsEquiv`
respects multiplication, inversion and the action of $\theta$. It also
identifies the geometric point of each projected rational section with
its restriction along the composite map. Thus for some
$x\in G_K(\bar K)$ the projected endpoint satisfies
$$
\delta_K=x^{-1}p_K\theta_K(x)
$$
over $\bar K$. By `EllipticTransport.quasiSemisimple` this carries
quasi-semisimplicity to $\delta_K$. The final theorem specializes both
results to the projections for every finite place and every real place.
The geometric representative does not imply a representative over $K$.
