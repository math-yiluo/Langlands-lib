# A common torus for the cocenter and the adjoint quotient

For a connected reductive group $G$ over a field $F$ with cocenter
$q:G\to C$, `BorelQuotients` records a maximal torus $j:T\to G$ with two
maps. The composite $T\to C$ is a z-extension with induced torus kernel.
The other map $p:T\to P$ is an fppf quotient by $j^{-1}Z(G)$ with $P$
induced. The data retain both maps on the same torus so that one can lift
cocycles through the first and reduce them to the centre through the second.

`nonempty_borelQuotients` constructs these data when $G$ is quasi-split with
simply connected derived subgroup $D$. It takes $T$ inside a rational Borel.
`isInducedTorus_derivedIntersection` gives inducedness of $T\cap D$.
Maximality of this intersection in $D$ and the commuting inclusion square
allow `isZExtension_cocenter_restriction` to give the first map.

For the second map, `exists_induced_adjoint_quotient` needs only the
supplied Borel and maximal torus. Factor the map from $T$ to the adjoint
group through its image using `HomImage.exists_image`. The closed inclusion
of this image is a monomorphism, so the kernel is exactly the inverse image
of the full scheme-theoretic centre. Applying
`relativeBorelAdjointTorusWeilPresentation` over $\operatorname{Spec} F$
identifies the quotient with the torus of units of a finite étale algebra.
This is induced by `WeilGm.isInducedTorus_of_formallyEtale`. Composing the
quotient map with that isomorphism gives $p$.
