# Galois stability of the endoscopic Weyl group

The root pairs of a good pre-index already give enough information to
control Galois conjugation of its Weyl group. This allows the transport
argument to proceed without realizing the pairs in a quasi-split group.

## Simultaneous action on the two lattices

For a commutative group scheme \(S\) over \(F\), `GeometricRoot.galoisPair`
is the product of the existing Galois representations on the geometric
characters `Ch S` and cocharacters `Adelic.X S`. Thus
\(\sigma(\chi,\nu)=(\sigma\chi,\sigma\nu)\), exactly the action used in
`GeometricRoot.Stable` in `EndoscopicRoots`. For a stable set of pairs,
membership is equivalent before and after this operation. The reverse
implication to stability follows by applying \(\sigma^{-1}\).

## Evaluation on geometric points

Write \(E_{\chi,\nu}(x)=\nu(\chi(x))\). The key identity
`EndoscopicTorus.atGeom_pair_galois` is
\[
  E_{\sigma\chi,\sigma\nu}(\sigma x)=\sigma E_{\chi,\nu}(x).
\]
The two lattice actions involve transport of morphisms along a base
automorphism. To compare them with the action on points, `descent_pair`
first works over an arbitrary base change and on an arbitrary test
object. Descending the value of the transported composite at \(y\)
gives the original composite evaluated at the descent of \(y\).
Indeed, `cocharacterLattice.descentPoint_transport` moves descent past
the cocharacter, and `characterLattice.transport_points` evaluates the
character. The changes of coordinates on the points of
\(\mathbb G_m\) cancel.

Suppose a transformation \(e\) on test points satisfies
\(\operatorname{desc}(e(y))=y\circ\tau\) for a fixed test morphism
\(\tau\). Applying the preceding identity to \(e(y)\) and using
associativity gives equal descents for the transported composite at
\(e(y)\) and for \(e(E_{\chi,\nu}(y))\). Injectivity of descent gives
`conjugate_pair`. The proof passes to geometric points via `geomEquiv`
in `atGeom_of_rational` and `atGeom_pair_of_descent`. For the identity
test object over the spectrum of the algebraic closure, take
`rationalConjugate` for \(e\) and the morphism of `galoisIdentityTestIso`
for \(\tau\). The required descent formula is
`descentPoint_rationalConjugate`.

## Reflections and transport

By `Reflects` in `EndoscopicWeyl`, the reflection associated with
\((\chi,\nu)\) sends \(x\) to \(x/E_{\chi,\nu}(x)\). Applying the
evaluation identity at \(\sigma^{-1}x\) shows that conjugation by
`T.gal σ` takes this reflection to one for \((\sigma\chi,\sigma\nu)\).
If the endoscopic pairs are stable, each generating reflection therefore
lies in the inverse image of the endoscopic Weyl group under conjugation.
`endoWeyl_stable_of_pairs` extends the inclusion to the generated
subgroup by `Subgroup.closure_le`.

For \(w\) in the Weyl group of a good pre-index,
`PreIndex.related_of_mem_weyl_of_comparison` obtains ambient containment
from `EndoscopicWeylStatement` and matching of roots from
`matchesRoots_of_mem_weyl` using reducedness. The Galois discrepancy
\(w(\sigma w^{-1}\sigma^{-1})\) belongs to the same subgroup by the
stability just proved. This gives the self-relation required by
`endoscopicTransport_of_related` in `EndoscopicTransportReduction`.
Consequently `endoscopicTransport_of_comparison` deduces
`EndoscopicTransportStatement` from the Weyl comparison and the six
transport inputs of that module.
