# Geometric comparison of special factorizations

The comparison uses the original quasi-split group with its identity
inner form. For an identification by $y$ and an alignment $A$, the test
maps are induced by conjugation by $f=i'(A.k)y^{-1}$. The inner
comparison supplies compatible isomorphisms of both covers over the
algebraic closure, hence equivalences on the geometric adeles identifying
the diagonal subgroups.

Choose a representative on the source side. `exists_translation`
constructs a matched representative on the target side, with the extra
right factor $f$, and compatible factorizations. The geometric
corrections come from factoring $f$ and the ratios between the two
descent cochains. `Translation.specialProduct` verifies their effects on
the cover factors and on all three twisted actions.

The alignment on the original maximal torus is conjugation by $f$.
`torus_discrepancy` realizes its Galois discrepancy by the translating
stable cover element. Applying `alignedCommutators` with
`enlargedCorrection` to this realization gives a single toral extension
for the stable and ambient equations.
