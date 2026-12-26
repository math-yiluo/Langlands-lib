# Strongly regular coarse classes

For a strongly regular rational point $s$ in the sense of
`Endoscopy.SimultaneousTransfer.Regular`, `regularClass` is the coarse
class indexed by its quasi-semisimple twisted conjugacy class. For a
connected reductive group over a number field,
`regularClass_eq_twistedClass` identifies its underlying set in the
adeles with the single orbit
\[
 \{g^{-1}s\theta(g)\mid g\in G(F)\}.
\]
The statement concerns rational twisted conjugacy.

The algebraic argument works in characteristic zero. A unipotent point in
the image of a torus becomes semisimple after scalar extension to an
algebraic closure, since the torus splits there. Uniqueness in the Jordan
decomposition makes that point trivial, and injectivity of scalar extension
gives the equality over the original field. For a smooth affine group with
torus identity component, `IdentityComponent.positivePowerPoint` puts a
positive power of any rational point in that component. If the image of
the original point is unipotent, this power has trivial image by the torus
argument. Uniqueness of unipotent roots then gives the same conclusion for
the original point.

In `eq_of_regular_semisimplePart` the unipotent factor is fixed by the
adjoint action of the twisted semisimple part, so it lifts to the smooth
centralizer in the regular model. Its neutral component is a torus. This
eliminates the unipotent factor even for a disconnected centralizer. To
finish, conjugate the Jordan decomposition back to $s$ and transport the
result on rational points through the principal embedding. Conversely a
twisted conjugate of $s$ has itself as semisimple part.
