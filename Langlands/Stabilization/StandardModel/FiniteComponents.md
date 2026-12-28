# Finitely many components of an algebraic matrix group

Suppose infinitely many group elements represent distinct components.
Apply `CountableLocus.thin` to their matrix and inverse coordinates.
Choose two distinct representatives \(a,b\) from the resulting
infinite subfamily. Translate the tests of `EigenvalueGroup` by
right multiplication by \(a^{-1}\) and by \(b^{-1}\).

Each translated test is nonzero at its own representative and
therefore nonzero cofinitely. `CountableLocus.simultaneous` produces
a point passing both families and satisfying all equations of the
group locus. By `Algebraic.locus` this is the coordinate point of a
group element \(x\). The interpolation criterion puts both
\(xa^{-1}\) and \(xb^{-1}\) in the identity component, contradicting
the choice of representatives.

Applying this to a section of the quotient map proves finiteness of
the component group and nonvanishing of `componentOrder`.
