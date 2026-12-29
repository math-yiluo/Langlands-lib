# The subgroups in Arthur's three integrations

In §6, p. 250 of *The local behaviour of weighted orbital integrals*,
J. Arthur expands (6.1) using the centralizers of the element and of its
semisimple part. `ArthurCentralizersStatement` isolates the group and
Haar measure facts used in that step for a local twisted Levi space.

Work over a nonarchimedean local field of characteristic zero. Fix
`ArthurData` \(X\), a point \(p\) of the Levi space, Jordan data \(J\)
writing \(p=us\), and a `PointCentralizer` \(C\) for \(p\) in the Levi.
Use \(i\) for the Levi group embedding from the base parabolic, and write
\(\tilde s\) for the image of the twisted point \(s\). In the ambient
rational points the proposition asserts a chain of closed subgroups
\[
 Z=i(M_p(F))\ \le\ H=i(M_s(F))\ \le\ K=G_{\tilde s}(F).
\]
Here subscripts denote algebraic identity components of twisted
centralizers. Both \(H\) and \(K\) admit right invariant left Haar measures,
and the image \(u_0\) of the unipotent part lies in \(H\).

For \(h\in H,\ x\in K,\ y\in G(F)\), all weights indexed by `leviSpaces R a`
take the same values at \(hxy\) and \(xy\). Put \(b=i(X.\mathrm{cen}(t))\)
for any torus parameter. Twisted conjugation of the image of
\(X.\mathrm{cen}(t)p\) by \(hxy\) gives
\[
  y^{-1}\bigl(x^{-1}(b\,h^{-1}u_0h)x\,\tilde s\bigr)\theta(y).
\]
In particular the inner variable acts on the unipotent part. This identity
does not remove a character evaluated at \(hxy\).

The first inclusion comes from the fixed subspace of the adjoint action
of \(p\) lying in that of its semisimple part. The commuting unipotent
factor gives a generalized fixed vector, and semisimplicity makes it fixed.
In characteristic zero this tangent inclusion gives the inclusion of
connected subgroups. The second inclusion uses the centralizer map in
the Jordan data. The neutral semisimple centralizers are reductive, so
their rational points are unimodular, and the closed embeddings transport
the Haar measures to the displayed images. Levi invariance gives the
weight formula. The twisted stabilizer equations for \(h,x\) and the
commutation of \(b\) with \(h\) give the conjugation formula.
