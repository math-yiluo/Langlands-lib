# Descent of the comparison outside a finite set

This is a sufficient criterion for `Enlargement.Inner.OutsideMap` in
`SpecialTransport`. It comes from comparing the two Galois actions in
`InnerOutsideComparison` on the geometric image of the stabilizer.

Write \(K=\overline F\) and \(A=\mathbb A_F\). For a place \(p\),
`GeometricTransport.specialize` is the map
\(K\otimes_F A\to K\otimes_F F_p\) induced by the projection at \(p\).
The subgroup `GeometricTransport.away H s` consists of points specializing
to the identity at every place in \(s\). Transport along a \(K\)-isomorphism
commutes with specialization, and conjugation preserves and reflects the
identity. Thus `conjugate_mem_away` works for any conjugating point.
For affine \(H\), the injection \(F_p\to K\otimes_F F_p\) induces an
injection on points by evaluation of regular functions. Hence
`mem_outside_iff` detects the outside condition on adelic subgroup elements
after extension to \(K\otimes_F A\).

Let \(i:I\to H\) be the inclusion in the enlargement. For a geometric
adelic point \(z\) of \(H\), `Enlargement.CentralAway` requires each
discrepancy \(d_\sigma\) at \(z\) to commute with every element of the
geometric image of \(i\) trivial on \(s\). For the comparison
\(f(w)=z\,Y.\mathrm{wide}(w)\,z^{-1}\), `conjugate_action` gives
\[
  f(\sigma w)=d_\sigma\,\sigma(f(w))\,d_\sigma^{-1}.
\]
Under the stated condition, if \(f(w)\) lies in that image and is trivial
on \(s\), then \(w\) is fixed by \(\sigma\) exactly when \(f(w)\) is.

`Enlargement.Inner.exists_outsideMap_of_centralAway` applies this to
\(z=i(y)x\). Multiplication of the conjugator on the left by \(i(y)\)
does not change the test for membership in the geometric image of \(i\).
Consequently the extended outside stabilizer maps to fixed points in that
image trivial on \(s\). Each such point descends to the adelic image of
\(i\), since the closed immersion gives a unique geometric preimage,
which is therefore fixed (`exists_adelicImage`). Conversely, applying
\(f^{-1}\) to an extended point of the outside adelic image gives a fixed
point that descends to the outside stabilizer. Both directions use
`exists_extend_of_fixed` from `AdelicChartDescentProof`. The resulting
equality of extended subgroups gives the topological comparison by
`exists_outsideMap_iff` for `GlobalOutsideMap`. Specialization of that
uniform correction gives `OutsideMap` by `GlobalOutsideMap.outsideMap`.

For any `OutsideMap`, `OutsideMap.local_formula` gives a single conjugator
at a specified place for all elements of the outside subgroup. Off the
exceptional set this follows from naturality of transport applied to the
specialized equality, using `specialize_extend` to identify both local
projections after extension of coefficients. At an exceptional place both
projections equal the identity, so one may use the identity conjugator.

This argument assumes centrality for the specified \(s\) and \(y\).
It does not require admissibility or establish the existence of such
\(s\) and \(y\) for an admissible point.
