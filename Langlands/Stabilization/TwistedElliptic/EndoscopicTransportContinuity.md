# Continuity of induced transport on pre-endoscopic classes

`endoscopicTransportContinuity` proves `ContinuityStatement` from
`EndoscopicTransportReduction`. The proof uses the formulas in
`PreIndex.Lift.Induces` for a given transport. It needs no further
properties of goodness or relatedness once that transport is given.

Write \(T=I.T.R.V\) and \(U=J.T.R.V\) for the last tori of the complexes,
and \(e_I,e_J\) for the maps `preEdge`. By `continuous_of_coinduced`
it suffices to prove continuity of \(\varphi_* e_I\) on \(T(\mathbb A_F)\).
The criterion `Adelic.NormTest.continuous_of_norms` allows testing this
on the norms of all cocharacters over one finite Galois splitting field.

Choose the field \(E\) large enough to split both \(T\) and \(U\) and
to make the locally constant pair
\((\sigma,\tau)\mapsto (B.W_{\sigma,\tau}, B.V_\tau)\)
factor through restriction to \(E\) in its second variable. This uses
`exists_finiteGalois_rightInvariant₂` followed by taking a compositum.
On a point extended from level \(E\), `action_level_eq` shows that
Galois action also factors through restriction. The restrictions of
\(\sigma\tau\) and \(\sigma\tau'\) agree whenever those of \(\tau\)
and \(\tau'\) agree. Consequently the formulas for the two corrections
of \(\varphi\) satisfy the hypotheses of `CoeffComplex.Transport.onH0_norm`
on the class of each such point.

For a cocharacter \(\nu\) of \(T_E\), `exists_atWide_cocharacterValue`
gives a cocharacter \(\mu\) of \(U_E\) whose values are the images under
the geometric lift of the values of \(\nu\). This choice works for all
idèles \(b\). The formula for \(\varphi.c\) therefore carries
`ideleValue` for \((\nu,b)\) to `ideleValue` for \((\mu,b)\).
Use the same section of Galois restriction in both instances of
`normPoint_class`. After expanding `preEdge_eq`, the cochain calculation
gives
\[
 \varphi_*\bigl(e_I(N_\nu(b))\bigr)=e_J(N_\mu(b)).
\]
The right side is continuous in \(b\) by `continuous_normPoint` and
the coinduced topology at \(J\). This proves `continuous_on_norms`
and completes the continuity test at \(I\).
