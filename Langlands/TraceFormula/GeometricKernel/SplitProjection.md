# Fixed and complementary split coordinates

Let \(J\) be a set of simple-root orbits. Write \(X_J\) for the space of
ordinary relative coroot coordinates, \(Y_J\) for `Relative b.perm J`,
and \(L_J\) for the projection given by orbit means of fundamental
weights. In `Ordinary.Truncation.Data`, `splitProjection` is the linear
map \(p_J=L_J\circ v_J:X_J\to Y_J\), where \(v_J\) is `splitHeight`.

`splitSection` gives a canonical right inverse \(s_J\). The construction
uses `ProjectionProof.bijective_ker` to lift \(y\in Y_J\) to the unique
fixed vector in the relative space with these orbit weights. The outside
fundamental weights of that vector give \(s_J(y)\). To compare the two
choices of reflection data in this calculation, `common_span` identifies
their full coroot spaces via the annihilator of the restricted group
characters. Thus `relativeSplitVector_weightCoordinate` reconstructs the
fixed lift, proving `splitHeight_section` and `splitProjection_section`.
In the other direction `relativeSplitVector_weight` gives injectivity of
the split height. If the torus action fixes every vector, the projection
itself is bijective. This includes the identity action.

`splitEquiv` identifies \(Y_J\times\ker p_J\) with \(X_J\) by
\((y,w)\mapsto s_J(y)+w\). Its inverse sends \(u\) to
\((p_J(u),u-s_J(p_J(u)))\). In these coordinates `splitGamma_equiv`
expresses the translated cutoff at parameter \(t\) as its value at
parameter zero on \(s_J(y-L_J(t))\). This follows from `gamma_congr`
because both projected arguments agree. In particular the cutoff imposes
no restriction on \(w\). This linear decomposition makes no choice of
Haar normalization on the kernel.
