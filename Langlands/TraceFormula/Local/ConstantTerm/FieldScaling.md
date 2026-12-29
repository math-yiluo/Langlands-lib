# Compact bounds for the field modulus

The GL₂ column problem needs control of scalars without any assumed absolute
value compatible with the field topology. `scale` extends the multiplicative
character `distribHaarChar` of additive Haar measure by zero at zero. Write
\(v\) for this function. Its compact bounds follow directly from Haar volume
and the compactness lemmas of `LocalFieldInverseBound`.

For compact \(S\) choose a compact neighborhood \(V\) of zero. Comparing
\(xV\) with \(SV\) for \(x\in S\) bounds \(v(x)\) by the ratio of their
ambient volume bound \(\mu(SV)\) to \(\mu(V)>0\). Also, multiplication by
sufficiently small scalars takes the whole of a compact set into any given
neighborhood of zero, by continuity and compactness.

For a nondiscrete field, `exists_ne_zero_tendsto_pow_zero` gives a nonzero
scalar whose powers tend to zero. A sufficiently large power takes \(V\) into
itself while missing an open piece of its interior of positive volume. Thus
some nonzero \(t\) has \(v(t)<1\). Take a compact \(S\) containing either
\(z\) or \(z^{-1}\) for every \(z\), and bound \(v\) on \(S\) by \(A\).
If \(v(x)\le D\), choose \(n\) with \(v(t)^n(DA+1)<1\). Then \(t^n x\)
belongs to \(S\), since for a nonzero product the inverse alternative would
contradict that inequality. This puts the whole sublevel set in one compact
dilate. Finally, bound sums of two elements of scale at most one by compactness
and divide a general pair by the member of larger scale. The result is
\(v(x+y)\le C\max(v(x),v(y))\) with \(C\ge 1\).
