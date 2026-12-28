# Coroots of the stable centralizer in the fixed torus

`StableCorootImageStatement` isolates the geometric input in the first
part of the proof of Lemma II.4.4 in J.-P. Labesse, *Stable twisted trace
formula: elliptic terms* (2004), p. 495. The normalization is that of
Lemma II.4.1, pp. 493–494.

Work over a number field with a connected reductive group and a twisted
inner form of a quasi-split chart. Fix an elliptic special datum \(X\),
an elliptic endoscopic torus \(T\) and an alignment at the point of
\(X\). Write \(I\) for the stable centralizer and \(C_I\) for the
simply connected cover of the derived subgroup of \(I^\circ\).
The maximal torus \(S_{\rm sc}\) of \(C_I\) maps to the ambient cover
torus \(T_{\rm sc}\) using the resolution map `X.R.f` and the inverse of
the alignment `a.sc`. Let \(g\) be a factorization of this map through
\(U_{\rm sc}=T_{\rm sc}^{\theta}\), with inclusion `T.j`.

For every geometric root and coroot pair of \((C_I,S_{\rm sc})\) with
coroot \(\nu\), the statement asks for an ambient root orbit with norm
coroot \(b\) such that

* \(g_*\nu=b\), or
* \(g_*\nu=2b\) and the restricted root is multipliable.

Here `GeometricRoot.pairs` reads the pair from an absolute root datum.
An `OrbitRoot` includes both descended sums. Its `normCoroot` maps
under `T.j` to the sum of the lifted coroots over one orbit. The
predicate `Short` expresses that twice the restricted root is also
a restricted root, the type 2 case of Labesse's formula. Only the
possible images of coroots are retained. The formula in the paper also
identifies the restricted roots and specifies when they occur.

This file states the comparison. `PreFactorReduction` derives the
factorization from it for any character satisfying the kernel condition.
