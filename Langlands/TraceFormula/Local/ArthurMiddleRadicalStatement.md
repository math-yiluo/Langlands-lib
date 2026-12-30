# Radical coordinates for the middle quotient

Arthur, *The local behaviour of weighted orbital integrals*, §6, p. 251,
after (6.2), integrates over a radical and a compact factor. Consider the
single-place case with \(Q=G\). `ArthurMiddleRadicalStatement` gives a
version of this step for the twisted centralizers occurring in the terms of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2 (2), pp. 185–186.

Take `LeviCoordinates` over a nonarchimedean local field of characteristic
zero, with affine groups \(M,G\) locally of finite type. Fix semisimple
centralizer models for \(s\) on the Levi side and its twisted image on the
ambient side. Assume a morphism between the neutral centralizers inducing
the given inclusion in \(G\). Write \(K\) for the rational points of the
ambient neutral centralizer in \(G(F)\), and \(H\) for the image of the
Levi neutral centralizer on rational points inside \(K\). Let \(P,N\) be
the intersections of \(K\) with the original parabolic and its unipotent
radical on rational points.

Then \(P,N\) are closed in \(K\), \(P\backslash K\) is compact, \(H\)
normalizes \(N\), and multiplication gives a homeomorphism
\(H\times N\to P\). For any left Haar measures \(dk,dn\) and any
`OrbitMeasure` for \(H\backslash K\) relative to \(dk\), there is a
nonnegative continuous compactly supported real function \(b\) on \(K\)
such that \(\delta=b\,dk\) is finite, concentrated on the topological
support of \(b\), and
\[
  ((n,k)\mapsto Hnk)_*(dn\times\delta)=\nu_{H\backslash K},
\]
where the right side is the specified quotient measure.

The formulation combines the cocharacter description in
`ArthurMiddleLeviStatement` on rational points with the measure identity
in `ArthurMiddleMeasureStatement`. A density on \(K\) supplies the compact
factor without choosing a compact subgroup giving an Iwasawa decomposition.
