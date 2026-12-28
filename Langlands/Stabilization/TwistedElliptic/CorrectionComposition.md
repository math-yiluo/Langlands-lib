# Composition of corrected alignments

Take two alignments between successive resolutions with maps
\((t,a,b,c)\) and \((t',a',b',c')\). Given a point \(k\) in the final
subgroup satisfying the ambient alignment equation for \(t't\),
`Alignment.compose` composes all four maps. Assume also that the
first alignment takes points of its torus central in the ambient
group to points central in the next ambient group.

Write \(Z,V,W\) and \(Z',V',W'\) for the two corrections. With the
conjugate maps of `CorrectionConjugates` and \(r'\) the covering map
of the middle resolution, `Correction.compose` uses
\[
\begin{aligned}
 Z''_\sigma &= a'Z_\sigma+Z'_\sigma t_\sigma,\\
 V''_\sigma &= b'V_\sigma+V'_\sigma c_\sigma,\\
 W''_{\sigma,\tau} &= a'W_{\sigma,\tau}
              +Z'_\sigma r' V_{\sigma,\tau}
              +W'_{\sigma,\tau} c_{\sigma\tau}.
\end{aligned}
\]
Local constancy follows from that of the constituent maps. For the
centre condition, if \(x\) is central in the ambient group and \(v(x)=0\),
then \(Z_\sigma(x)=0\) and \(t_\sigma(x)=t(x)\). The alignment square
gives \(v't(x)=0\), so the second centre condition applies.

`composite_discrepancy` expands the two successive discrepancies on
the ambient tori and uses the alignment squares for \(r',f'\) and the
quotient. `composite_second` expands the discrepancy of \(V''\) using
`actB` for the second alignment. Its term involving \(Z'_\sigma\)
is exactly the image under the final structural map \(f''\) of the
middle summand of \(W''\). The two second correction axioms give
the other summands. The terms involving \(V'_\sigma\) combine by
`actC` for the first alignment.

Finally `Induces.compose` checks the six maps of
`CoeffComplex.Transport.comp` on representatives. The first three
follow by composition. For the others, the three class identities in
`CorrectionClasses` replace the conjugate morphisms by actions on the
intermediate representatives. In particular the middle summand of
\(W''\) gives the mixed term \(U'_\sigma V_\tau\).
