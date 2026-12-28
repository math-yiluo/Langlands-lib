# Adding one exceptional place

`BoxMeasures` collects the outside Haar measures for all finite sets of
places. They are normalized by the formula of `TraceDensityHaar` with the
same global measure and the same family of one-place measures throughout.
`IsPlacewise.boxMeasures` constructs such a family for a closed adelic
subgroup of a finite type affine group whose membership is tested place by
place, given global and one-place left Haar measures.

Write \(S^s\) for the subgroup trivial on \(s\) and \(S_p\) for the
subgroup supported at \(p\). For \(p\notin s\), `insertSlice` forms the
product of \(C\subseteq S^{s\cup\{p\}}\) and \(A\subseteq S_p\) inside
\(S^s\). `BoxMeasures.away_insert` proves the compatibility in real masses

\[
  \nu_s(C A) = \nu_{s\cup\{p\}}(C)\,m_p(A).
\]

To see this, first project to each place to show that elements with
disjoint one-place supports commute. Hence a product over the enlarged set
can put the new factor first. The resulting `box_insert` identity also
uses extension of a family of local choices by assigning its new value at
\(p\). Take compact identity neighborhoods at the old places and use the
normalization formula on both descriptions of this same box. Each old
factor has finite positive mass, so cancelling their product gives the
claimed identity. This does not require measurability of \(A\) or \(C\).
