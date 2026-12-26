# Integral coordinates for the conorm

`ConormCharacters.ofFiniteIndex` derives the coordinates used in
`ConormRatio` from the split Haar normalization on \(I\) and a
finite-index character pullback. This is a lattice consequence of
the box and torsion conventions in `IsSplitHaar` in the
module `SplitMeasure`.

Let \(X=X_F^*(H)\) be torsion-free, \(Y=X_F^*(I)\), and
\(T=Y_{\rm tors}\). Suppose \(\nu\) is a split Haar measure on the
positive centre of \(I\). For a map \(\varphi\) from this centre to
the positive centre of \(H\), assume an injection \(f:X\to Y\) of
finite index with
\[
 \log_H(\varphi(z))(\chi)=\log_I(z)(f(\chi)).
\]
The logarithms here are the adelic `characterLog` maps.

By `IsSplitHaar`, \(T\) is finite and there are lifts of a basis
of \(Y/T\). `IsCharacterBasis.equiv` forms the corresponding additive
isomorphism \(\mathbb Z^n\times T\simeq Y\), whose restriction to \(T\)
is the inclusion. Project the image of \(f\) to the free coordinates.
The composite is injective since multiplying by \(|T|\) kills the
second summand and \(X\) is torsion-free. The index of the projected
image divides the original index. The projected image is thus free
of rank \(n\) by the subgroup theorem over \(\mathbb Z\) and
`AddSubgroup.finrank_eq_of_finiteIndex`. Transporting a basis back
to \(X\) supplies the remaining coordinates.

`ConormCharacters.ratio_eq_index_of_finiteIndex` applies
`ConormCharacters.ratio_eq_index` with these coordinates. For connected
reductive \(H\), assuming `SplitCentreStatement`, measurability of
\(\varphi\) and a normalized split Haar measure
\(\mu=c\,\varphi_*\nu\) on the positive centre of \(H\), it gives
\(c=[Y:f(X)]\) over the reals. The index is computed in \(Y\) itself.
