# Comparison on the natural numbers

This is the unbounded case of the scalar estimates needed for `GLTwoChart`.
Write \(v\) for `scale` and suppose its values on natural numbers are
unbounded. Choose a natural base \(b>1\) with \(v(b)>C\), where \(C\ge1\)
is the addition constant from `FieldScaling`. Let \(A\) bound \(v\) on
integers from zero through \(b\). Splitting off the leading digit and applying
the addition estimate gives by induction
\[
 m<b^k\quad\Longrightarrow\quad v(m)\le A v(b)^k.
\]

For \(n>0\), take \(b^k\le n<b^{k+1}\). Fix \(L\) with \(CA<v(b)^L\)
and a bound \(B\) for the scales of natural numbers through \(b^{L+1}\).
Divide \(p=b^{k+1+L}\) by \(n\). The quotient is at most \(b^{L+1}\).
The remainder \(r<n\) satisfies \(C v(r)<v(p)\) by the digit bound, so the
addition estimate forces \(v(p)\le CBv(n)\). Consequently
\(v(m)\le ACBv(n)\) whenever \(m\le n\), including the trivial case \(n=0\).

Comparing \(1\) with every positive integer proves characteristic zero.
For a rational number of absolute value at most one, the absolute numerator
is at most the denominator. The comparison therefore gives a uniform bound
for the scale of its image in the field.
