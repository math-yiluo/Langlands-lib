# An adapted frame for the real adelic trace pairing

Let \(F\) be a number field and \(G\) an affine, smooth connected reductive
group over \(F\) of relative dimension \(d\). Fix a maximal compact subgroup
\(K\) at infinity and a closed matrix embedding \(\rho\) of size \(N\).
On the real tangent space `smoothModel F d` at the identity, write \(D(X)\)
for the adelic tangent matrix of \(\rho\). The auxiliary definition
`weightedTangentPairing` gives
\[
 B(X,Y)=\operatorname{Tr}_{F_\infty/\mathbb R}
          \bigl(\operatorname{tr}(D(X)D(Y))\bigr).
\]
Here \(F_\infty\) is the infinite adele ring. Each complex completion
contributes twice the real part of its matrix trace. This multiplicity
agrees with the logarithmic absolute value used in adelic heights.

`WeightedFrameStatement` asserts that there exist \(n\), directions
\(X_i\) indexed by `Fin n`, and a subset \(J\) of the indices such that
`AdaptedFrame` holds and, for every tangent vector \(Y\),
\[
 Y=\sum_i\epsilon_i B(Y,X_i)X_i,\qquad
 \epsilon_i=\begin{cases}-1&i\in J,\\1&i\notin J.\end{cases}
\]
The frame spans the tangent space, each direction indexed by \(J\) is
realized by a smooth curve in \(K\) through the identity, and the signed sum
of squares is central in the complex enveloping algebra.

This is a derived strengthening of the adapted Casimir construction in
`Langlands.Automorphic.GroupSchemeAdaptedCasimirWithForm`. One can keep the
dual basis formula in `Langlands.Algebra.SignedCartanCasimirWithForm` and
use each place with its local multiplicity in the assembly. The trace
formula `algebraTrace_infiniteAdeleRing` then accounts for the weights.
The inverse tensor identity allows a height differential represented by
\(B(Y,\cdot)\) to be contracted against another differential.
