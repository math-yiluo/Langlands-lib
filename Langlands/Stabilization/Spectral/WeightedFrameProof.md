# The adapted frame for the real adelic trace pairing

`weightedFrame` proves [WeightedFrameStatement](WeightedFrame.md) for the
specified closed embedding \(\tau\) and maximal compact subgroup \(K\). The
same real basis gives the central signed sum of squares in `AdaptedFrame`
and the expansion of every real tangent vector in the trace pairing.

## The signed basis

`signedFrame` follows the construction of `exists_signed_casimir_with_form`
in [SignedCartanCasimirWithForm](../../Algebra/SignedCartanCasimirWithForm.md).
Let \(B\) be a symmetric invariant form on a finite-dimensional real Lie
algebra and \(s\) a linear involution preserving \(B\), with \(B(x,sx)>0\)
for nonzero \(x\). The projections \((1\pm s)/2\) split the space into the
two eigenspaces. They are orthogonal because applying \(s\) to both
arguments negates a mixed pairing while preserving its value.

Use orthonormal bases for \(B\) on the positive eigenspace and for \(-B\)
on the negative eigenspace. Let \(J\) index the second summand in the
combined basis \(b_i\) and let \(\epsilon_i\) be negative one there and one
elsewhere. The Gram matrix is diagonal with entries \(\epsilon_i\), so the
\(B\)-dual basis is \(\epsilon_i b_i\). Expanding in that dual basis gives
\[
 Y=\sum_i\epsilon_i B(Y,b_i)b_i.
\]
By `isComplexCasimir_image` the corresponding sum of products of basis and
dual basis elements in the complex enveloping algebra is central. With the
same signs it equals \(\sum_i b_i^2-2\sum_{j\in J}b_j^2\), where the
vectors denote their images in that algebra.

## The compact directions

`assembleFrame` adapts `exists_adapted_casimir_with_form` in
[AdaptedCasimirAssemblyWithForm](../../Geometry/Manifold/AdaptedCasimirAssemblyWithForm.md).
For a finite family of smooth matrix representations with jointly injective
differentials \(D_v\), take \(B(X,Y)=\sum_v\operatorname{Re}\operatorname{tr}(D_vX\,D_vY)\).
Cyclicity of trace gives symmetry and Lie invariance. The involution
\(s=-d\theta_1\) acts on matrices by conjugate transpose, so it preserves
\(B\). Then \(B(X,sX)\) is a sum of squared entry norms, positive for
\(X\ne 0\). For \(j\in J\) we have \(d\theta_1(b_j)=b_j\), and
`exists_contMDiff_curve_fixed` gives a smooth curve of fixed points through
the identity with velocity \(b_j\).

As in [GroupSchemeAdaptedCasimirWithForm](../../Automorphic/GroupSchemeAdaptedCasimirWithForm.md),
at each infinite place conjugate the base change of \(\tau\) by \(b_v\)
to obtain a closed self-adjoint realization \(R_v\). Choose \(a_v\) in its
image so that \(\phi_v=a_v^{-1}R_v a_v\) sends the projection of \(K\) into
the unitary group. The local Cartan involutions assemble to a smooth
involution \(\theta\) on the infinite adelic group. Its fixed points lie in
the product of the unitary preimages, a compact subgroup containing \(K\)
and hence equal to \(K\) by maximality. This puts the curves above in
\(K\). If every \(d\phi_v\) kills a vector, conjugating back gives vanishing
directional derivatives of all the realization entries. The vector is zero
by `eq_zero_of_zeroDeriv_realization`.

## Recovering the real trace

Apply `assembleFrame` to the family indexed by \((v,j)\) with
\(j\in\operatorname{Fin}(\operatorname{mult}(v))\). Each multiplicity is
positive, so the differentials remain jointly injective. The multiplicity
is one at a real place and two at a complex place. Summing over \(j\) and
using `trace_matrixDifferential_conj` to remove the change of basis
\(a_v^{-1}b_v\) gives the form
\[
 \sum_v \operatorname{mult}(v)\operatorname{Re}\operatorname{tr}
     (d\tau_v(Y)\,d\tau_v(X)).
\]
`matrixDifferential_placeMatrix` identifies each differential here with
the projection of the adelic tangent matrix. Projection commutes with
matrix products and trace, so `algebraTrace_infiniteAdeleRing` identifies
this sum with `weightedTangentPairing` for \(\tau\). Substitution in the
dual basis expansion proves the identity for the same frame.
