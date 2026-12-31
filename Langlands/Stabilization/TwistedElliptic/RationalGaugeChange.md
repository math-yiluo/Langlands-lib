# Change of gauge on one-place subgroups

`GaugeLevel.sliceMass_change` computes the change of local Haar measure
between two [levels](RationalGaugeLevels.md) \(a,b\) of the same dimension
on the same group. Let \(z\) be a rational Lie basis giving the tangent
matrices of \(b\). Write \(X\) for the matrix family of \(a\) and let
\(Y_i=d\rho_a(z_i)\). Put

\[
 D_X=\det(\operatorname{tr}(X_i X_j))_{ij},\qquad
 D_Y=\det(\operatorname{tr}(Y_i Y_j))_{ij}.
\]

Both are nonzero by `gramOf_det_ne_zero`. With
\(w_p(t)=|t|_p^{1/2}\) for the normalized local absolute value, the
formula proved for every set \(E\) in the adelic group is

\[
 m_{a,p}(E_p)=\frac{w_p(D_Y)}{w_p(D_X)}m_{b,p}(E_p),
\]

where \(E_p\) is the preimage in the one-place subgroup. Masses in this
identity use `ENNReal.toReal`. The formula requires the same group and
allows two different closed representations.

## Simultaneous parameters

`regularParameters_of_basis` changes the coordinates of regular
parameters before applying either matrix representation. If \(T\) is
the original tangent map and \(Z\) sends the coordinate basis to the
base change of \(z\), precompose by \(T^{-1}Z\) and restrict to a small
ball. The strict chain rule for every regular function gives regular
parameters with the prescribed tangent basis. Applying `chartOf` to
these parameters for the two representations gives identical maps into
the one-place subgroup. Naturality of the matrix differential gives
\(Y\) as the tangent matrices for the first representation after base
change, and the original matrices of \(b\) for the second.

## Comparing the measures

By `LocalGaugeMeasure.toTrace` from
[IntrinsicTraceProductReductionProof](IntrinsicTraceProductReductionProof.md),
scaling the first measure by \(w_p(D_X)\) gives the trace density limit
in every chart of the first representation with nonzero Gram determinant.
In the simultaneous parameters the density is \(w_p(D_Y)\), since the
Gram determinant commutes with base change. Dividing out the scaling
shows that the unscaled chart mass divided by the parameter volume
tends to \(w_p(D_Y)/w_p(D_X)\). For the second measure the same calculation
has identical tangent matrices in the old and new charts, hence limit
one. These are limits for the same sets with the same denominator.

Haar uniqueness writes the first measure as a scalar multiple of the
second. Uniqueness of the real limit identifies the scalar with the
computed ratio. The argument applies to both kinds of place, using the
infinite-place multiplicity in the normalized absolute value and
multiplicity one at the finite places.
