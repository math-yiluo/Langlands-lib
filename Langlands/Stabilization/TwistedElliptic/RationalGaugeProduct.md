# A rational tangent frame for the connected product formula

`RationalGaugeProductStatement` asks for a product presentation of the
connected measure with the specified strip covolume. Its normalization is
given in coordinates on a single connected reductive group. The absolute
scale is the substantive arithmetic part of the statement.

Fix a number field and the Galois module of geometric characters of a
connected reductive group. Choose functions \(V_{p,d}(r)\) simultaneously
for all connected reductive groups with this character module. For any
such group \(A\), positive \(v\) satisfying `HasConnectedOrder` and
closed matrix representation \(\rho\), the conclusion requires an adelic
measure \(da\) satisfying `IsCovolume da v` and `IsGaugeProduct ρ vol da`.
The subgroup used in the product presentation is the full adelic group,
written as the top subgroup for compatibility with `BoxMeasures`.

`IsGaugeProduct` specifies a dimension \(d\) and matrices \(X_1,\ldots,X_d\)
over the number field, with
\[
    q=\det(\operatorname{tr}(X_i X_j))\ne 0.
\]
At each place \(p\), `GaugeMeasureAt` requires one identity chart \(c_p\)
whose matrix tangents in \(\rho\) are the images of the \(X_i\) in the
completion. In this chart `LocalGaugeMeasure` requires
\[
    \lim_{r\downarrow0}\frac{m_p(c_p(B_r))}{V_{p,d}(r)}=1.
\]
The \(m_p\) are the one-place Haar measures in the finite box formula.
The full Haar measure there pushes to \(da\), and `BoxMeasures.UnitLimit`
requires the outside masses of some compact identity neighborhood to tend
to one. These are the precise conditions meant here by a gauge product.

The motivation is the invariant form taking value one on a rational
basis of the Lie algebra. Its volume in coordinates with that tangent
basis has unit leading coefficient relative to additive coordinate
volume. Convergence factors and constants common to the character module
can be included in the parameter volumes. The statement does not prescribe
an invariant form, a choice of local coordinates away from the identity,
or a particular construction of the convergence factors.

`IntrinsicTraceProductReductionStatement` asserts that this formulation
implies `IntrinsicTraceProductStatement`. The trace density of each chosen
chart is \(\sqrt{|q|_p}\), so the product formula supplies the rescaling
needed to put all slices in trace normalization.
