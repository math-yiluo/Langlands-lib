# The abelian coordinate on the real Weil group

This is an elementary calculation for the group of `Langlands.Weil.Archimedean`. It explains the coordinate used to pull real characters back in `Langlands.Weil.ArchimedeanRepresentation`. One application is the split binary orthogonal case of the component comparison in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 196–197. The calculation concerns the Weil group alone and is derived here from its defining relations.

## Statement and conventions

Write \(q(zj^b)=(-1)^b z\bar z\), so \(q(j)=-1\). `RealWeil.AbelianizationStatement` asserts that the kernel is the commutator subgroup, that each kernel element is a single commutator \([z,j]=zjz^{-1}j^{-1}\), and that every homomorphism into any abelian group factors uniquely through \(q\). There is no topology on the target in the statement. The theorem `continuous_iff_abelianCoordinate` gives the corresponding continuity assertion for any target space. Together they yield the continuous universal property. The statement does not fix a choice between reciprocity conventions related by inversion. Inversion has no effect on characters of order dividing two.

The elementary argument for the kernel is that \(q(w)=1\) forces \(w=z\) with \(z\bar z=1\). For \(z\ne-1\) one can use \(y=1+z\), and for \(z=-1\) use \(y=i\). In both cases \(y/\bar y=z\), so \([y,j]=z\). This explains the stronger single commutator assertion. The module states the general kernel and factorization result without proving it.

## Proofs in this module

`abelianSection` lifts a real unit using the positive square root of its absolute value and the component selected by its sign. The negative real units form a clopen subset, so the lift is continuous. The square root identity gives the right inverse and surjectivity. Composing with the lift proves reflection of continuity. The lift is a map of spaces only.

`quadratic_real_units` proves that a homomorphism of exponent dividing two kills the positive units, since they are squares. Multiplying a negative unit by \(-1\) then gives the value on the second component. The formula implies continuity. Assuming `AbelianizationStatement`, the theorem `AbelianizationStatement.quadratic` descends a Weil homomorphism of exponent dividing two, uses surjectivity to transfer the exponent condition and applies this formula. It proves automatic continuity on both sides and gives the unique continuous character, with value \(\chi(j)\) on the negative units. The target may be any abelian group equipped with a topology, in particular \(\mathbb C^\times\).
