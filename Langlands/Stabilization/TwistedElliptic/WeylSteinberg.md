# A fixed conjugate of a strongly regular point

`WeylSteinberg.fixed_conjugate` treats a simply connected quasi-split group
$D$ over a number field in an arbitrary universe. Suppose the centralizer
of a geometric point $z$ factors on generalized points through a closed
torus, and each Galois conjugate of $z$ is conjugate to $z$. The theorem
gives $g$ with $gzg^{-1}$ fixed by Galois.

The descent arguments adapt those in
`Langlands.Stabilization.Elliptic.SimplyConnectedClassRationalProof` to
this universe and the `Geom` coordinates. By conjugacy invariance of
`quasiSplitSteinbergQuotient`, the image of $z$ in the quotient is fixed.
`exists_rationalPoint_of_fixed` works in an affine open containing this
point. Its coordinate values are fixed under the Galois group, so infinite
Galois theory puts them in the base field. This gives the rational quotient
point to which the rational lifting property applies.

The lift $x$ and $z$ have the same image. Separation supplies a conjugator
over an extension of the algebraic closure. In `exists_conj_of_extension`
this makes the fibre of the conjugation orbit map nonempty. It is of finite
type over an algebraically closed field, so it has a point there. Inverting
the resulting conjugator from $x$ to $z$ yields the required $g$.
