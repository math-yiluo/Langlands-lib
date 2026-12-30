# Finiteness of the Hasse kernel of a torus

`HasseFinite.finite_torus_hasseKernel` proves finiteness for the scheme
cocycle model of the Hasse kernel of a number-field torus \(T\). The
argument combines an induced torus resolution with compactness of the
norm-one adelic quotient.

Choose an exact sequence \(1\to T\xrightarrow{i}P\xrightarrow{q}Q\to1\)
with \(P\) induced and \(Q\) a torus. Hilbert 90 trivializes the image in
\(P\) of a locally trivial cocycle \(\xi\). The quotient-point obstruction
construction then supplies \(y\in Q(F)\) and a geometric lift \(g\) whose
transition functions are \(i(\xi)\).

The torsor of \(\xi\) has points over all completions. It is smooth,
affine and geometrically connected, so
`Global.nonempty_numberFieldAdelePoints_of_local` supplies an adelic point.
On the geometric cover pulled back to the adeles, let \(d\) carry this
point to the chosen torsor trivialization. The transition equation for
\(d\) makes \(i(d)^{-1}g\) agree on both projections of the overlap.
Effective descent gives \(x\in P(\mathbb A_F)\) with \(q(x)=y\).

`normOne_lift` makes the lift suitable for the compactness theorem. Choose
a homomorphism \(s:Q\to P\) with \(qs=[n]\) for \(n>0\). Write
\(x^n s(y)^{-1}=i(a)\). Since rational points have zero character
logarithm, \(i_*\log_T(a)=n\log_P(x)\). Surjectivity of the character
logarithm on \(T\), obtained using a split component, gives \(t\) with
\(\log_T(t)=\log_T(a)/n\). Thus \(x i(t)^{-1}\) has norm one and still
lifts \(y\).

Translate this lift by an element of \(P(F)\) into the fixed compact set
provided by `exists_rational_mul_mem_torusCompactSet`. Its image under
\(q\) lies in the intersection of a compact set with the discrete
principal subgroup of \(Q(\mathbb A_F)\). Only finitely many rational
points occur, by injectivity of the principal map. Multiplication by the
image of an element of \(P(F)\) preserves the obstruction class. Any two
lifts of the same rational point also give cohomologous obstructions.
Choosing a point in this finite set for every class consequently gives an
injection.
