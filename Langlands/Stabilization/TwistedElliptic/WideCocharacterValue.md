# Geometric transport of adelic cocharacter values

Let \(F\) be a number field, \(K=\overline F\), and \(F\subseteq E\subseteq K\).
Let \(T,U\) be commutative group schemes over \(F\), with \(U_E\) a split
torus. For a homomorphism \(c:T_K\to U_K\) and a cocharacter \(\nu\) of
\(T_E\), `exists_atWide_cocharacterValue` gives one cocharacter \(\mu\) of
\(U_E\) such that
\[
  c\bigl(i_*\nu(a)\bigr)=i_*\mu(a)
  \qquad\text{for all }a\in(E\otimes_F\mathbb A_F)^\times .
\]
Here \(i:E\otimes_F\mathbb A_F\to K\otimes_F\mathbb A_F\) extends scalars
on the first factor and `atWide` evaluates \(c\) on geometric adelic points.
In particular the choice of \(\mu\) works uniformly in the unit even when
the homomorphism \(c\) is given only over \(K\).

The argument combines the cocharacter extension theorem in
`CocharacterFieldTransport` with the evaluation formula in
`CocharacterCoordinates`. First apply surjectivity in
`cocharacterLattice.towerExtension_bijective` for \(U\) to the composite
\(c\circ\nu_K\). This gives \(\mu\) with \(\mu_K=c\circ\nu_K\).
Only the target needs to split over \(E\).

For evaluation, the proof applies a general comparison of algebra maps
to `Elliptic.levelMap E`, checking its compatibility with the two field
actions on pure tensors. On both sides,
`WeilGm.cocharacterValue_naturality` moves the scalar extension inside
the evaluation, replacing \(a\) by \(i(a)\).
`Coordinates.cocharacterValue_towerExtension` then identifies these
evaluations with those of the extended cocharacters over \(K\).
After substituting the formula for \(\mu_K\), the private lemma
`atWide_value` gives the equality. It unfolds evaluation on points,
cancels the affine base change equivalence against its inverse, and
reassociates the composite from the point of \(\mathbb G_m\) through
\(T_K\) to \(U_K\).
