# Integral tests for period classes

Let \(T\) be the admissible torus of a `MatrixPairing` over a number
field. Write \(M=X_*(T)\), \(v:M\to N\) for the cocharacter map to the
quotient torus of its resolution, and \(p:M\to X\) for `splitProj`.
The class `integralClass` of \(\chi:M\to\mathbb Z\) is zero exactly
when \(\chi=\psi\circ v\) for some integral \(\psi:N\to\mathbb Z\),
by `project_eq_zero` and injectivity of the inclusion of integers
in the complex logarithms.

`MatrixPairing.mem_characterForms` gives two tests for membership in
`characterForms`.

* For every Galois element \(\sigma\), the difference
  \(\chi\circ\sigma-\chi\) is an integral pullback along \(v\).
  This is the zero test applied to the difference of two classes.
* The functional vanishes on \(\ker v\cap\ker p\). In fact, for
  any complex logarithm \(\ell\), this vanishing is equivalent to
  membership of its class in the sum of the moving and split
  subgroups. For the forward implication `log_factor` extends the
  restriction of \(\ell\) to \(\ker v\) through the restriction of
  \(p\). Subtracting the resulting split logarithm gives a moving
  class by `mem_move_iff`. The reverse implication follows by
  applying `onKernel` to such a decomposition.

`formClass_range` identifies the image of these forms with the
Galois-fixed classes in the kernel of the matrix exponential that
belong to the sum of the two subgroups. Here `exp_eq_zero` supplies
an integral representative for every class in the kernel.
`splitForm` pulls the integral dual of \(X\) into this group of
forms, and `formClass_splitForm` identifies its image in period
coordinates with the corresponding split logarithm classes. These
calculations concern cocharacter lattices. Identification with the
rational characters of a stable centralizer requires a separate
geometric argument.
