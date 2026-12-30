# Rescaling local measures in a normalized product

This module gives the change of normalization used when passing from a
rational gauge to a trace density. The rescaling applies to a `BoxMeasures`
family on a subgroup of the adelic points of an affine group scheme \(A\)
over a number field. In `IsGaugeProduct.toTrace`, connected reductivity
of \(A\) supplies the hypothesis `IsAffine A.X.left`.

For a nonzero element \(q\) of a number field, `rationalModulus` is the
normalized absolute value \(|q|_p\), including the infinite place
multiplicity. At the finite places this function has finite multiplicative
support. The proof identifies its finite-place product with the corresponding
`finprod`, adjoins the finite family of infinite places, and applies
`AdelicSiegelFactors.prod_norm_diagonal_eq_one`. Taking positive square
roots of the finite partial products gives `hasProd_gramFactor`,
\[
  \prod_p \sqrt{|q|_p}=1.
\]
The convergence here is along all finite sets ordered by inclusion.

Given positive weights \(w_p\), `BoxMeasures.rescale` replaces the one-place
measures \(m_p\) and outside measures \(m^s\) by
\[
   m'_p=w_p m_p,\qquad (m')^s=\left(\prod_{p\in s}w_p\right)^{-1}m^s.
\]
These remain Haar measures. The real masses in the finite box formula are
unchanged because the two scalar factors cancel. The underlying full
measure stays fixed by construction. If the partial products tend to one,
the same compact identity neighborhood that witnessed `UnitLimit` before
the change still works. This is `BoxMeasures.UnitLimit.rescale`.
