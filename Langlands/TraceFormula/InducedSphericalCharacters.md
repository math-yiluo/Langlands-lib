# Adjoint compatibility of induced spherical characters

## Statement

`Langlands.TraceFormula.InducedSphericalCharactersStatement` takes \(F\)
and a finite family \(E_q\) of finite extensions of a single
\(\mathbb Q_p\), where \(p\) is prime. For fixed ranks \(r+1\) and \(m+1\),
use the spherical Hecke algebras of \(\mathrm{GL}_{r+1}(F)\) and
\(\mathrm{GL}_{m+1}(E_q)\), each with its standard maximal compact
subgroup of volume one. Let \(\omega\) be a Satake character at the
spectrum \(s\) over \(F\), and let \(\chi_q\) be Satake characters at
spectra \(t_q\) over \(E_q\). Assume each
\(\chi_q\) sends the Hecke adjoint to complex conjugation. If
\(f_q>0\) for each \(q\) and the Euler denominator of \(s\) is
\(\prod_q P_{t_q}(X^{f_q})\), then
\(\omega(h^*)=\overline{\omega(h)}\) for every spherical test \(h\) over \(F\).
The base field, the family of fields and its index type have independent
universes.

## Proof

`isSatakeCharacter_adjoint_iff` identifies adjoint compatibility with
invariance of the parameter multiset under \(z\mapsto\overline{z}^{-1}\).
It uses the standard-generator computation of `UnramifiedBaseChangeAdjoint`.
Multiplying the adjoint of the \(i\)-th standard Hecke element by the
central last generator gives the standard element with reversed index.
Evaluation by the character and cancellation of the last scalar identify
the character \(h\mapsto\overline{\omega(h^*)}\) as the Satake character at
the conjugate reciprocal spectrum. For a fixed spectrum,
`IsSatakeCharacter.unique` identifies the two characters. In the other
direction the same generator relation gives the inverse-spectrum
criterion `PairedHecke.eq_map_inv_of_standardHeckeScalar`.

`conjReciprocalSpectrum_of_expandedEulerPolynomials` proves the
polynomial step. Write \(P_s=\prod_{z\in s}(1-zX)\) and let \(s^*\)
denote the conjugate reciprocal spectrum. Applying conjugation to
`PairedHecke.C_mul_eulerPolynomial_map_inv` gives
\[
  \overline{\operatorname{lc}(P_s)} P_{s^*}
    = \overline{\operatorname{rev}(P_s)}.
\]
The leading coefficient in this identity comes from the constant
coefficient of the reversed polynomial and the constant coefficient
\(1\) of the Euler denominator of the inverse spectrum. The identity
with \(P_{s^*}=P_s\) is stable under products and under substitution
\(X\mapsto X^d\) for \(d>0\). For the substitution, comparing
coefficients shows that reversing an expanded polynomial expands its
reverse. The positive exponent multiplies the degree by \(d\) and
preserves the leading coefficient. Applying the resulting identity to
the product, the proof cancels the nonzero conjugate leading coefficient
and uses `Eigenvalues.eulerPolynomial_injective`.

`inducedSphericalCharacters` applies the equivalence to the upper
characters, the polynomial result to their Euler factors and the
equivalence again to the lower character. The polynomial argument
specializes to a single expanded factor at an inert place and to a
product with all exponents \(1\) at a split place.
