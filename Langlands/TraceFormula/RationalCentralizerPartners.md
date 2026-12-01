# Partners of rational centralizer elements

Let `F` be a number field, `A` a central division algebra over `F`, `G = GL_n` and `D` the
unit group scheme of `A`. Let `r` be a rational point of `G` and `r'` a rational point of `D`
whose matrix and unit correspond: `Corresponds F A (rationalEquiv r) (finiteAlgebraRationalUnit r')`.

* `RationalPartners r r' c c'`, for norm-one adelic points `c` of `G` and `c'` of `D`, says
  that there are a polynomial `P ∈ F[X]` and rational points `z`, `z'` with
  `c = rationalNormOne z`, `c' = rationalNormOne z'`, the matrix of `z` equal to `P(r)` and
  the unit of `z'` equal to `P(r')`.
* `exists_rationalPartner_of_split`: every element of the centralizer of `rationalNormOne r`
  in the norm-one group of `G` that is rational has a rational partner.
* `exists_rationalPartner_of_division`: every rational element of the centralizer of
  `rationalNormOne r'` in the norm-one group of `D` is the partner of a rational element of
  the centralizer of `rationalNormOne r`.

Proof. The map from rational to adelic points is injective (`rational_injective`), so a
rational point whose adelic image commutes with that of `r` (or `r'`) commutes with it
rationally. Then `Corresponds.exists_aeval_units_of_commute_split` and
`Corresponds.exists_aeval_units_of_commute_division` give the common polynomial and the
partner unit, and a polynomial in `r` commutes with `r`. The rational points of `D` are
identified with the units of `A` by the Library's `finiteAlgebraRationalUnitEquiv` (module
`DivisionAlgebraRationalConjugacy`), whose underlying map is `finiteAlgebraRationalUnit`.

This is the bijection between the rational points of the centralizers of corresponding
elements, both being the multiplicative group of the field `F[X]/(P_r)`. It is derived in the
Library, not quoted from a source, and is used to compare the volumes of the centralizer
quotients of corresponding rational elements.
