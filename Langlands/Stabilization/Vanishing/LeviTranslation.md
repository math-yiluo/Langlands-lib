# Translation of transfer factors on an endoscopic Levi

`LeviTranslationStatement` is the comparison in Arthur, *A stable trace
formula I. General expansions*, Lemma 9.2, pp. 118–126, for two members
of a fibre with given local shifts. It includes the resulting identity
on tests. It separates the transfer calculation from the arithmetic of
which shifts occur and which characters are nontrivial.

Write $X,Y$ for two [restrictions](LeviRestriction.md) to the same
endoscopic Levis, including the same L-embeddings there. For
$z=(z_i)$ in the local groups $U_i$ and characters $\chi_i$, put
$\chi(z)=\prod_i\chi_i(z_i)$. In the application $U_i$ is the globally
fixed centre of the preimage of $\widehat L_i$ in the simply connected
cover and $\chi_i$ is the restricted local component character.

## Inputs for a shift

`Shift` requires the following data only for a matching pair.

* The two [canonical normalizations](CanonicalProduct.md) use the
  same z-extension of the source. The base points can differ.
  `LeviTerms` gives the three local numerator terms on the common
  endoscopic Levi. The external restriction law `Restricts` identifies
  I, II and the corrected III₂ at the input pair with these terms
  (Arthur p. 120). In particular the embedding used in the common
  III₂ term is the fixed one in `LeviRows`. There is no such equality
  imposed on the relative III₁ terms or the base point values.
* The local comparison uses the absolute Galois group of each
  completion. `atPlace` supplies the [relative invariants](RelativeComparison.md)
  for the input and two base points, the shift on the fixed dual
  quotient, and the projected frame with its Kottwitz character
  $\chi_i$. `between` is the pairing for the two base points at $i$.
* `outside` gives the change of splitting on alternative local base
  pairs. `adelic` gives the single and relative classes and the
  evaluation laws of [FactorProduct](FactorProduct.md) on any finite
  cutoff including the exceptional places for both canonical products.

## Orientation

With the inverse in the first component of (9.9), `Shift` by $z$
places $z_i$ in the first dual component of the local comparison.
Thus the multiplier from that pairing is $\chi_i(z_i)^{-1}$.
The two implications make the indexing explicit. For the forward shift
the factor of $Y$ is $\chi(z)^{-1}$ times that of $X$. For the shift
by $z^{-1}$ it is $\chi(z)$ times that of $X$, the positive exponent
in Lemma 9.2. In this latter indexing the group acts on parameters by
inverse translation. Inversion permutes the finite abelian group in
(9.4). See [RelativeComparison](RelativeComparison.md) for the sign
comparison with Arthur pp. 123 and 125.

Both conclusions concern every pair of strongly regular representatives,
including nonmatches, and every test in the source space.
