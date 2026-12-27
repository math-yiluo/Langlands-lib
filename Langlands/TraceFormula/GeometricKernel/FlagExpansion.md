# Expanding the rational diagonal by elements

`Adelic.flagSummand` multiplies `orbitSummand` by the signed cutoff
`flagWeight`. It is the contribution of a single rational twisted
element before passage to the quotient by its rational centralizer.

In `rationalKernel_translate`, for a rational representative \(a\) of a
parabolic coset, send \(t\in P(F)\) to \(d=a^{-1}t\theta(a)\). This
injection has image the elements incident with the flag of \(a\). The
class indicator is unchanged by rational twisted conjugation and the
character is trivial at \(a\). Consequently the translated parabolic
sum is a sum over the whole rational group with a factor `flagEntry`.

For continuous compactly supported tests, at any fixed argument only
finitely many elements can contribute to `orbitSummand`, by the support
bound for the central average. The dual cutoff restricts each flag sum
to a finite set as well. `rationalDiagonal_flags` interchanges these
finite sums to obtain the sum of `flagSummand` over elements in the
coarse class.

For a regular class, `regularClass_eq_twistedClass` identifies the class
with a single rational orbit. In `rationalDiagonal_regular` the injective
orbit parametrization `orbitIndex` therefore covers every contributing
element. The translation laws for the weight and orbital summand give
the periodization over left cosets of the rational twisted centralizer.
This identity concerns the rational diagonal pointwise and does not yet
compare the weight with a Levi weight.
