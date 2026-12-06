# Arithmetic identification of a selected ordinary cuspidal summand

`GeneralLinearFactoredCuspidalSelectionStatement` concerns a family `D` of closed
subspaces of the ordinary cuspidal space for the positive scalar quotient of
general linear groups. Each subspace is complete and is an irreducible closed
summand, and together they form a Hilbert sum. Each summand `Q` comes with
three supplied data:

- restricted cuspidal trace factors `C Q`, with a local factor `(C Q).ρ p` at
  every finite place `p`;
- a cuspidal operator realization `R Q`, its arithmetic representative;
- a cuspidal spectral presentation `P Q` of `R Q` whose local component at
  every finite place `p` is irreducible and admissible, and equivalent in
  scheme coordinates to the factor `(C Q).ρ p`.

The statement then considers a cuspidal realization `T₀` trivial on the
positive split centre with a presentation `P₀` whose finite local components are
irreducible and admissible. It concludes that some summand `Q` has the same
arithmetic class as `T₀`: `T₀.isoClass = (R Q).isoClass`. Moreover, every
presented local component of `P₀` is equivalent in scheme coordinates to the
factor `(C Q).ρ p`.
`generalLinearFactoredCuspidalSelection` proves the statement.

The proof uses `generalLinearCuspidalSummandSelection` to obtain the summand
`Q` in which `T₀` occurs and a dense form-class map into it. At each finite
place, `presentedLocalComponentEquivOfHilbertOccurrence` uses the occurrence
field of the factor `(C Q).ρ p` and the invariance and irreducibility of `Q`. It
gives an equivalence between the local component of `P₀` and that factor; this
is the local conclusion of the statement. The supplied compatibility of `P Q`
gives another equivalence, between the local component of `P Q` and the same factor. The
proof composes the two equivalences through the factor and pulls the result
back to matrix coordinates along the inverse of `localGLHomeomorph`. This
makes the local components of `T₀` and `R Q` equivalent at every finite place.
`padicClass_eq_iff` turns these equivalences into equalities of local classes.
Strong multiplicity one, `cuspidalStrongMultiplicityOne` with the empty
exceptional set, then identifies the arithmetic classes. Without the supplied
compatibility of `P Q`, the Hilbert sum and its factors would not control an
independently chosen representative `R Q`.
