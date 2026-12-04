# Compact-open corner traces in restricted products

The character of an admissible representation on a bi-invariant test function
is the trace of its action on the fixed vectors. The three `distribution_cornerTest`
lemmas apply this formula to the unit, a zero-dimensional fixed space, and scalar
action on a fixed line. When Haar measure gives the level subgroup mass one,
`cornerTest_one_of_measure_eq_one` identifies the unit with its indicator.

`nonempty_equiv_of_distribution_cornerTest_eq` uses the simplicity of each nonzero
fixed space as a module for the corner algebra. Equality of traces gives an
equivalence of the fixed spaces by `CharacterSeparation.nonempty_linearEquiv_of_trace_eq`.
A fixed vector and its image then have the same corner annihilator, so
`Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff` gives an equivalence of the
representations. `nonempty_equiv_of_distribution_cornerTest_eq_of_finrank_one`
uses the one-dimensional fixed spaces to supply the nonzero vectors.

`restrictedProduct_enlarge` compares the scalar formula for a restricted product
over two finite sets. If all omitted membership conditions hold for the smaller
set, the newly inserted factors are ones. Otherwise a failed condition either
remains omitted and makes the outer indicator zero, or is inserted and gives a
zero factor in the finite product.

`restrictedTrace_cornerProduct` performs the corresponding calculation on
local traces. Outside the base set, each fixed space has dimension zero or
one. A fixed space of dimension zero gives a zero trace either for the
displayed corner test or for an inserted subgroup indicator. When every
fixed space outside the base set is a line, the inserted traces are one
and the displayed corner traces are the Hecke scalars.
