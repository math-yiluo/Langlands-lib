# Interpolation on a group with compatible logarithms

For a subgroup of the nonzero complex numbers with an additive choice
of logarithms, take the complex span of the functions
\(e^{z\log a}p(z)\). Additivity gives closure under multiplication.
All members are continuous and constants belong to the span.

The restriction to nonnegative integers is injective. First combine
equal frequencies in a finite expansion. The corresponding sequences
lie in independent generalized eigenspaces of the shift by
`ShiftPolynomials.gen`. If their sum vanishes then each polynomial
vanishes at every natural number, hence is zero.

`interpolate` applies the reverse implication `ShiftPolynomials.of_gen`
to a linear map sending a vector to the sequence of observations of
its iterates. This map intertwines the endomorphism with the shift.
The vectors admitting interpolants form a subspace. It contains all
generalized eigenspaces when each eigenvalue belongs to the group,
so in finite dimension over the complex numbers it contains every
vector. This argument supplies the matrix coefficients used to place
cyclic subgroups in the identity component.
