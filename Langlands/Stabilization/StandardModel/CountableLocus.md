# Simultaneous nonvanishing over the complex numbers

`point` is a weak Nullstellensatz for countably many variables. Extend
the proper ideal to a maximal ideal. Its residue field has at most
countable dimension over the complex numbers since the monomials
form a countable basis before passage to the quotient. A transcendental
element would give uncountably many linearly independent inverses of
its translates, by `Transcendental.linearIndependent_sub_inv`.
The residue field is therefore algebraic and admits a complex algebra
map to the complex numbers. Apply this map to the variables.

Given infinitely many indexed points and countably many polynomials
each nonzero at all but finitely many indices, adjoin a variable
for each reciprocal. The polynomials vanishing cofinitely on these
enlarged points form a proper ideal. A common zero preserves all
the original eventual equations and satisfies each reciprocal
equation. This proves `simultaneous`.

For finitely many coordinates, `thin` first selects an infinite
subfamily whose vanishing ideal is maximal among those of infinite
subfamilies. This uses the Noetherian property of the polynomial ring.
Any polynomial nonzero somewhere on this subfamily has only finitely
many zeros there, since otherwise the zero indices would increase
the ideal strictly.
