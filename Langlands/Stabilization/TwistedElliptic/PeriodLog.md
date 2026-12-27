# Basis coordinates for logarithms

For a free abelian group \(M\), `PeriodSpace.Coords` consists of complex
values on a chosen integral basis. The real linear equivalence `linear`
extends them to additive logarithms on \(M\) by the universal property
of a basis. The map `periods` expresses the integral dual lattice in
these coordinates. Its injectivity follows from `integral_injective`.

When \(M\) is finitely generated, evaluation of the corresponding
exponential at any \(m\) is continuous by finite dimensionality and
continuity of the complex exponential. The open unit ball for the
supremum norm meets the periods only at zero, since each coordinate
is an integer of absolute value less than one. For an automorphism
\(\sigma\), `diff` is the continuous real linear operator sending the
logarithm \(\ell\) to \(\ell\circ\sigma-\ell\).

`open_of_coordinates` gives a criterion for a homomorphism from the
logarithm space to a topological group to be open. Assume there are
continuous unit-valued coordinates on the group that jointly separate
points and in which the homomorphism is \(v_i\mapsto\exp(2\pi i v_i)\).
Taking the principal logarithm in each coordinate and dividing by
\(2\pi i\) gives a right inverse by separation. This section is
continuous at the identity and sends it to zero. The neighborhood
criterion for openness of group homomorphisms then applies. This
argument uses the product topology and also works for infinite bases.
