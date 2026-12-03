# The single upper summand on the fibre of a lower cusp

Let `L/K` be a cyclic extension of number fields of degree `l`, with
generator `σ` and compact additive adele quotients over both fields. For the
scalar cuspidal spectra and their factored spectra, fix matched archimedean
convolutions and a finite level `s` containing every finite base place with
ramification above it. At every finite base place the lower and upper
integral subgroups have Haar mass one. For every finite `t` containing `s`
and every matched array there, the lower and upper factored weight families
have sums `X` and `Y` satisfying `Y = c X` for one fixed real `c > 0`.

`CyclicScalarLiftFibreStatement` assumes a lower summand `Q₀` with nonzero
unit traces outside `s`. Every lower archimedean trace is a nonnegative real
and the one at `Q₀` is nonzero. There is a matched array at `s` whose lower
tests have norm determinants wherever they are nonzero and whose lower finite
trace product at `Q₀` is nonzero.

The result gives a fixed upper index and spherical characters on both sides
outside `s`. The upper characters are obtained by composing the lower
characters with the unramified base change homomorphisms. For any matched
array at `s` with norm-supported lower tests, the selected upper weight is a
fixed nonzero multiple of the weight of `Q₀`.

The proof uses `cyclicScalarLowerFibreComparison` to separate the sums by the
spherical characters. The lower fibre has equal residue-degree powers and
hence equal local traces on norm-supported tests. The nonzero reference
finite product and archimedean positivity give a nonzero sum of lower
weights. There is therefore an upper index. Spherical character rigidity
makes the upper fibre a singleton. On the lower side the shared finite
product factors out of the sum, leaving the sum of positively scaled infinite
traces. Dividing by the nonzero infinite factor of `Q₀` gives the coefficient
of its weight.

This is the lift-direction separation in Arthur–Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter I,
§6.3, identity (6.2), printed pp. 54–55, in the Library's factored trace models.
