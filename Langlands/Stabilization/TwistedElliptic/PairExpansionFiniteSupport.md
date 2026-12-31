# Finite support on individual elliptic admissible pairs

`PairExpansionFiniteSupportStatement` isolates the convergence part of the
Library formulation of Labesse (2004), Theorem V.3.2. It asks for a stronger
form of convergence and separates the choice of representatives from the
comparison of measures.

Fix a number field, a connected reductive group, a twisted inner form
and a character $\omega$. Assume the identity is quasi-semisimple for the
twist and the twist satisfies `SplitRegular`. There exists a representative
system for the elliptic admissible pairs matching $\omega$ such that, for
every measure on the positive twisted centre and every test function, only
finitely many individual terms of the centrally averaged function are
nonzero. The series over individual pairs is summable. The representative
system is chosen before either the measure or the test. Under
`SpecialMeasureStatement` the same assertions hold for every such system.

Here `AdmissiblePair.term` divides the special orbital integral by the
stabilizer index of the pair. The support is taken before any grouping by
stable class. The statement does not require rational triviality of the
character or a Haar condition on the averaging measure. It makes no claim
about equality with the trace.

The internal motivation is to combine finiteness of the special classes
meeting a compact support with the finite character support supplied by
periodicity on each fixed special datum. Choosing the same datum throughout
a stable class allows one to apply periodicity without comparing its volume
with that of another enlargement.
