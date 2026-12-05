# Cuspidal Hecke trace assembly for cyclic induction

Henniart and Herb use the Hecke comparison in §8.10 of *Automorphic Induction for
GL(n)* to separate the two trace expansions by their common characters away
from a finite set. Lemmas 8.11 and 8.13 identify the upper cuspidal terms with
the Galois orbit of the inducing class. The assembly here applies these steps
at a finite place with a single place above it, as in §7.7.

`CyclicInductionRegularMatchingPair` is the family of pairs at that place. The
lower test vanishes off the regular elliptic set. The upper test vanishes
where restriction of scalars fails to be regular elliptic. The pair satisfies
`AreKappaMatching` for the supplied character, basis, automorphism, sign
eigenvector and Haar measures.

`HasCyclicInductionCuspidalHeckeComparisonAt` takes the uniform factored
expansions as input. On the fibre of a reference upper character, the upper
spectra have the same induced Euler polynomials as the inducing spectrum at
cofinitely many places. The lower spectra satisfy arithmetic weak induction
from that spectrum. The input also gives ordinary traces with a single
nonzero away factor for the inverse powers of the generator, and twisted
traces with fixed local intertwiners and away factors for the lower fibre.

`cyclicInductionCuspidalTraceAssembly` applies bounded character separation
for every paired test. The distinct local conjugates at the first place force
the inducing class to have trivial Galois stabilizer. The induced Euler
fibre theorem then gives a bijection from `Fin l` to the upper fibre.
Arithmetic transport identifies the local components with pullbacks by the
positive powers of the completion automorphism, so their character sum is
the unweighted sum in `HasCyclicInductionTraceIdentityAt`. Weak-induction
uniqueness makes the lower fibre a subsingleton, giving a finite enumeration
that also allows the empty fibre. The global comparison scalar multiplies
the lower away coefficients. The enumeration, intertwiners and coefficients
are fixed before the choice of local test.
