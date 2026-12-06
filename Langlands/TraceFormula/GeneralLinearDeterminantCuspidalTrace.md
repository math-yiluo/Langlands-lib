# Determinant-weighted trace on a general-linear cuspidal summand

Let \(\chi\) be a finite-order Hecke character of a number field \(F\), and let
\(\omega=\chi\circ\det\) on \(\mathrm{GL}_n(\mathbb A_F)\).
`GeneralLinearDeterminantCuspidalTraceFactorization` specializes the fixed-summand
character trace factorization to the multiplier by \(\omega\). The theorem assumes
that \(\chi\) has trivial archimedean component and that the family of compact open
subgroups \(U_v\) is uniformly integral, with the local component of each adelic
point in \(U_v\) at cofinitely many finite places. It uses Haar measures on the
adelic group and its archimedean and finite local groups, and assumes that the
canonical Haar measure on the adelic norm-one subgroup is right invariant.

For each closed irreducible cuspidal summand preserved by the multiplier and each
choice of restricted tensor factors, the factorization supplies a fixed finite
exceptional set containing the exceptional set of those factors. The finite local
character intertwiners are the identity on the \(U_v\)-fixed lines outside this
set. A test has finite level containing this set, with the indicator of \(U_v\)
at each place outside its level. The restricted adelic test and its archimedean
function must be integrable, and the integrated archimedean operator on the
chosen factor must be trace class. The compressed weighted operator is then
trace class. Its trace is the product of the ordinary archimedean trace and the
finite local twisted traces over the level, times a nonzero coefficient
independent of the test.
This is the determinant specialization of the fixed-summand calculation in
Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, §8.10.

The proof uses local constancy of \(\chi\circ\det\) to obtain the open kernel.
The determinant of the archimedean inclusion expresses the archimedean weight as
the prescribed component of \(\chi\) applied to the determinant, so a trivial
component gives the required trivial weight there. Covariance of the cuspidal
multiplier supplies the intertwining identity for
`restrictedCuspidalCharacterTraceFactorization`. At each finite place, the
adelic inclusion in matrix coordinates identifies the restriction of \(\omega\)
with `HeckeCharacter.finiteLocalDeterminant`. This gives the local character
appearing in the finite trace intertwiners.
