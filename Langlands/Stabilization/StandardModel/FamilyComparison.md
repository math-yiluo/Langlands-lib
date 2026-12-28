# One place expansion for two sums over compatible families

`FamilyComparisonStatement` is a sufficient criterion for the two uses of
supplementary vanishing in the standard model. The underlying comparison
is Arthur, *The Endoscopic Classification of Representations*, §3.5,
Corollary 3.5.3 and (3.5.12), pp. 163–164, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*, arXiv
v5, §4.3, Proposition 4.3.9 and (4.3.31), pp. 99–100. For the place in
condition (c) see Arthur, Assumption 5.4.1, p. 285 and (5.4.7)–(5.4.11),
pp. 290–293, and Mok, Assumption 6.4.1, p. 178 and (6.4.17)–(6.4.22),
pp. 183–185.

## From local data to the two sums

Fix the simple family $J$ of an admissible Hecke system with symmetric
transfer, a simple member $e$, and a finite cover $U_0$ at $(t_0,c_0)$.
The connected reductive source and targets have trivial prescribed
central subgroups. The targets have ordinary twist and involutive local
symmetries. For each simple member use the joint archimedean data and the
finite-place classical descriptions of `SimpleJointStatement`. These give
the lifting needed to prescribe its test, the issue of Arthur §3.4,
(3.4.11), pp. 150–151, and Mok §4.3, p. 95. The transfer blocks have
identity source symmetry. The source twist can still be nontrivial.

`FamilyComparisonLemmas` lists the results used in the reduction. The
counted resolutions, spectral bounds, isotypic coverage, `ComparisonPlaces`
and `InducingSeries` have the meanings in `FamilyLocalVanishingStatement`.
In particular the comparison uses one system of cofinal local data for
the actual discrete traces and their companion enlargement. The finite
sum in `FamilyTraces.families` has one piece per member of $U_0$, the
trace of its compressed discrete operator on the representative of the
member test, multiplied by the original coefficient `B.iota`.

At $e$ assume genericity, the component form identities and the
realizations of `CriticalPlace`, with determinants, finite fixed scalars,
rotations and the kernel condition. At the selected place $q$,
`Spectrum` decomposes the twisted traces of the induced pieces into
constituent characters with the intertwining eigenvalues. `RelativeLabels`
fixes the restriction of a base label on the kernel and the ratios of
labels within each Levi fibre. These are explicit hypotheses on the local
induced pieces. The sign relating the two expansions remains free. The
criterion assumes neither their equality nor the endoscopic character
identity or multiplicity formula at the degree under comparison. An
application before classification must supply these local data independently
of classification at that degree.

For a simple companion $j$, take a unitary induction with the given
involution and a decomposition of its negative space. Require finite
range on bounded tests and the two product formulas for the ordinary
and twisted traces at component $1$. `DoubledFamilies.extra` adds the
piece

$$
 \tfrac18\bigl(\operatorname{tr} I(Y_j)-C^\vee.\mathrm{op}(1,Y_j)\bigr)
$$

to the unchanged discrete pieces. Here $Y_j$ is the projection of the
same family, and the second term equals $\operatorname{tr}(R I(Y_j))$.
This is the normalization of Arthur §5.2, (5.2.11)–(5.2.12), pp. 267–268,
and Mok §6.2, (6.2.10), p. 163. There is no sign hypothesis on $R$.

## Conclusion

The projection at $e$ is surjective. One choice of relative signs gives
`Expansions` and `FamilyPlace.Ready` for the ordinary sum and for each
such enlargement. In both cases this includes genericity, embedding,
factorization, expansion, the trivial-class and regularity conditions,
and the following implication. Whenever the sum on decomposable member
tests is a finite supplementary expansion whose coefficients vanish on
trivial R-classes, all pieces vanish on all families and all coefficients
vanish on all complementary tests. In the enlarged case the projection at
$j$ is also surjective and the endoscopic form at $1$ equals the Levi
trace on every test. The result leaves the global balance identity,
component counts and the numerical weights of the particular applications
as separate matters.
