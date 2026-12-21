# Ordinary terms from rational parabolics

The single-group construction uses Arthur, *The invariant trace formula II. Global theory*, §4, pp. 516–517, (4.3)–(4.4), in the rational conjugacy class convention for Levi subgroups. The radius is that of *A stable trace formula I. General expansions*, §3, pp. 39–40.

`DiscreteData` records the inducing geometry for a connected reductive group, Euclidean coordinates on its real character dual, a Cartan frame, and a finite `ProperFamily` for the ordinary datum. Its `covers` condition requires precisely one index for each rational conjugacy class of proper Levi images. The Levi subgroup, radical, height coordinates and central subspace are obtained from each inducing parabolic by `Stabilization.Spectral.leviDatum`. The input includes properness on heights, uniqueness of the conjugation action on heights for normalizing elements and finiteness of the rational Weyl groups. Existence of these geometric data for an arbitrary group is outside this construction.

`isAction` uses uniqueness to identify the linear maps used in the determinants with the action on heights. For a nonempty regular set the class of any of its elements identifies the full class set with the rational Weyl group, giving finiteness by injection. An empty regular set is already finite. The group has positive order and regularity excludes zero determinant, proving `weight_pos` for the factor

\[
 |W(M)|^{-1}\,|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}.
\]

`geometry` specializes the character and twist data to the ordinary case. `terms` uses `ProperLevi.realizedStandardTerms` to realize the inducing actions, transfers and standard operators at zero. `family` adds the discrete term for the ambient group with weight one. `aDisc` computes the coefficient of a unitary class by adding the multiplicity traces with these weights, independently of radius, central character and test. The nonzero support is contained in the union of the actual constituent sets. Cancellation is allowed.

`trace_eq` splits the unprojected distribution at radius $t$ as the ambient trace and the sum of the weighted proper traces. `expansion` gives the character expansion as an unordered `HasSum` under `TraceFamily.Estimated`, by applying the isotypic trace expansion to each of the finitely many terms. The estimate is a hypothesis of this theorem. It concerns scalar approximations and dimensions of translate spaces and does not enter the definition of the distribution or its coefficients.
