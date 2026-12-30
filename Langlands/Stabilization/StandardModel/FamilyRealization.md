# Supplementary comparison on the companion Hilbert space

`FamilyRealizationStatement` gives a criterion for the ordinary and doubled
comparisons on one space of compatible test families. In the doubled case
it detects the normalized intertwiner on the given induced representation.
The statement combines `FamilyComparisonStatement`, `CompanionRealizationStatement`
and `CompanionDecompositionStatement`, with the results in `FamilyComparisonLemmas`.

The supplementary identity is the one used in Arthur, *The Endoscopic
Classification of Representations*, Corollary 3.5.3 and (3.5.12), pp. 163–164,
and Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, arXiv v5, Proposition 4.3.9 and (4.3.31), pp. 99–100.
For the projections see Arthur (3.4.11), pp. 150–151 and Mok §4.3, p. 95.
The critical place is as in Arthur, Assumption 5.4.1(c), p. 285,
(5.4.7)–(5.4.11), pp. 290–293, and Mok, Assumption 6.4.1(c), p. 178,
(6.4.17)–(6.4.22), pp. 183–185. The criterion below is a derived form
that keeps the analytic realization and the product trace inputs separate.

## The two spectral sides

Fix a simple family $J$, a finite cover of the fibre at $(t_0,c_0)$ and a
simple member $e$. Use the hypotheses of `FamilyComparisonStatement` on
admissibility and transfer, joint lifting, the groups and symmetries,
spectral bounds and coverage, `ComparisonPlaces` and the inducing series.
At $e$ the generic parameter, component identities, realizations, spectrum,
relative labels, finite scalar group, rotations and kernel condition are
explicit inputs. In particular the local spectrum and label data must be
established independently if used before classification at this degree.
No same-degree multiplicity formula or equality of the two local character
expansions is deduced from these hypotheses alone.

Write $H$ for `FamilyTraces.families` with the resulting surjective
projection at $e$. The ordinary side is `H.spectral`. Its value on $A$ is
$L(A)=\sum'_b J.\mathrm{traced}(t_0,c_0,b,A)$, including the coefficients
of the discrete terms. For any simple member $j$ take a continuous unitary
representation $\pi$ of its adelic group and a commuting continuous linear
involution $R_0$ on the same Hilbert space. Require archimedean admissibility
on the fixed vectors of every open finite level inside the chosen compact
subgroup. One obtains integrated operators $I(f)$ for the given Haar measure,
with trace class and a common finite-dimensional range on each Hecke bound.

For a companion system of component forms $X_v$ assume two identities on
pure products at its specified finite place. At component $1$, the endoscopic
product must equal $\operatorname{tr} I(f)$ and the operator product must
equal $\operatorname{tr}(R_0 I(f))$. The conclusion identifies the forms on
all symmetric tests and gives surjectivity at $j$. Writing $A_j$ for the
projection of $A$, the enlarged `H.spectralWith` uses `DoubledFamilies.extra`
and has value

$$
 L(A)+\tfrac18\left(\operatorname{tr} I(A_j)
                  -\operatorname{tr}(R_0 I(A_j))\right).
$$

This normalization comes from Arthur (5.2.11)–(5.2.12), pp. 267–268,
and Mok (6.2.10), p. 163. The realization is chosen before either product
identity is assumed. Constructing the induced representation and verifying
these identities remain hypotheses of the application.

## What vanishes

A single choice of relative signs gives the packet expansions and
`FamilyPlace.Ready` for the ordinary side and every such enlargement.
This includes `Embeds` and `SupplementaryVanishing` for the same
`CriticalPlace.expansion`. In addition, `FamilyTraces.Vanishes` applies to
each actual left side. If it has a finite local character expansion on
products with coefficients zero on trivial types, then all its coefficients
vanish, every simple discrete fibre is empty and the corresponding operator
traces vanish on all tests. For the enlarged identity the negative space is
zero, $R_0=1$ on the original Hilbert space, and the two companion forms
agree at $1$. The supplementary identity itself is conditional in each case.
