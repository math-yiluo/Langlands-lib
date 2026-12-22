# Normalized induction of square-integrable standard Levi data

`RGroup.RationalInductionStatement` concerns a connected reductive group over a
nonarchimedean local field, with a maximal split torus and a generic cocharacter.
There is a compact open subgroup $K$ with $G(F)=P_0(F)K$ that works simultaneously
for every standard Levi $M_I$ and every irreducible admissible smooth complex
representation $\pi$ of $M_I(F)$ square-integrable modulo a central subgroup $C$.
Here `IsSquareIntegrableModCentralSubgroup` includes a unitary character of the
full center and the $L^2$ condition on the norms of all smooth-dual coefficients
for the specified Haar measure on $M_I(F)/C$.

The normalized induction $A$ from $P_I(F)$ is nonzero, admissible and admits an
invariant positive definite form. For each vector $v$ and smooth functional
$\ell$ on $A$, some $c>0$ satisfies

$$ |\ell(A(g)v)| \le c\,\Xi_K(g) \qquad (g\in G(F)). $$

The constant may depend on the data and the two vectors. The function is
`rationalXi` for the same $K$ throughout.

This is an internal combination of the simultaneous compact subgroup result
`exists_constantTermPremises_of_joint`, the standard Levi estimate
`hasXiBoundedCoefficients_standardLeviArbitraryCompact`, and the range and norm
results for `rationalInducedCoefficientMap`. The nonzero, admissibility and
unitarizability conclusions use the corresponding normalized induction results
and `isUnitarizable_of_irreducible_isSquareIntegrable_leftHaar`. These are
analytic inputs to the study of self-intertwining operators. The statement
makes no assertion about a basis of those operators.
