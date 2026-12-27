# Intrinsic torus coordinates for the central trace average

Let \(T\) be a central torus embedded as a closed subgroup by \(j:T\to G\),
with `CentralTorus.datum` formed using a continuous character \(\zeta\) and
Haar measure \(dz\) on its norm-one adeles. `CentralTorus.probability` on
\(T(F)\backslash T(\mathbb A)^1\) divides the norm-one rational quotient
Haar measure by its mass. Compactness of the torus quotient and nonvanishing
of the compatible measure give `probability_prob`.

`quotientEquiv` uses `kernelEquiv` and `principal_iff` to identify this
quotient homeomorphically with the principal quotient of the ambient height
kernel. `quotient_measure` transports `probability` to the measure used by
the central projection. Indeed, the homeomorphism intertwines right
translations and the pushforward is a regular invariant probability.
`principalProbability_unique` identifies it regardless of the initial
Haar normalization \(dz\).

Suppose \(\zeta\) is trivial on \(T(F)\). For a function invariant under
the central principal points, `average` changes variables by this
homeomorphism. Descent of the function and character makes the formula
independent of the two choices of coset representatives.

`TraceTerm.trace_principal` proves the required invariance of a translated
trace whenever those principal points act trivially. Left invariance of
Haar measure, centrality and the representation law give equality already
for the two integrated operators. Thus `projected` writes the projected
trace as the integral of the translated trace times \(\zeta(z)\) on
\(T(F)\backslash T(\mathbb A)^1\), using the intrinsic probability.
This change of variables alone makes no assertion of trace class or
integrability for a general term.
