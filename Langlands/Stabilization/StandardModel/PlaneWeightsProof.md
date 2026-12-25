# Computing the plane weights from the elliptic sum

`planeWeights` proves `PlaneWeightsStatement`. This is the calculation of
Arthur, *The Endoscopic Classification of Representations*, §5.2,
pp. 263–266 and 268, (5.2.4) and (5.2.14), and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
arXiv:1206.0882v5, §6.2, pp. 160–163, (6.2.6)–(6.2.8) and (6.2.11).
The premises `CriticalComponentsStatement`, `ComponentSignsStatement`,
`TorusEllipticStatement`, `SigmaStatement`, `MokSignsStatement` and
`WeylWeightsStatement` are hypotheses of the statement; the proof uses
no other unproved input.

The map $\rho$ and the description of the elliptic set are those given
by `CriticalComponentsStatement`. Use the surjection in
`ReadsDeterminants` to lift each component to a raw sign vector $a$.
`CriticalComponentsStatement` computes the elliptic sum `ePsi` for that
lift: it is $2^{-q}\,\sigma(\{1\})$ when $a$ has bit one on each of the
$q$ planes and zero otherwise, and this condition is membership in
`ellipticSet`. `SigmaStatement.constants_bot` gives $\sigma(\{1\})=1$
for the constants of the comparison theorem. The component comparison
`sigmaApplication` equates this real sum with the cast of the rational
Weyl coefficient `iPsi`, so the latter is zero off the elliptic set and
$2^{-q}$ on it, by injectivity of the cast $\mathbf Q\to\mathbf R$. The
same comparison is the second equality of the statement.

For the unitary labels, `CriticalComponentsStatement` supplies the
labeling `loc` and the image description of the elliptic set.
`card_double` uses the restricted tag map from `Fin q` to the doubled
indices. It is injective by the injectivity of the labels in
`MokLabels` and surjective by the doubling condition, so there are
exactly $q$ doubled indices. The image description gives
`loc z ∈ ellipticSet` if and only if `z ∈ ell1 q r`, and
`WeylWeightsStatement` identifies this with all the signs
`doubleSigns hq z` being $-1$ and evaluates `torusWeight`; together
they give the `torusWeight` formula. Transporting the component group
order by the same equivalence gives `unitaryWeight` with the factor
$|\mathcal S_\psi|^{-1}$.
