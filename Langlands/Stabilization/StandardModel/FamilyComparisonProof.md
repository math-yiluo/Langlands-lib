# One critical place for the ordinary and enlarged spectral sides

`familyComparison` proves `FamilyComparisonStatement`. The same relative
signs work for the ordinary sum and every admissible companion. For each
side, the vanishing conclusion is conditional on the supplementary identity
for that side.

## The common expansion

Apply `SimpleJointStatement` at each simple member to obtain lifts and
surjectivity. `HeckeSeparationStatement` supplies separation at the identity
on every target. With these inputs `FamilyLocalVanishingStatement` gives
both implications for the full trace sums.

`CriticalPlaceStatement` gives signs $\varepsilon$ satisfying the packet
expansions, together with factorization, expansion in the local basis, the
trivial-class criterion and regularity on the elliptic set. In
`CriticalPlace.expansion` only the coefficient `a'` depends on $\varepsilon$.
The test product, basis values and predicate `trivialR` in the supplementary
identity are exactly those of `FamilyTraces.Vanishes`. Thus the local data
specified using the constant unit character serve for the chosen signs.
Both spectral sides use the same projection at $e$, so its surjectivity
gives both embeddings. Genericity passes to the component terms by
`ComponentForms.Identities`.

## The ordinary sum

Use traceability and the spectral bounds of the resolutions to apply
`FamilyTracesStatement`. Choose one model and retain its bounded character
presentation. On every family the finite weighted sum equals the full
simple trace sum. Substitute this equality in the proposed supplementary
identity on families with decomposable member at $e$. The first vanishing
implication kills every selected coefficient on every away test. It also
gives zero trace for each compressed discrete operator on all tests.
Evaluating at the representative of the member of any family and multiplying
by `B.iota` gives zero for each ordinary piece.

## Adding a companion

For a companion at $j$, use the same presentation and the projection onto
$j$. By `FamilyCompanionStatement` the two product formulas identify the
endoscopic and operator forms at $1$ with the Levi and twisted traces,
respectively, on all tests. Thus for a family $A$ with member $A_j$ the
enlarged total is the full simple trace sum plus
$$
  \tfrac18\bigl(\operatorname{levi}(A_j)-\operatorname{twisted}(A_j)\bigr).
$$
Substitute this equality in the enlarged supplementary identity and apply
the second vanishing implication. The coefficients and the pieces indexed
by `some` vanish as before. This implication also equates the endoscopic
and operator forms at $1$. The Levi trace therefore equals the operator
form on $A_j$, so their difference in the piece indexed by `none` vanishes.
