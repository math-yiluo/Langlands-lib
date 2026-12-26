# Functoriality from uniqueness of canonical comparisons

`specialPairsReduction` proves the implication `SpecialPairsReductionStatement`
in `SpecialPairsSteps`. It isolates the formal use of the five hypotheses.
In particular, existence of canonical comparisons and canonicity of composites
are hypotheses here.

For the same geometric map between the same two resolutions,
`TorusResolution.canonical_apply_eq` evaluates `canonical_unique` at a class.
Conversely, `canonical_congr` transfers canonicity along pointwise equality
by changing only the final equality in `Canonical`. This keeps the witnesses
for alignments, corrections and induced transports.

For a special datum $X$, `SpecialData.identifies_one` uses the same special
pair twice. The unit fixes the point and the discrepancy for each Galois
element is the unit in its stabilizer. By `SpecialCanonicalStatement`, choose
a canonical comparison $C$ for this identification. By
`SpecialComposeStatement`, $C\circ C$ is canonical for $1\cdot 1$, hence
for the same map. Uniqueness gives $C(C(z))=C(z)$ for every class $z$.
Injectivity gives $C(z)=z$, so the identity equivalence is canonical.

Now take a transport $C$ from $X$ to $Y$ over $y$.
`SpecialIdentifiesStatement` gives the reverse identification over $y^{-1}$.
Choose its canonical comparison $C'$ by `SpecialCanonicalStatement`. The
composite $C'\circ C$ is canonical over $yy^{-1}=1$, so the identity
calculation gives $C'(C(w))=w$. Writing each class of $Y$ as $C(w)$
by surjectivity proves $C'=C^{-1}$ pointwise. This transfers canonicity
to the inverse equivalence.

For two successive transports, the identification over the product follows
from `SpecialIdentifiesStatement` and canonicity from `SpecialComposeStatement`.
Pairing the given identification with `SpecialCanonicalStatement` supplies
existence. `SpecialEllipticStatement` and `SpecialCompatibleStatement` give
the remaining conclusions on ellipticity, inner abelianization and special
coset classes.
