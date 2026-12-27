# Integrating the flag weight on a rational centralizer quotient

For a twisted element \(d\), `Adelic.flagIntegral` integrates the signed
weight times the orbital summand on the norm-one adelic group modulo
the rational twisted centralizer of \(d\). The quotient measure comes
from Haar measure on the norm-one group and counting measure on the
rational centralizer. The orbital summand retains the character and the
split central average.

For rational \(d\), `FlagReduction.compact_cover` obtains a compact set
of lifts covering all supporting cosets for a given compact test support.
For each member of the finite index set rationally twisted conjugate to
\(d\), choose one rational transporter. Any other such transporter differs
on the left by a member of the rational stabilizer. Hence the finitely
many translates of the norm-one part of the compact reduction region
suffice.

`FlagReduction.integrable` uses invariance under the stabilizer, assuming
the character is trivial on rational points. The flag weight is measurable
and bounded on the compact lifts, and the orbital summand is continuous
for continuous compactly supported tests and a continuous character. The
descended product is therefore measurable and bounded with compact
support. Local finiteness of the quotient measure proves integrability.

`FlagReduction.unfold` translates the rational fundamental domain by the
representatives of the stabilizer cosets in the rational group. These
translates form a fundamental domain for the stabilizer. Unfolding the
nonnegative norm first proves absolute convergence of the period on the
rational domain. Unfolding the complex product gives `flagIntegral`.
This argument extends the rational quotient calculation for an elliptic
orbit to the measurable signed flag weight.
