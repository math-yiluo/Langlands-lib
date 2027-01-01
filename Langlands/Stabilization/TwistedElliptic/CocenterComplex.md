# Projection onto a cokernel

`project_bijective` implements the elementary cochain argument for replacing
an injective two-term complex $A\to B$ in degrees $-2,-1$ by its cokernel
$Q$ in degree $-1$. It treats continuous total degree zero, with discrete
coefficients, and assumes local constancy of the source action on each point.

A source cycle is determined by its middle cochain $b$ since the other
nontrivial component maps to $\partial b$ under the injection $f$. To lift a
class from the target, lift a representing one-cocycle by an arbitrary section
of $B\to Q$. Its coboundary has a unique preimage under $f$, and applying
$f$ verifies the two-cocycle equation. Local constancy follows from the
section, continuity of multiplication on the acting group, local constancy
of the action at each point, and injectivity of $f$.

Conversely, when the projected cycle is a boundary, lift the witnessing
zero-cochain to an element $y$ of $B$. The discrepancy $b/(\partial y)$
lifts uniquely to a locally constant cochain in $A$. Its boundary together
with $y$ recovers the source cycle, as is seen on the middle component.
