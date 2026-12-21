# Compact lifts and the integrated action on central tests

Arthur, *A stable trace formula I. General expansions*, §1, pp. 13–15,
uses tests with inverse central character, and §2, pp. 24–25, uses projection
against the central character. We prove a continuous version of this
projection and lifting procedure by a cutoff argument. It applies, for
example, to the central subgroup in a height domain when the indicated
topological and measure hypotheses hold.

Let $Z$ be a closed subgroup of a locally compact topological group $H$.
The measure on $Z$ is right invariant, finite on compact sets and positive
on nonempty open sets. Let $\zeta$ be a continuous unitary character of $Z$.
The range of `CentralLift.linearProject`,

$$
g\longmapsto \left(x\longmapsto \int_Z g(zx)\zeta(z)\,dz\right),
$$

on continuous compactly supported tests is exactly
`continuousTestSubmodule Z ζ` (`range_linearProject`). Functions in this
submodule satisfy $f(zx)=\zeta(z)^{-1}f(x)$ and have topological support
contained in $ZC$ for some compact $C$.

For the forward direction the integrand has locally uniform compact support
in $z$. Indeed, for $x$ in a compact neighborhood $U$ it can be nonzero only
on the intersection of $Z$ with $\operatorname{tsupp}(g)U^{-1}$. This
proves continuity. The closed set $Z\operatorname{tsupp}(g)$ contains the
support of the projection. Equivariance follows by right translation.

For the other direction take a continuous nonnegative cutoff $b$ of compact
support equal to one on $C$. Write $u(x)=\int_Z b(zx)\,dz$. This is
continuous, left $Z$-invariant and positive on $ZC$, by positivity at the
identity of the integrand for each point of $C$. The lift is $b(x)f(x)/u(x)$,
with value zero where the denominator vanishes. On the topological support
of $f$ the denominator is nonzero. Elsewhere $f$ vanishes in a neighborhood.
Thus the lift is continuous, and integration cancels the character and the
normalizing factor. `compactLift` takes an algebraic linear section using
the range theorem. It makes no assertion of continuity in a topology on
the test space or preservation of smoothness and compact-type conditions.

For a second countable group, `UnitaryClass.integratedLinear` proves
linearity of the integrated action by integrating after application to a
vector. Composing it with the section gives `centralAction`.
If $Z$ is central, the class has character $\zeta$ on $Z$, and the group,
subgroup and quotient measures are compatible, `centralAction_eq` identifies
the action with the integrated action of **every** compact lift by the
quotient integral formula in `CentralLift.action_eq_of_project_eq`. This
operator identity requires no trace-class assumption. Traceability of an
individual test remains a separate condition for using its character.
