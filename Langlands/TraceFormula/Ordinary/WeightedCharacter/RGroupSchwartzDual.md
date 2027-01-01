# Conjugation of central Schwartz tests and their traces

The conjugated factor of the test in Arthur, *A stable trace formula III*,
§6, has the inverse central character. `UnitaryClass.SchwartzDualStatement`
is a consequence of the compact open level definition of `CentralSchwartz`
and the unitary contragredient identity on compact tests in
`UnitaryClass.ContragredientStatement`.

For a topological group admitting a compact open subgroup, weights
$\Xi,\sigma$, subgroup $Z$ and character $\zeta:Z\to S^1$, the statement
asserts that $Cf(x)=\overline{f(x)}$ defines a conjugate-linear topological
isomorphism from the central Schwartz space for $\zeta$ to that for
$\zeta^{-1}$. Conjugation preserves bi-invariance and the absolute values
in all the level seminorms. The spaces have their locally convex inductive
limit topologies. This formulation concerns the compact open levels.

For a second countable group with its Borel measurable space, a measure
$\mu$ finite on compact sets and a measure $\mu_Z$ on $Z$,
`UnitaryClass.HasSchwartzTrace` says that $\theta$ is the unique continuous
linear functional satisfying the compact lift condition. For every compactly
supported continuous $F$ projecting to a central Schwartz test $f$ by
`CentralLift.project` with $\mu_Z$ and $\zeta$, the integrated action
$\pi(F)$ with $\mu$ must be trace class and $\theta(f)=\operatorname{tr}\pi(F)$.
This is the normalization of the constituent characters in
`RGroup.Packet.HasSchwartzCharacters`.

If $\pi$ admits such a trace $\theta$ and $\tau$ is contragredient to
$\pi$, the statement supplies a trace $\psi$ with the same uniqueness
property for $\tau$ and $\zeta^{-1}$ and gives
$\psi(Cf)=\overline{\theta(f)}$ on all Schwartz tests. The compact lift
condition transports because the conjugate lift projects to $Cf$ and the
trace on the contragredient is the conjugate trace. Existence for the
original class is a hypothesis.
