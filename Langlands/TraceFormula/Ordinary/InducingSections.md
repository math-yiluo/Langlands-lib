# Central translation in an inducing representation

Arthur, *A Stable Trace Formula I*, §3, pp. 46–47, averages the spectral
expansion over a central quotient before (3.14). This module derives two
operator identities for that step from right translation and the covariance
of sections. These hypotheses apply to a Hilbert space realization without
requiring irreducibility of the induced action.

For a homomorphism $i:M\to H$ and a unitary class $\pi$ of $M$,
`InducingSections` specifies a strongly continuous isometric representation
$\rho$ on a complex Hilbert space and a dense stable submodule that embeds
linearly into functions on $H$ valued in the space of the model of $\pi$.
There the action is right translation and sections satisfy
$$
s(i(m)x)=\pi(m)s(x).
$$
Only the norm-one part of the inducing group is intended for $M$. The
modulus and height twist restrict trivially there. This is a condition on
a given realization, leaving its parabolic construction open.

If $i(m)=z$ is central in $H$ and $\pi(m)=c\,\mathrm{Id}$, the two laws
imply $\rho(z)s=cs$ by injectivity. `central` extends the equality to the
whole space by continuity and density. On a second countable group with
Borel measure finite on compact sets, `action` integrates $f(g)\rho(g)$
against a compactly supported continuous test, linearly in $f$.
For left invariant measure, `act_translate` changes variables to cancel
a left translation of the test with the corresponding action on vectors.
Thus for unitary $c$, `action_translate` gives
$$
\rho(f(z\,\cdot))=c^{-1}\rho(f).
$$

Suppose a central subgroup acts through the character $\zeta$, and the
group, subgroup and quotient measures satisfy the quotient integration
formula with right invariant subgroup measure. `action_eq` compares all
matrix coefficients via `CentralLift.inner_integrated`. Equal central
projections then give equal operators. Under left invariance of group
measure, `fixed` applies this result to a translated test. If the projection
is left invariant under $k$, every vector in the operator image is fixed
by $\rho(k)$, even when the lift itself lacks this invariance.
