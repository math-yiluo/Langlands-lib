# Proof of the trace formula on compactly supported lifts

`RGroup.integrated` proves `IntegratedStatement`. This implements the
character expansion (2.3) of Arthur, *On elliptic tempered characters*,
Acta Math. 171 (1993), pp. 87–88, on the domain described in
`RGroupIntegrated`. The proof uses the resolution and commutant theorem
`RGroup.resolution` of `RGroupResolutionProof` and the trace computation
`RGroup.trace_expansion` of `RGroupTraceProof`.

## Integrated action and restriction

For each vector $x$ the integrand $f(g)\rho(g)x$ is continuous with
compact support, hence integrable. Move each bounded operator $R(r)$
through the integral and use the self-intertwining relation. This shows
that the ambient operator $A_f$ commutes with $R(r)$.

Apply `RGroup.resolution` and take the resulting constituent operators
$T_a$. At the first index, the inclusion is the ordinary inclusion
of the closed subspace. The integral commutes with that linear isometry,
so the restriction of $A_f$ to the subspace is the integrated operator
of `Packet.model`. The intertwining equation at the first index thus
identifies $T_a$ with this operator.

## Trace and central projection

Apply `RGroup.trace_expansion` with the identity label map and the
operators $T_a$. By `UnitaryClass.ofModel_traceable_iff`, traceability
of each model is equivalent to that of its unitary class. When the
ambient operator is trace class, `UnitaryClass.character_ofModel`
identifies each constituent trace with the character of its class.
Expanding the finitely supported sums identifies the evaluation on labels
with that on `virtual q.classes r`.

For the last assertion apply `CentralLift.inner_integrated` to the entire
ambient subspace. For vectors $x,y$ it writes the matrix coefficient
$\langle y,A_fx\rangle$ as the quotient integral of the central projection
of $f$ times $\langle y,\rho(g)x\rangle$ at a representative $g$ of each
coset. Equality of the projected functions gives equality of every matrix
coefficient and hence of the operators.
