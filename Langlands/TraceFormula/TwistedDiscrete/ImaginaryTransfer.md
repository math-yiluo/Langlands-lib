# Imaginary transfer and the two level projections

Müller–Wakatsuki, *Absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, §9 pp. 13–14, define the transfer $S$ and assert its unitarity on the imaginary axis. Section 11, pp. 14–16, forms $U=M_{P\mid Q}(0)S$ and transports the level projection through $U$. `ImaginaryTransferStatement` gives a completed-space version for a presented algebraic transport with trivial twisting character. It adds uniqueness and strong continuity, and states these results without proof.

Write $\tau$ for the adjoint action of the twisted representative and $Q=\tau P$. The map on parameters uses `realWeylParameter X.l t.levi.inv Y.π`, so the transporting Levi isomorphism enters by inverse pullback. At $i\nu$ the formula for a represented form in `Transport.imaginarySection` is

$$\phi(\tau^{-1}g)\exp\big(\langle i\nu,H_P(\tau^{-1}g)\rangle-\langle i w\nu,H_Q(g)\rangle\big).$$

The equation in `IsImaginaryTransfer` uses `Y.Represents` on the completed space and does not require the transferred section to be compact finite. It also specifies intertwining against the transported imaginary representation and strong continuity in the parameter coordinates of $P$.

For imaginary induced actions on the two spaces the statement requires a unique such family of unitary transfers. For every unitary standard operator $Z$ from $Q$ to $P$ at zero, let $U=ZS$. If $K_0$ is a compact open finite level inside the original adelic compact, set $K_0^w=\tau^{-1}K_0$. The conclusion is covariance of $U$ on this subgroup and

$$U\operatorname{pr}_{K_0^w}=\operatorname{pr}_{K_0}U.$$

Both projections use the action at $i\nu$ on the original space. They are orthogonal projections onto the closures of the fixed spaces, which are closed for isometric actions. The conjugated subgroup can lie outside the original compact. The statement imposes no full-group covariance on $U$ at a nonzero parameter. Differential conjugation and the existence of the standard operator are separate results.
