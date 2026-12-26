# From projected invariance to finite rank

`RGroup.hecke` proves `RGroup.HeckeStatement`. It combines three results:
`centralLiftDensity` (module `CentralLiftDensityProof`) for the existence of
a compact lift, `CentralCharacterTest.exists_isBiInvariant` (module
`Ordinary.Nonarchimedean`) for the compact open subgroup, and the three
assertions of `RGroup.integrated` (module `RGroupIntegratedProof`), which
proves `RGroup.IntegratedStatement`.

**Existence of a lift.** The central Hecke test \(f\) is continuous by
local constancy, equivariant and compactly supported modulo \(C\), so the
first assertion of `centralLiftDensity` (for the closed subgroup \(C\)) gives
\(F\in C_c(G)\) with \(P_\omega F=f\), where
\(P_\omega F(x)=\int_C F(cx)\omega(c)\,d\mu_C(c)\) is
`CentralLift.project`.

**The compact open subgroup.** Choose \(K\) from
`CentralCharacterTest.exists_isBiInvariant` for \(f\), so \(f\) is left and
right invariant under \(K\). It depends only on \(f\), not on the lift.

**Translation identities.** Let \(F\) be any lift. For \(k\in G\) the
private definition `leftShift` is \(L_kF(g)=F(k^{-1}g)\), again continuous
with compact support. The projection and the integrated action satisfy
\[
 P_\omega L_k F(g)=P_\omega F(k^{-1}g),\qquad
 A_{L_kF} x=\rho(k) A_F x
\]
(`project_leftShift`, `integrated_leftShift`). For the first, centrality
of \(C\) lets \(k^{-1}\) pass the integration variable in \(C\). For the
second, change variables by left Haar invariance
(`integral_mul_left_eq_self`) and commute the linear isometry \(\rho(k)\)
with the vector integral.

**Fixed vectors.** For \(k\in K\), the first identity and left
\(K\)-invariance of \(f\) give \(P_\omega L_kF=P_\omega F\). The descent
assertion of `RGroup.integrated`, which uses the scalar action
\(\rho(c)=\omega(c)I\), centrality of \(C\) and the compatibility of
\(\mu,\mu_C,\nu\), therefore gives \(A_{L_k F}=A_F\). By the second
identity, \(\rho(k)A_Fx=A_Fx\) for every \(x\), so the range of \(A_F\)
lies in \(H^K\).

**Trace class and expansion.** The hypothesis on fixed spaces makes
\(H^K\) finite dimensional, so `Analysis.isTraceClass_of_range_le` shows
that \(A_F\) is trace class. The first assertion of `RGroup.integrated`
then gives the traceability of every constituent class, and its second
assertion gives, for every \(r\in E\), that \(R(r)A_F\) is trace class with
the stated trace expansion.
