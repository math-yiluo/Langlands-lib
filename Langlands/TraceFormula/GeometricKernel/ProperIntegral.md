# Integration of the proper contribution to conjugation

Use the convention $f^z(g)=f(zg\theta(z)^{-1})$. Fix truncation data
$D$, a based action, a circle character $\omega$, and either the full
set or one geometric class. Write $J_t$ for `HasExpansion.evaluation`
with the given degree bound $d$.

`Data.properSum` applies `Adelic.properDiagonal` to a representative of
the canonical automorphic quotient. The sum over all proper intermediate
parabolics is inside `Data.properIntegral`, which uses the canonical
quotient measure. Under `HasExpansion` and `CutoffBoundsStatement`,
`properSum_integrable` proves descent from adelic points and integrability
for $t$ sufficiently deep. A single depth works for all tests supported
in a given compact set, all $z$ in a given compact set, and all the above
class selections. Indeed, the sum is the difference of the diagonals
with shifts $z$ and $1$. Adjoining $1$ to the compact set of shifts
allows one application of `shifted_integrable` to handle both. Subtraction
then gives the difference of their integrals. This proof does not infer
integrability of the separate intermediate parabolic terms.

The two integrals have polynomial continuations of degree at most $d$.
Subtracting them shows in `properFunctional_eq_polynomial` that at every
$t$ the continuation of `properIntegral` gives the linear form
\[
 C_z(f)=\omega(z)^{-1}J_t(f^z)-J_t(f).
\]
From $(f^z)^w=f^{zw}$, `properFunctional_mul` proves
$C_{zw}(f)=C_z(f)+\omega(z)^{-1} C_w(f^z)$. The compact conjugation
identity makes $C_k=0$ for $k\in D.K$, so $C_{zk}=C_z$. These identities
of linear forms use `HasExpansion` alone. The additional cutoff bounds
enter when identifying the forms with the continued proper integrals.
