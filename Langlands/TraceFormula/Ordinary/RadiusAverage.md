# Passing a sum of distributions through central averaging

James Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§2 p. 25 and §3 pp. 36, 38, averages over the central quotient and uses
the absolute radius sum (3.1) in the proof of (3.4). This module proves
a sufficient analytic criterion for the averaging step of that argument.

Let $Z$ be a topological group and $Q=\Gamma\backslash Z$ a compact
left quotient. For a continuous test orbit $f:Z\to E$ and a continuous
real-linear form $A:E\to\mathbb C$ such that $A(f(\gamma z))=A(f(z))$
for $\gamma\in\Gamma$, `orbit` is the continuous function
$\Gamma z\mapsto A(f(z))$ on $Q$. In the central application $Z$ denotes
the norm-one part of the adelic centre used in the projection, $\Gamma$
the rational subgroup and $f(z)$ a translate of the lifted test.

Suppose $E$ is a barrelled real topological vector space with its additive
uniformity. Let $B_i$ be continuous real-linear forms satisfying the same
invariance on this orbit. Assume that for **every** $x\in E$,
$\sum_i B_i(x)=A(x)$ in the sense of the net of finite subsums. Then
`invariant_sum` gives the required invariance of $A$ by uniqueness of limits.
`hasSum_orbit` proves convergence in $C(Q,\mathbb C)$ with its uniform topology.
Indeed, at each $x$, the sum of $|B_i(x)|$ bounds all finite subsums in
modulus. The Banach–Steinhaus theorem gives equicontinuity of the partial
sums on $E$. Composing with $f$ and using the quotient map gives
equicontinuity on $Q$ by testing continuity into the space of functions
of the finite index sets with the uniform topology. Pointwise convergence
on this compact domain therefore implies uniform convergence.

For a finite Borel measure $\nu$ on $Q$ and a continuous circle character
$\zeta$ trivial on $\Gamma$, `hasSum_average` gives

$$
 \sum_i\int_Q B_i(f(z))\zeta(z)\,d\nu(\Gamma z)
 = \int_Q A(f(z))\zeta(z)\,d\nu(\Gamma z).
$$

The weight descends continuously, so `compactWeightedIntegral` is a
continuous linear map on the space in which the sum converges. The
normalization is exactly that of `CentralProjection.average` with the
given measure and the positive character. The index set can be all real
radii. This proves neither the original pointwise radius expansion nor
absolute convergence of a joint integral over radii and spectral parameters.
