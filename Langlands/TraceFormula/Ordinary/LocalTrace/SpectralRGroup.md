# The function i^M(τ) and the measure dτ of the spectral side

Sources (page numbers are the printed ones):

- James Arthur, *A stable trace formula III. Proof of the main theorems*,
  Ann. of Math. 158 (2003) (`arthur-stable-trace-formula-III`, SHA-256
  `47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`), §6,
  pp. 74–76. In (6.2), $i^G(\tau)$ is the function (3.2) of the second source
  on $T_{\mathrm{disc}}(G,\zeta)$, and $d\tau$ is the measure (3.5) there
  "with $i\mathfrak a^*_{G,Z}$ playing the role of $i\mathfrak a^*_G$"; the
  spectral expansion (6.4) uses the same objects $i^M(\tau)$ and $d\tau$ on
  $T_{\mathrm{disc}}(M,\zeta)$ for the Levi subgroups $M$.
- James Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993)
  (`arthur-1993-elliptic-tempered-characters`, SHA-256
  `252586bd9b5a50d81757ffb361c0d1836dabf3a421273066818dd56dab9be2c9`),
  §1 p. 83 for $\Pi_2$, §3 pp. 92–94 for the parameter space,
  the number $i(\tau)$ (3.2) on p. 94, the measure $d\tau$ (3.5) on p. 96 and
  the elliptic case (3.7) on p. 97.

The structure `Spectral` of the module `Invariant` has a field `index M τ`
for $i^M(\tau)$ and a field `μ M` for $d\tau$ on the parameters of
$T_{\mathrm{disc}}(M,\zeta)$, and treats both as given. The module
`RGroupFactor` defines Arthur's number (3.2) from the Weyl group data of a
parameter (`RGroupWeyl.index`) and his measure (3.5) from orbit data
(`DiscreteOrbits.measure`). This file connects the two: it states, as
properties of a `Spectral` structure, that its fields are these objects, and
derives the consequences used on the spectral side. It does not construct the
Weyl group data or the orbits from actual representations.

## R-group data of a family of parameters

For $L$ a Levi subgroup, a parameter $\tau\in T_{\mathrm{disc}}(L,\zeta)$
has a representative given by an essential triple $(M_\tau,\sigma,r)$
up to Weyl action, with $M_\tau\subseteq L$ a Levi subgroup.
Here $\sigma\in\Pi_2(M_\tau(F))$ is an irreducible tempered representation
square integrable modulo $A_{M_\tau}(F)$, the split component of the Levi
centre (Arthur 1993, pp. 83 and 92–94). Its central character restricts to
$\zeta$ on $Z(F)$ as in STF III, pp. 74–75.
The element $r$ belongs to the central extension $\widetilde R_\sigma$ of the R-group
$R_\sigma$. The number $i^L(\tau)$ is computed in the space
$\mathfrak a_{M_\tau}^L$, which varies with $\tau$.

`RGroupParams T` attaches to every element `τ` of a type `T`

- a finite-dimensional real vector space `V τ`, for $\mathfrak a_{M_\tau}^L$;
- a finite group `W τ`, for $W_\sigma$, with an `RGroupWeyl (W τ) (V τ)`
  (`weyl τ`) giving its action on $\mathfrak a_{M_\tau}^L$ and the subgroups
  $W^0_\sigma$ and $R_\sigma$;
- an element `r τ` of $R_\sigma$, the image of $r$.

`RGroupParams.index τ` is `(weyl τ).index (r τ)`, Arthur's
$$i(\tau)=|W^0_\sigma|^{-1}\sum_{w\in W_\sigma(r)_{\mathrm{reg}}}
\varepsilon_\sigma(w)\,|\det(1-w)_{\mathfrak a_{M_\tau}^L}|^{-1}.$$
The lemmas of `RGroupWeyl` carry over: `index_eq_zero` ($i(\tau)=0$ unless
$W_\sigma(r)_{\mathrm{reg}}$ is nonempty, that is unless
$\tau\in T_{\mathrm{disc}}$), `index_of_subsingleton` ($i(\tau)=1$ when
$\mathfrak a_{M_\tau}^L=0$, that is when $M_\tau=L$) and `index_of_eq_bot`
((3.7): $i(\tau)=|\det(1-r)_{\mathfrak a_{M_\tau}^L}|^{-1}$ when
$W^0_\sigma=1$).

## The properties of a spectral structure

For `P : Spectral D`:

- `P.IndexIsRGroup R`, for `R M : RGroupParams (P.Param M)`, states
  `P.index M τ = (R M).index τ` for all `M` and `τ`: the function
  $i^M(\tau)$ is Arthur's (3.2).
- `P.MeasureIsDiscrete O ν`, for orbit data `O M : DiscreteOrbits (P.Param M)
  (A M)` of a group `A M` (for $i\mathfrak a^*_{M,Z,F}$) and measures `ν M`
  on it (for $d\lambda$), states `P.μ M = (O M).measure (ν M)`: the measure
  $d\tau$ is Arthur's (3.5), with $i\mathfrak a^*_{M,Z}$ in place of
  $i\mathfrak a^*_M$ as in the first source.

Consequences, proved from the lemmas above:

- `Spectral.index_eq_zero`, `Spectral.index_eq_one` and
  `Spectral.index_of_eq_bot`: under `IndexIsRGroup`, $i^M(\tau)$ vanishes off
  $T_{\mathrm{disc}}$, equals $1$ when $\mathfrak a_{M_\tau}^M=0$, and is
  $|\det(1-r)|^{-1}$ when $W^0_\sigma=1$.
- `Spectral.discrete_eq_tsum`: under `MeasureIsDiscrete`, the right side of
  (6.2) for $L$ is the sum over the orbits,
  $$\int i^L(\tau)f_L(\tau)\,d\tau=\sum_{\tau}|\widetilde R_{\sigma,r}|^{-1}
  |\mathfrak a^\vee_{L,\sigma}/\mathfrak a^\vee_{L,F}|^{-1}
  \int i^L(\tau_\lambda)f_L(\tau_\lambda)\,d\lambda,$$
  provided the integrand is integrable for $d\tau$, the maps
  $\lambda\mapsto\tau_\lambda$ are measurable and the weights are finite
  (they are when $\widetilde R_{\sigma,r}$ and
  $\mathfrak a^\vee_{L,\sigma}/\mathfrak a^\vee_{L,F}$ are finite and
  nonempty, as they are for actual parameters). The weights are never $0$
  (`DiscreteOrbits.weight_ne_zero`), since `Nat.card` takes finite values.

## Proofs

The statements on `RGroupParams` are the corresponding lemmas of
`RGroupWeyl` applied to `weyl τ` and `r τ`. In `discrete_eq_tsum`, the
measure (3.5) is a sum of measures, so `integral_sum_measure` splits the
integral over the orbits. Each summand is $c\cdot\nu_*$ with $c$ the weight
of the orbit and $\nu_*$ the image of $d\lambda$; the integrand is integrable
for $c\cdot\nu_*$ since this measure is at most the sum, hence for $\nu_*$,
because $c\ne 0,\infty$ and $\nu_*\le c^{-1}(c\cdot\nu_*)$. Then
`integral_smul_measure` takes out $c$ and `integral_map` changes variables to
$\lambda$.
