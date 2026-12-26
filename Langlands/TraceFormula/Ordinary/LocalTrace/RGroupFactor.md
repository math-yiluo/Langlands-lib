# The R-group factor i(τ) and the measure dτ on T_disc

Sources (page numbers are the printed ones):

- James Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993)
  (`arthur-1993-elliptic-tempered-characters`, SHA-256
  `252586bd9b5a50d81757ffb361c0d1836dabf3a421273066818dd56dab9be2c9`),
  §1 p. 83 for $\Pi_2(M(F))$, §3 pp. 92–94 for the triples and §2,
  p. 86, for $W^0_\sigma$ and $R_\sigma$; §3: $T_{\mathrm{ell}}(G)$ on p. 93; $W_\sigma(r)_{\mathrm{reg}}$,
  $T_{\mathrm{disc}}(G)$ and the number $i(\tau)$ (3.2) on p. 94; the
  lattices $\mathfrak a^\vee_{G,\sigma}$, $\mathfrak a^\vee_{G,F}$ on p. 95;
  the measure $d\tau$ (3.5) and Proposition 3.1 on p. 96; the elliptic case
  (3.7) and Corollary 3.2 on p. 97.
- James Arthur, *A stable trace formula III. Proof of the main theorems*,
  Ann. of Math. 158 (2003) (`arthur-stable-trace-formula-III`, SHA-256
  `47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`), §6,
  pp. 74–75. In (6.2), $i^G(\tau)$ is the function (3.2) of the first source on
  $T_{\mathrm{disc}}(G,\zeta)$, and $d\tau$ is the measure (3.5) "with
  $i\mathfrak a^*_{G,Z}$ playing the role of $i\mathfrak a^*_G$".

The spectral side (6.2) of the local trace formula is
$\int_{T_{\mathrm{disc}}(G,\zeta)}i^G(\tau)f_G(\tau)\,d\tau$. This file
defines the two ingredients that come from finite groups: the number
$i(\tau)$ and the measure $d\tau$. The structure `Spectral` of the module
`Invariant` has fields `index` and `μ` for these. This file does not
connect them to it.

## Weyl group data

Choose a representative $(M,\sigma,r)$ of $\tau$ with
$\sigma\in\Pi_2(M(F))$, an irreducible tempered representation square
integrable modulo the split component $A_M(F)$ of the Levi centre
(Arthur 1993, pp. 83 and 92). In the central setting of STF III, §6,
pp. 74–75, the central character of $\sigma$ restricts to $\zeta$ on $Z(F)$.
These subgroups serve different purposes and can differ even for a split torus.
Let $W_\sigma$ be the stabilizer of $\sigma$ in the
Weyl group of $\mathfrak a_M$. In §2, p. 86, $W^0_\sigma$ is the normal
subgroup of the $w\in W_\sigma$ for which the operator $R(w,\sigma)$ is a
scalar. It is the Weyl group of a root system $\Delta_\sigma$ on $\mathfrak
a_M$, made of multiples of roots of $(G,A_M)$. The R-group $R_\sigma$ is
identified with the subgroup of $W_\sigma$ preserving a chamber $\mathfrak
a^+_\sigma$ of $W^0_\sigma$, and $W_\sigma=W^0_\sigma\rtimes R_\sigma$. The element $r$
lies in the central extension $\widetilde R_\sigma$ of $R_\sigma$, and enters
$i(\tau)$ through its image in $R_\sigma$.

`RGroupWeyl W V` records a group `W` (for $W_\sigma$), a linear action
`act` of `W` on a real vector space `V`, a normal subgroup `W₀`
($W^0_\sigma$) and a complement `R` ($R_\sigma$). The space `V` stands for
$\mathfrak a_M^G$. Arthur's elements act on $\mathfrak a_M=\mathfrak
a_M^G\oplus\mathfrak a_G$ and fix $\mathfrak a_G$ pointwise. So the file
works with $\mathfrak a_M^G$ alone:

- `IsRegular w`: $w$ fixes no nonzero vector of $\mathfrak a_M^G$. This is
  Arthur's condition $\mathfrak a_M^w=\mathfrak a_G$ defining
  $W_{\sigma,\mathrm{reg}}$.
- `discriminant w` is $|\det(1-w)_{\mathfrak a_M^G}|$.
- `sign r w` is the determinant on $\mathfrak a_M^G$ of $wr^{-1}$. For $r$ in
  $R_\sigma$ and $w$ in the coset $W^0_\sigma r$, $wr^{-1}$ is the projection
  of $w$ onto $W^0_\sigma$ for the decomposition $W_\sigma=W^0_\sigma
  R_\sigma$. Arthur's $\varepsilon_\sigma(w)$ is the sign of this projection
  in the reflection group $W^0_\sigma$, which is its determinant: each
  reflection of $\mathfrak a_M$ has determinant $-1$ on $\mathfrak a_M$, and
  so on $\mathfrak a_M^G$. The structure does not require `W₀` to act by
  reflections. For data that do not come from a root system, `sign` is still
  the determinant.
- `regularCoset r` is $W_\sigma(r)_{\mathrm{reg}}$, the regular elements of
  the coset $W^0_\sigma r$.

`index r`, for $r$ in `R`, is Arthur's (3.2),
$$i(\tau)=|W^0_\sigma|^{-1}\sum_{w\in W_\sigma(r)_{\mathrm{reg}}}
\varepsilon_\sigma(w)\,|\det(1-w)_{\mathfrak a_M^G}|^{-1}.$$
The following tests apply to representatives of Weyl orbits of essential
triples already in $T(G)$ (Arthur 1993, pp. 93–94). They take the image
of $r$ in $R_\sigma$ and do not test essentiality.
`IsDiscrete r` says that $W_\sigma(r)_{\mathrm{reg}}$ is nonempty, the
condition defining $T_{\mathrm{disc}}(G)$. `IsElliptic r` says that $r$ is
regular, the condition $r\in R_{\sigma,\mathrm{reg}}$ defining
$T_{\mathrm{ell}}(G)$.

Proved in this file:

- `isRegular_iff_det_ne_zero`, `discriminant_ne_zero_iff`: for
  finite-dimensional $\mathfrak a_M^G$, $w$ is regular if and only if
  $\det(1-w)\neq0$.
- `index_eq_sum_coset`: the sum may run over the whole coset $W^0_\sigma r$,
  since the irregular terms vanish with Lean's convention $0^{-1}=0$.
- `index_eq_zero_of_not_isDiscrete`: $i(\tau)=0$ off $T_{\mathrm{disc}}$.
- `IsElliptic.isDiscrete`: $T_{\mathrm{ell}}\subset T_{\mathrm{disc}}$.
- `sign_self`: $\varepsilon_\sigma(r)=1$.
- `index_of_eq_bot`: if $W^0_\sigma=\{1\}$ then $i(\tau)=|d(\tau)|^{-1}$ with
  $d(\tau)=\det(1-r)_{\mathfrak a_M/\mathfrak a_G}$, Arthur's (3.7). Arthur
  shows on p. 97 that $W^0_\sigma=\{1\}$ whenever $R_{\sigma,\mathrm{reg}}$
  is nonempty. That argument uses the chamber of $W^0_\sigma$ preserved by
  $R_\sigma$, which `RGroupWeyl` does not record, so the lemma assumes
  $W^0_\sigma=\{1\}$.
- `index_of_subsingleton`: if $\mathfrak a_M^G=0$, as for $M=G$, then
  $i(\tau)=1$.

## The measure

Arthur defines $d\tau$ by
$$\int_{T_{\mathrm{disc}}(G)}\theta(\tau)\,d\tau=
\sum_{\tau\in T_{\mathrm{disc}}(G)/i\mathfrak a^*_G}
|\widetilde R_{\sigma,r}|^{-1}\,
|\mathfrak a^\vee_{G,\sigma}/\mathfrak a^\vee_{G,F}|^{-1}
\int_{i\mathfrak a^*_{G,F}}\theta(\tau_\lambda)\,d\lambda .$$
Here $\widetilde R_{\sigma,r}$ is the centralizer of $r$ in $\widetilde
R_\sigma$, $\mathfrak a^\vee_{G,F}=\operatorname{Hom}(\mathfrak a_{G,F},2\pi
i\mathbb Z)$, $\mathfrak a^\vee_{G,\sigma}=\mathfrak a^\vee_{M,\sigma}\cap
i\mathfrak a^*_G$, and $i\mathfrak a^*_{G,F}=i\mathfrak a^*_G/\mathfrak
a^\vee_{G,F}$. With central data, $i\mathfrak a^*_{G,Z}$ replaces
$i\mathfrak a^*_G$.

A `DiscreteOrbits T A` consists of:

- `T`, standing for $T_{\mathrm{disc}}(G,\zeta)$, and `A`, the group
  $i\mathfrak a^*_{G,Z,F}$;
- `twist`, the action $\tau\mapsto\tau_\lambda$;
- an index type `Orbit` for the orbits of `A`, a point `base o` of each
  orbit, the group `RGroup o` ($\widetilde R_\sigma$) with its element `r o`;
- the subgroup `stabilizer o` of `A` ($\mathfrak a^\vee_{G,\sigma}/\mathfrak
  a^\vee_{G,F}$).

`weight o` is $(|\widetilde R_{\sigma,r}|\,|\mathfrak
a^\vee_{G,\sigma}/\mathfrak a^\vee_{G,F}|)^{-1}$ in $[0,\infty]$. The order
$|\widetilde R_{\sigma,r}|$ is `Nat.card` of `Subgroup.centralizer {r o}`.
For actual data both groups are finite. `Nat.card` of an infinite group is
$0$, and the weight is then $\infty$.

`measure ν` is the sum over the orbits of the image of a measure `ν` on `A`
(the measure $d\lambda$) under $\lambda\mapsto\tau_\lambda$, scaled by the
weight. `lintegral_measure` proves the defining formula (3.5) for nonnegative
measurable $\theta$, when each map $\lambda\mapsto\tau_\lambda$ is
measurable. The structure does not require `twist` to be an action or the
base points to represent distinct orbits.
