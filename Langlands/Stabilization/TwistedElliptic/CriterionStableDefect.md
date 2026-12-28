# A cochain with geometric central defect

For a factorization $A$ and a cover reduction $C$ as in
[CriterionCover](CriterionCover.md), this calculation separates the
simply connected cochain in the forward direction of the Langlands
criterion (Labesse 2004, Theorem IV.2.2). Use $B,H,\pi,Z,\Delta,\iota$
as in [CriterionDefect](CriterionDefect.md). Write $\gamma$ for lifted
conjugation on $C_I(B)$ by points of the enlarged stable group.

Let $b$ be the inverse of the image of `C.a` in $H(B)$ and $S_\sigma$
the image of `A.s σ`. Then `shiftAction` is $\gamma_b$ and
`stableAction` is $\gamma_{S_\sigma}$. Take lifts
$L_\sigma=\Delta l_\sigma$ satisfying
$\iota(c_\sigma)\pi(L_\sigma)^{-1}\in Z(B)$. Define `adjusted` by

$$
k'_\sigma=\gamma_b(k_\sigma),\qquad
m_\sigma=k'_\sigma L_\sigma.
$$

## Two calculations of the defect

`stable_eq` gives $bS_\sigma=\iota(c_\sigma)\sigma(b)$. The lifted
action of $\iota(c_\sigma)$ is conjugation by $L_\sigma$ because the
error in $Z(B)$ acts trivially. Composition and Galois equivariance of
lifted conjugation give `shiftAction_stableAction`

$$
\gamma_b\gamma_{S_\sigma}(\sigma Y)
 =L_\sigma\sigma(\gamma_bY)L_\sigma^{-1}.
$$

Write $d$ for the image in $C_I(B)$ of $\Delta d^0_{\sigma,\tau}$ from
`C.stable`. The action $\gamma_b$ fixes this covering torus point. Thus
applying it to the stable equation gives

$$
k'_\sigma L_\sigma\sigma(k'_\tau)L_\sigma^{-1}d=k'_{\sigma\tau}.
$$

Rearranging, one obtains

$$
m_{\sigma\tau}^{-1}m_\sigma\sigma(m_\tau)
 =L_{\sigma\tau}^{-1}d^{-1}L_\sigma\sigma(L_\tau).
$$

All factors on the right are diagonal. This accounts for geometricality
with $m_{\sigma\tau}^{-1}$ on the left.

On the other hand `C.discrepancy_eq` and the projection formula give
the discrepancy of `C.corrected` as $\pi(k'_\sigma)\iota(b_\sigma c_\sigma)$,
where $b_\sigma$ denotes `A.b σ`. The factor
$\iota(b_\sigma c_\sigma)\pi(L_\sigma)^{-1}$ belongs to $Z(B)$ by
`enlargementCentre` and the lift condition, so commutes with
$\pi(k'_\sigma)$. Hence the discrepancy agrees with $\pi(m_\sigma)$
modulo $Z(B)$ in the sense of `central_defect_of_discrepancy`.
Consequently $m_\sigma\sigma(m_\tau)m_{\sigma\tau}^{-1}$ is central.
Conjugating by $m_{\sigma\tau}^{-1}$ fixes it and gives exactly the
diagonal product computed above. This proves both conclusions of
`adjusted_defect`.
