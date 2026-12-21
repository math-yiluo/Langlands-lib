# Proof of the proper Levi transfer on the completed discrete spaces

The theorem `inducedTransfer` proves `InducedTransferStatement`.
Let $X,Y$ be inducing parabolics with `X.Transport Y τ`, where
$\tau=\operatorname{Ad}(d\theta)$, and let $\omega,\xi$ satisfy the
character hypotheses of the statement. Both realized actions exist.
For any choice of these actions the pointwise operator
$$
(T_a f)(g)=\omega(\theta^{-1}(d^{-1}ga)) f(\theta^{-1}(d^{-1}ga))
$$
extends to a unique surjective linear isometry at every $a$, equal to
$T_d$ followed by the twisted target action of $ad^{-1}$
(Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1204–1205).

## The proof

The proof applies the conditional theorem `inducedTransfer_of_sections` of the module
`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransferReduction`
to the five results below. The module names are relative to
`Langlands.TraceFormula.TwistedDiscrete.ProperLevi`.

| Hypothesis | Theorem | Module |
| --- | --- | --- |
| `InducedRealizationStatement` | `inducedRealization` | `InducedRealizationProof` |
| `InducedTransportNormStatement` | `inducedTransportNorm` | `InducedTransportNormProof` |
| `DiscreteTransportStatement` | `discreteTransport` | `DiscreteTransportProof` |
| `LeviSplitCharacterStatement` | `leviSplitCharacter` | `LeviSplitCharacterProof` |
| `TransferExtensionStatement` | `transferExtension` | `TransferExtensionProof` |

The adelic group and both Hilbert spaces live in `Type 0`, so the
reduction uses the universe-polymorphic `transferExtension` at `0, 0`.

The mathematical argument, recorded in detail on the Markdown page of
`InducedTransferReduction`, runs as follows.

1. The subgroup $\Gamma=U_P(\mathbb A_F)M(F)$ lies in the norm-one
   subgroup $G(\mathbb A_F)^1$ (unipotence on the first factor, the
   product formula on the second), so $\xi$ is trivial on $\Gamma$, and
   by the image identity of `InducedTransportNormStatement` also on
   $\tau\Gamma=U_Q(\mathbb A_F)M(F)$. `InducedRealizationStatement` then
   provides realized actions on `X.Space` and `Y.Space`.
2. The character
   $\chi=\xi\omega/(\xi\circ\tau)$ is continuous, trivial on the
   canonical split centre $A_G$ by the assumed relation
   $\xi(\tau z)=\xi(z)\omega(z)$, on $G(F)$ by rationality of $\tau$ and
   the product formula, and on $\Gamma$. Comparing $\chi$ with the trivial
   character by `LeviSplitCharacterStatement` gives triviality on the
   positive split component $A_M$ of the Levi.
3. For given realized actions $B$ and $C$, the exact graph of the section
   models (`IsSectionModel`) and `DiscreteTransportStatement` with the
   prescribed norm show that a source form of norm $t$ evaluates to $f$ if
   and only if a target form of norm $t$ evaluates to
   $(\omega f)\circ\tau^{-1}$, which is the value of the transfer at
   $a=d$. Applying the reverse implication to $f=(h\circ\tau)/\omega$
   recovers every target evaluation $h$. Injectivity of target evaluation
   ensures that any form with the transferred evaluation has norm $t$.
4. `TransferExtensionStatement` turns these two facts at $a=d$ into the
   unique isometries $T_a$ for all $a$, with
   $T_a=\rho_Y^\xi(ad^{-1})\circ T_d$.
