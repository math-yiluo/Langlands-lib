# From continuous sections to proper Levi transfer

`inducedTransfer_of_sections` derives `InducedTransferStatement` from
`InducedRealizationStatement`, `InducedTransportNormStatement`,
`DiscreteTransportStatement`, `LeviSplitCharacterStatement` and
`TransferExtensionStatement`. It implements the passage from the
formula at the rational normalizer to the family of isometries in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*
II, X.5.1, pp. 1204–1205. The five statements are explicit hypotheses.

## The subgroups and characters

The subgroup $\Gamma=U_P(\mathbb A_F) M(F)$ lies in $G(\mathbb A_F)^1$.
For its first factor, the character logarithm vanishes by unipotence.
For its second factor, naturality reduces the claim to the product
formula. The same argument on $Q$ and the subgroup identity from
`InducedTransportNormStatement` show that $\xi$ is trivial on both
$\Gamma$ and $\tau\Gamma$, where $\tau=\operatorname{Ad}(d\theta)$.
`InducedRealizationStatement` thus supplies both realized actions,
including measurability for the twisted orbits.

The character left on removing the common twist is
\[
  \chi(g)=\frac{\xi(g)\omega(g)}{\xi(\tau g)}.
\]
It is continuous since $\tau$ comes from a scheme isomorphism.
It is trivial on $A_G$ by the assumed character relation, on $G(F)$ by
rationality and the product formula, and on $\Gamma$ by the two subgroup
calculations and triviality of $\omega$ there. Comparing $\chi$ with
$1$ via `LeviSplitCharacterStatement` proves triviality on the positive
split component of the Levi as well.

## The graph with a prescribed norm

Take any pair of realized actions. For any function $f$ on the adelic
group and real number $t$, put $v=f/\xi$. The source graph identifies
existence of a form of norm $t$ evaluating to $f$ with existence of a
vector of norm $t$ represented by the continuous section $v$.
`DiscreteTransportStatement` compares that condition in both directions
with existence of a target vector of the same norm represented by
$(\chi v)\circ\tau^{-1}$. By the target graph this means precisely
existence of a form of norm $t$ evaluating to
\[
 \xi\cdot ((\chi v)\circ\tau^{-1})=(\omega f)\circ\tau^{-1}.
\]
The identity is pointwise and uses only nonvanishing of circle values.

Applying this equivalence to a source form gives the forward range
inclusion and a target form of matching norm. Injectivity of target
evaluation forces that norm for every form with this evaluation.
Conversely, given target evaluation $h$, use $f=(h\circ\tau)/\omega$
and the reverse implication to obtain the other range inclusion.
These are the inputs at $a=d$ to `TransferExtensionStatement`. Its
conclusion supplies the unique isometry at each $a$, obtained from the
one at $d$ by the twisted target action of $a d^{-1}$.
