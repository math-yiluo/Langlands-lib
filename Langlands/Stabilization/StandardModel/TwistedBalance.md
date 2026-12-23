# Twisted comparison on compatible global families

Arthur, *The Endoscopic Classification of Representations*, pp. 197–200
and 264–268, compares two expansions on the twisted linear group and
uses the resulting vanishing (5.2.5) on arbitrary compatible families
(5.2.6). Subtracting the stable remainder from the discrete trace gives
(5.2.9). See also Mok, *Endoscopic Classification of Representations of
Quasi-Split Unitary Groups*, pp. 129–130 and 161–163, in particular
(6.2.3). `TwistedBalanceStatement` isolates the deduction from the
expansions, specialization to a parameter, and the twisted weight formula.

Let $Y$ be a compatible family and $f$ a common source for its symmetric
representatives. At the linear parameter $\varphi$, `stable` evaluates the
contribution of a datum on its representative. `predicted` uses the given
linear form $M_e$ for a simple datum and the entire stable contribution
otherwise. Thus `remainder` is $\iota_e(S_e-M_e)$ on the simple data and
zero elsewhere. Here $S_e$ denotes the stable contribution before
subtraction. `distributions` also records the invariant form and takes
the discrete trace as the spectral remainder on these simple data.

`Specializes` supplies the full weighted stable identity at $f$.
`Expansion` assumes a grouped spectral formula for the source form and a
grouped endoscopic formula for the weighted predictions over the finite
support of $Y$, with the same scale. This formulation presumes that the
ambient discrete trace vanishes. It also assumes descent to the same value
on regular Weyl terms and elliptic representatives in the single twisted
fibre, using the twisted intertwining relation. These assumptions concern
the twisted group. The statement does not establish the expansions, the
trace vanishing or the intertwining relation.

`Balanced.stable_sum` asserts that the sum of the weighted remainders is
zero. `simple` and `other` evaluate `difference`, the weighted trace minus
this remainder, on the full index. For any finite set $U$ outside which
`difference` vanishes, `total` expresses the sum of **all** weighted traces
as the finite sum of `difference` on $U$. Only the latter sum is restricted
to $U$. The theorem imposes no assumption that traces vanish off $U$.
