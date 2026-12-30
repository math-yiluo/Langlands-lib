# Transport and comparison of special prenorms

`specialPrenormComparison` proves `SpecialPrenormComparisonStatement` by
separating the stable comparison of Labesse (2004), III.4.9 (p. 509), from
the problem of finding a special representative.

## Transport with the same geometric point

Let $t$ carry $p\theta$ to $s\theta$ by right conjugation, and take a special
prenorm pair $(q,a)$ of $p\theta$. Write $x$ for the common transporter of
III.3.3 (p. 501) and $\psi$ for the geometric group isomorphism.
In `specialPrenorm_of_stablyConjugate` the new transporter is $y=x\psi(t)$.
By `phi_endpoint`, transporting $s\theta$ by $y$ gives exactly $q$.
For the cochain $a'$ obtained from the same $y$, group descent gives

$$
b_\sigma=a'_\sigma a_\sigma^{-1}
  = x\psi\bigl(t\sigma(t)^{-1}\bigr)x^{-1}.
$$

Stability of $t$ puts its boundary in the stable subgroup at $p\theta$.
By `I_phi` and `I_conj` this gives $b_\sigma\in I_q$. Since $I_q\le J_q$
by `specialCentre`, $a'_\sigma$ belongs to $J_q$. The translated cochain
has the required continuity and defect, and rationality of $s$ gives the
descent identity by `twistedInnerForm_forall`. The semi-special point is
unchanged. If $c\in I_q$ implements the action of $a_\sigma$ on $I_q$, then
$b_\sigma c$ implements that of $a'_\sigma$. This proves specialness in the
sense of III.4.3 (p. 504).

## Comparison

For given special prenorm pairs, `LPair.stable_iff_equivalent` (III.3.6,
p. 502) identifies stable conjugacy with equivalence of the pairs. In the
reverse direction of `stable_iff_stablyConjugateSpecial`, the pairs witnessing
stable conjugacy of the special points can be different. Each is equivalent
to the corresponding prenorm pair by `LPair.equivalent_of_special` and
`specialCentre` (III.4.4, p. 504). Transitivity gives the desired equivalence.

Consequently `haveEquivalentSpecialPrenorms_iff` follows by unpacking the
existential witnesses in one direction and using transport to take the two
points equal in the other. This works even without separate assumptions of
quasi-semisimplicity. Finally `specialInner` supplies the inner descent part
of `SpecialPrenormConclusion` for any special prenorm pair. Only existence
of a special prenorm with quasi-split stable group is needed for the full
conclusion at one rational point.
