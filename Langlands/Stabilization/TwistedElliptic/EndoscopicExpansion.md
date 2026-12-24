# Summing the endoscopic expansion from averaged matching

`EndoscopicExpansion.Identity` expresses the elliptic equality of Labesse (2004), Theorem V.4.2, p. 529, with summability of every inner sum over stable conorm classes and of the outer series over endoscopic representatives. The orbital terms, split ratio, coefficient and restricted stable trace are the ones defined in `EndoscopicMeasure`.

The proof of V.4.2 uses the equality

$$O^1_\gamma(f^E_0)=c(L,H) O^{\kappa^*}_{\delta^*}(f_0).$$

`AveragedMatching` requires this equality at each representative of a relevant stable class and for every admissible triple linked to that representative. This hypothesis concerns the functions after central averaging. Definition V.4.1 on p. 528 compares orbital integrals at rational elements before averaging. The implication from that comparison to `AveragedMatching` is not part of `of_averaged_matching`.

## Conditional proof

`of_averaged_matching` uses the geometric comparisons in `EndoscopicPartition.Inputs`, the endoscopic automorphism, index and Weyl statements, the split centre statement and `PairExpansionStatement`. It applies V.3.2 to a pair system arranged over the given endoscopic representatives. Dividing the stable orbital values by the positive ratio turns `AveragedMatching` into the agreement hypothesis of `Arrangement.reindex`. This gives a summable family on the disjoint union of the sets of conorm classes, with the same total as the pair sum.

On the fibre at $E$, the family is the stable summand multiplied by $1/(\lambda(E)c(L,H))$. Nonvanishing of the factor gives summability of the unscaled stable series. Summing over each fibre preserves summability. Multiplying its sum by $\tau(L)$ and using positivity of $\tau(H)$ to cancel it in $a(E) ST_e^E(f^E)$ gives the asserted identity. This computation does not divide by the individual component indices to recover convergence from a rescaled series.
