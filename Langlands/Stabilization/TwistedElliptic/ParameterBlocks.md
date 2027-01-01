# Two orbital sums on a single ordinary parameter

The ordinary MW parameter of VII.1.1–2 (Mœglin–Waldspurger, vol. 2) gives a common index for comparing two steps of Labesse (2004), V.2.1 and V.3.1–2. Let $A$ be a frame for the quasi-split chart, $D$ the twisted inner form, and $t\in\mathrm{Stab}(A,D)$. Write $d$ for `N.index` and $\tau(G)$ for `M.ambientTau`.

* `MW.normalizedValue` is the sum of the terms of the rational representatives over $t$, divided by $\tau(G)/d$. Each summand still uses the centralizer and measures at that rational representative.
* `MW.pairValue` sums the terms of the chosen admissible pair system over $t$. `pairValue_eq_block` rewrites it at the label of $Y$ as the block above the special class of $Y$, using an equivalence that leaves the underlying pair unchanged. This uses `PairExpansion.Comparisons` to form that quotient.

## The rational normalization

`normalizedValue_summable` and `trace_eq_normalizedValue` follow from `hasSum_rationalValue` and positivity of the ambient volume and index. Indeed the common factor $\tau(L)=J(L)\tau(G)/d$ restores precisely $J(L)$ times the original rational sum. This calculation requires neither special existence nor a Fourier comparison.

Given `OrbitalSignStatement` and `OrbitalPoissonStatement`, `normalizedValue_eq_characterBlock` identifies the normalized value at a stable representative with the character block of V.2.1. The proof chooses a class map, applies `rationalValue_eq_block` with its multiplicity count, and uses `EllipticMeasures.block_eq` with `ellipticIndex` before cancelling $\tau(G)/d$.

## The special comparison

`normalizedValue_eq_pairValue` additionally assumes `SpecialMeasureStatement` and the comparison of V.3.1 at the specified elliptic special model $Y$ with the averaged function. `PairExpansion.block_eq` computes the sum with the actual pair denominators. If a rational elliptic point has this label, a stable representative has it as well. By `ellipticLabel_eq_specialLabel_iff` the latter has $Y$ as a special prenorm. `SpecialData.index_rational` and `Enlargement.Volume.averaged_eq` identify the resulting quotient with the character block. If the label has no such rational point, the rational fibre is empty. A nonzero special character sum would give a rational preimage by the comparison hypothesis. Thus the **sum** of the pair terms vanishes in this case.
