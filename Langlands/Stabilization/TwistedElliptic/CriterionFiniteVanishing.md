# Finite local vanishing for torsion factor sets

`Adelic.FiniteTorsionTwoStatement` is a local input for the torus approach to the central discrepancy of Labesse, *Stable twisted trace formula, elliptic terms* (2004), Theorem IV.2.2, pp. 513–515. The result is derived here from local Tate theory and scalar descent.

Let $F\subseteq L\subseteq E$ be number fields with $L/F$ and $E/F$ Galois. Fix finite places $q\mid w\mid v$ in this tower, with $q$ on $E$. Let $X$ be a finite free integral lattice for $\operatorname{Gal}(E/F)$, and let $c$ be a two-cocycle with coefficients in $E^\times\otimes X$. Assume that its values are killed by a common nonzero natural number and that both arguments factor through restriction to $L$. If $w/v$ ramifies, assume also that the decomposition group at $q$ has no nonzero fixed vector on $X$.

Then the localization of the class of $c$ in

$$
H^2(\operatorname{Gal}(E_q/F_v), E_q^\times\otimes X)
$$

is zero. Ramification of $q/w$ is unrestricted.

## Proof

`finite_torsion_two` takes a local Tate class for $E_q/F_v$ from `localTateClass`. In the ramified case for $w/v$, zero invariants imply that every invariant is a norm, so `Tate.tensor_two_zero_of_norms` kills the entire local group.

In the unramified case for $w/v$, `Tate.two_zero_of_invariant_forms` reduces the assertion to the contractions by all invariant linear forms on the restricted lattice. Each contracted cocycle still has values killed by the given integer. Compatibility of restriction with the decomposition homomorphism (`CompletionTower.decompositionHom_restrictNormal`) shows that its arguments factor through the group of $L_w/F_v$. Apply `two_zero_in_tower` and `torsion_unramified_two` from `CriterionScalarDescent` to finish.
