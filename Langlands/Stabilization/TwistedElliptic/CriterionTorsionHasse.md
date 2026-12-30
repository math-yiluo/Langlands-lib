# Global trivialization of torsion factor sets

`Adelic.TorsionHasseStatement` gives the cochain needed for a torus approach to the central discrepancy in Labesse, *Stable twisted trace formula, elliptic terms* (2004), §IV.2, pp. 513–515. It is a consequence of local Tate theory and `Adelic.latticeHasse`. The lattice conditions are explicit hypotheses.

## Statement

Take a tower of number fields $F\subseteq L\subseteq E$ with $L/F$ and $E/F$ Galois. Write $G=\operatorname{Gal}(E/F)$. Choose places $q(v)\mid w(v)\mid v$ at each finite place, and $i(v)\mid v$ on $E$ at each infinite place. Let $X$ be a finite free integral $G$-lattice satisfying the following conditions.

* At one specified finite place and each finite place with $w(v)/v$ ramified, the decomposition group at $q(v)$ has no nonzero fixed vector.
* At each infinite place with a nonidentity stabilizer element $s$ at $i(v)$, every $s$-fixed vector is $y+sy$ for some $y\in X$.

Suppose $B$ is a $G$-module equipped with an isomorphism $E^\times\otimes X\simeq B$. If $z:G\times G\to B$ is a two-cocycle whose values are killed by a common positive integer and whose arguments factor through $\operatorname{Gal}(L/F)$, there is a function $b:G\to B$ with

$$
b(g)+g b(h)-b(gh)=z(g,h).
$$

## Proof

The infinite decomposition group $D$ has order one or two. `ClassFieldTheory.Global.infiniteLocal_cohomology` gives trivial first cohomology and second cohomology of cardinality $|D|$ for the local multiplicative group. In the order-two case the unique nonzero class generates and has order two. In the trivial case take zero. `Endoscopy.Rigid.isTateClass_of_card_le_two` gives a Tate class in either case. The norm on $X$ is the identity or $1+s$, respectively. Thus `Tate.tensor_two_zero_of_norms` gives `infinite_tensor_two`.

`torsionHasse` transports the cocycle to tensor coefficients. `finite_torsion_two` gives the vanishing of every finite localization, and `infinite_tensor_two` gives that of the remaining localizations. The condition at the specified finite place makes `latticeHasse` applicable. Transporting the resulting zero class back to $B$ and unfolding the description of two-coboundaries gives the required function.
