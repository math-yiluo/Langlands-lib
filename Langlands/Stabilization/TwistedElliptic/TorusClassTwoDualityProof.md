# Natural degree-two duality for adelic classes of tori

`torusClassTwoDuality` proves `TorusClassTwoDualityStatement`.
For a torus \(T/F\) the proof constructs the graph of an isomorphism
from degree-two cohomology of geometric adelic classes to
\(\operatorname{Hom}(X_F^*(T),\mathbb Q/\mathbb Z)\).

Over a finite Galois splitting field \(L\) an invariant cocharacter
\(x\) contributes the pair
\[
 \left([a_L\otimes x],\quad
   \chi\longmapsto\frac{\langle\chi_L,x\rangle}{[L:F]}\bmod\mathbb Z\right),
\]
where the fundamental tensor is evaluated and inflated to the absolute
Galois group. `Graph` ranges over all such fields and parameters.
The tower formulas preserve both entries under extension of the
cocharacter and multiplication by the relative degree. Thus two pairs
can be subtracted at a common level.

By `point_zero_iff` either entry vanishes exactly when the other does.
Applied to a difference, this proves uniqueness in both directions.
The finite cocycle lifting argument gives `point_surjective`, and
clearing denominators over larger fields gives `character_surjective`.
Together these results give the additive equivalence `duality`.

For \(f:S\to T\), enlarge the level to split both tori. Postcomposition
with \(f_L\) preserves invariant cocharacters. The lattice pairing
then gives evaluation at the restricted character by associativity.
On the cohomology side, represent the idele class by an idele and
apply `classMap_ideleValue` to the evaluated tensor. These identities
give the claimed naturality on all classes.
