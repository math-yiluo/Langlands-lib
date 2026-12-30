# Finite invariant values of special prenorms over compact support

`specialInvariantValues` proves `SpecialInvariantValuesStatement` for the special prenorms of Labesse, *Stable twisted trace formula, elliptic terms* (2004), IV.2. First apply `SpecialSupport.compact_representatives` to the given compact set $\Omega$. The resulting compact set $C$ contains every adelic point $\delta$ admitting such a prenorm and satisfying $z\delta\in\Omega$ for some $z$ in the positive twisted centre. This step uses split regularity and the product formula on fixed characters.

## The invariant value is constant

Write $K=\overline F$ and $B=K\otimes_F\mathbb A_F$. The fppf cover of `SpecialSupport.local_conj` gives a conjugacy between $\phi(\delta)$ and the constant point $q$ in the quasi-split chart. The lemma `affine_conj` takes an affine refinement, uses its ring of global sections and applies faithful flatness to obtain an injective map $B\to A$ on which the conjugacy holds. The map supplies a $K$-algebra structure on $A$. Applying the coefficient-point equivalence for the geometric base change transports the identity to the group over $K$.

For the given regular function $s$, invariance on all commutative $K$-algebras gives equality of the two evaluations over $A$. Injectivity descends this equality to $B$. Naturality on the constant point gives $s(\phi(\delta))=s(q)\otimes 1$, as expressed in `value_eq`.

## Compactness bounds each coordinate

Let $R$ be the ring of continuous adele-valued functions on the original adelic group. Apply the geometric group isomorphism to the universal adelic point over $K\otimes_F R$, then right multiply by the chart origin. This gives `universalImage`. Its specialization at an adelic point $\delta$ is the geometric chart image of $\delta$ by `specialize_image`. In particular, evaluating $s$ on `universalImage` gives a single tensor whose specialization is $s(q)\otimes 1$ whenever the transporter exists. The lemma `finite_constant_values` bounds $s(q)$ by a finite set as $\delta$ ranges over $C$.

