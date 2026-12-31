# Testing continuity by norms of cocharacters

Let \(T\) be a torus over a number field \(F\) and let \(E/F\) be a finite
Galois splitting field inside \(\overline F\). Write \(G=\operatorname{Gal}(E/F)\)
and \(D=X_*(T_E)\). For \(\nu\in D\) write
\[
 N_\nu:\mathbb A_E^\times\longrightarrow T(\mathbb A_F),
 \qquad b\longmapsto N_{E/F}(\nu(b)).
\]
`Adelic.NormTest.continuous_of_norms` shows that a homomorphism \(a\)
from \(T(\mathbb A_F)\) to a commutative topological group is continuous
if every \(a\circ N_\nu\) is continuous. The proof uses the finite-level
tensor description of adelic classes, the transfer identity for invariant
tensors and a Baire category argument.

## Realizing the norm

`normPoint` uses the identification
\(E\otimes_F\mathbb A_F\simeq\mathbb A_E\) followed by
`WeilGm.transferPoint`. The proof of `continuous_normPoint` uses the
continuous-function construction of `NormPoint` at an arbitrary universe
level. The functions \(b\mapsto b\) and \(b\mapsto b^{-1}\) give a unit
in continuous functions on the idèles with values in \(\mathbb A_E\).
The tensor comparison for continuous functions and naturality of transfer
give a point with coefficients in continuous functions valued in
\(\mathbb A_F\). Evaluating this point at \(b\) gives \(N_\nu(b)\), so
every affine coordinate of the map is continuous.

Denote extension to geometric adelic points followed by passage to
`Classes T` by \(\iota\). For lifts \(s(t)\) of \(t\in G\),
`normPoint_class` gives
\[
 \iota(N_\nu(b))=\prod_{t\in G}s(t)\cdot\operatorname{ideleValue}(\nu,b).
\]
This follows by extending the point norm, which gives the product
of conjugates, and applying `classAction_levelClass`.

## Countably many translates

Write \(C_E\) for the idèle class group. We use additive notation on the
tensor product \(V=C_E\otimes_{\mathbb Z}D\), with lifted integer scalars
in Lean. `LevelTensor` identifies the image of the level \(E\) points in
`Classes T` with the image of the injective `tensorValue` map from \(V\).
Every \(\iota(x)\) has a preimage \(v\) there. It is \(G\)-fixed by
equivariance and injectivity, since the absolute Galois group fixes the
extension of \(x\) and surjects onto \(G\).

Choose a normalized cocycle \(c\) for the global fundamental class.
`fundamentalTate` allows `TorusClass.Augmentation.invariant_transfer`
to express \(v\) as
\[
 v=\sum_{t\in G}t w-\sum_{t\in G}
    \operatorname{barTensor}(c,0,t)(y_t)
 \qquad(w\in V,\ y\in D^G).
\]
Here \(D^G\) denotes the set of tuples indexed by \(G\). The second sum
has countably many possible values because \(D\) is finitely generated
over the lifted integers. For a pure tensor \(w=[b]\otimes\nu\),
`tensorValue` sends its norm to \(\iota(N_\nu(b))\), by the class formula
above. `norm_product` extends this to a finite product of such norms for
arbitrary \(w\) by tensor induction.

The kernel of \(\iota\) is countable. Indeed, extension to level \(E\)
is injective and `levelClass_eq_one_iff` puts the extensions of kernel
elements in the image of \(T(E)\). Split coordinates identify \(T(E)\)
with a tensor product of the countable groups \(E^\times\) and \(D\).
Every nonempty fiber of \(\iota\) is a translate of this kernel. Therefore
the preimage \(R\) of the inverses of the classes of the second sums is
countable, and every \(x\) has the form
\[
 x=r\prod_{i=1}^n N_{\nu_i}(b_i),\qquad r\in R.
\]

## Passing to continuity

For each finite tuple of cocharacters and each \(r\in R\), the displayed
product parametrizes points by a finite power of the idèles. These maps
and their composites with \(a\) are continuous. The idèles are locally
compact and second countable by their embedding as units in the adèles.
The countable disjoint union of the parameter spaces is thus
\(\sigma\)-compact, and its map to \(T(\mathbb A_F)\) is surjective.
This torus group is locally compact and Hausdorff, hence Baire.
`continuous_of_comp_of_range_mem_nhds` from `AmbientContinuity` now
gives continuity of \(a\). This argument uses only the topology of the
source and continuity of the composites, so no Hausdorff hypothesis on
the target is needed.
