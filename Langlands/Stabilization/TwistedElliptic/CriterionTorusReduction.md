# Reduction of the Langlands criterion to simultaneous torus choice

`langlandsCriterion_of_torusChoice` deduces `LanglandsCriterionStatement` from `TorusChoiceStatement`. This is a sufficient geometric condition for the central discrepancy step in Labesse, *Stable twisted trace formula, elliptic terms* (2004), Theorem IV.2.2, pp. 513–515. The module proves the implication and leaves the existence of the torus as a hypothesis.

## The geometric statement

Let $G$ be simply connected semisimple over a number field $F$. For any finite Galois subextensions $L,D$ of $\overline F/F$, `TorusChoiceStatement` asks for a finite Galois subextension $E$ containing both and a maximal torus $T\to G$ over $F$ split by $E$. Its cocharacter lattice $X$ over $E$ must satisfy `LocalLatticeConditions`.

Choose places $q(v)\mid w(v)\mid v$ for $E/L/F$ at every finite place of $F$, and $i(v)\mid v$ on $E$ at every infinite place. The condition requires the existence of these choices and of a finite place $v_0$ such that

* at $v_0$ and each $v$ where $w(v)/v$ ramifies, the only vector of $X$ fixed by the image of $\operatorname{Gal}(E_{q(v)}/F_v)$ is zero,
* for every nonidentity element $s$ of an infinite stabilizer at $i(v)$, each $s$-fixed vector of $X$ is $y+sy$ for some $y\in X$.

The two fields have distinct roles. The first controls the arguments of a factor set. The second allows all geometric centre points to be defined over the chosen splitting field. It does not enlarge the set of places at which vanishing of decomposition invariants is required.

## Reduction

`Adelic.solves_torus` applies `Adelic.torsionHasse` using `TorusPointsTensorGalois.tensorPointIso` to identify the tensor of field units and the finite free cocharacter lattice with the additive version of $T(E)$. This gives `Adelic.SolvesFactorSets` on the actual points.

`Adelic.realization_of_torusChoice` first obtains $L$ from `central_arguments`, and $D$ and a uniform exponent from `central_level`. After choosing $T,E$, the central values lie in the image of $T(E)\to G(\overline F)$. The map is injective by the closed immersion of the torus and injectivity of field extension on affine points. Its equivariance follows by restriction of the Galois action. Now `central_cocycle` supplies the cocycle identity and `realize_on_module` gives the required locally constant geometric cochain. This proves `CentralDefectRealizationStatement` under the torus hypothesis. Combining it with `innerImageCovers` in `langlandsCriterion_of_realization` gives the stated reduction.
