# Generation by a torus and root curves

`Langlands.Stabilization.StandardModel.matrixRootSubgroupGeneration` proves
[`MatrixRootSubgroupGenerationStatement`](MatrixRootSubgroupGenerationStatement.md).
For the given connected reductive matrix group $G$ and self-centralizing torus
$S=\operatorname{im}(j)$, a subgroup $H\leq G$ containing $S$ and a polynomial
curve for each root of $G$ equals $G$. The proof uses exponential coordinates
in the classical topology. It requires no closedness assumption on $H$.

## A spanning criterion for generation

`RootSubgroupGeneration.eq_top_of_span` works in a connected linear Lie group
with real Lie algebra $L$. Suppose the vectors $v$ for which $\exp(tv)\in K$
for every real $t$ span $L$ over $\mathbb R$, where $K$ is a subgroup. Extract
a basis $b$ from this spanning set and enumerate it by a finite ordinal.
Every ordered product

$$
P(t)=\exp(t_1 b_1)\cdots\exp(t_d b_d)
$$

lies in $K$. By [coordinates of the second kind](../../Geometry/Manifold/LinearLieGroup/ProductCoordinates.md),
`IsExpLieAlgebra.exists_prodExp_coord` gives a local inverse to the map taking
$t$ to the logarithmic coordinates of $P(t)$ in the basis $b$. On the open
neighborhood of $1$ where the local logarithm is defined in $L$ and its
coordinates lie in the domain of this inverse, `prodExp_coord_eq` expresses
every group element as such a product. Therefore $K$ is open. An open subgroup
is also closed, so connectedness gives $K=G$.

## Exponentiating each weight space

`SemisimpleCentralizerProof.isPolynomiallyDefined_of_algebraic` converts the
Zariski closedness hypothesis to polynomial equations. The same description
holds for $S$ because $S=G\cap Z_{\mathrm{GL}_n}(S)$. Write $\mathfrak g$
for the complex [matrix Lie algebra](../../Group/MatrixGroupLieAlgebra.md) of $G$.
The absence of nontrivial normal unipotent subgroups and connectedness give
[central radical](../../Group/MatrixGroupCentralRadical.md). The Lie algebra
$\mathfrak t$ of $S$ inside $\mathfrak g$ is a Cartan subalgebra by
[`DiagonalTorusLie.isCartanSubalgebra`](../../Group/DiagonalTorusLieAlgebra.md).
Thus [`cartanRootDecomposition`](../../Algebra/HarishChandra/ReductiveCartanRoots.md)
gives a spanning family of ordinary weight spaces. The zero weight space is
$\mathfrak t$, and every nonzero weight that occurs has a one-dimensional
complex weight space.

`RootSubgroupGeneration.exp_mem_of_weight` shows that for every vector $v$
in any one of these weight spaces, $\exp(zv)\in H$ for all $z\in\mathbb C$.
For weight zero this follows from $S\leq H$. For a nonzero weight $\alpha$
and nonzero $v$, use `torusCartanEquiv` to write a Cartan element as $e(f)$
for an additive map $f:X\to\mathbb C$. Choose a nonzero entry $(i,k)$ of
$pvp^{-1}$. In this basis the commutator with $e(f)$ acts on that entry by
$f(w_i)-f(w_k)$, giving

$$
\alpha(e(f))=f(w_i-w_k).
$$

Since $e$ is surjective, $x=w_i-w_k$ is nonzero. By
[`isCurveRoot_of_commutator`](../../Group/DiagonalTorusRoots.md), $x$ is a curve
root of $G$. The hypothesis gives a curve $u$ in $H$ with that same character.

`RootSubgroupGeneration.exists_velocity` uses the
[polynomial curve exponential formula](../Elliptic/DualModel/CurveExponential.md)
$u(z)=\exp(zV)$ for the velocity $V$ of $u$. Injectivity gives $V\ne 0$.
The real parameters show $V\in\mathfrak g$ because $H\leq G$. The conjugation
law for $u$ gives the corresponding law for $V$ by `velocity_conj`, and
`commutator_torusLie_of_conj` gives $[e(f),V]=f(x)V$. Thus $V$ lies in the
same weight space as $v$. This space is a line, so $v=cV$ for some complex
$c$ and $\exp(zv)=u(zc)\in H$.

## From the complex decomposition to the real span

The closed subgroup theorem supplies the real Lie algebra of $G$ with the
same underlying matrices as $\mathfrak g$. Take $K$ to be the preimage of
$H$ under the inclusion of $G$ into the ambient general linear group. Every
vector of every complex weight space belongs to the real spanning set in
the criterion, by restricting the parameter $z$ to real values. The full
complex weight spaces already contain all their complex scalar multiples.
Consequently induction on their sum (`Submodule.iSup_induction`) uses only
zero and addition to put every vector in the real span. The criterion gives
$K=G$, hence $G\leq H$, proving equality.
