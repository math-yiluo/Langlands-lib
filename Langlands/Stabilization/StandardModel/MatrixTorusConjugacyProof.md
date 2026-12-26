# Conjugacy of maximal tori in Zariski-closed matrix groups

The module `Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof` proves
`MatrixMaximalTorusConjugacyStatement` of
`Langlands.Stabilization.StandardModel.MatrixTorusConjugacy` as the theorem
`Langlands.Stabilization.StandardModel.matrixMaximalTorusConjugacy`. Let $G$ be a
Zariski-closed subgroup of $\mathrm{GL}_n(\mathbb C)$, and let $S$ and $S'$ be maximal matrix
tori of $G$ (`IsMaximalMatrixTorus`). Then there is $g\in G$ with $s\in S$ if and only if
$gsg^{-1}\in S'$, for every $s\in\mathrm{GL}_n(\mathbb C)$.

The proof turns the matrix-level statement into one about maximal tori of a group scheme. It
uses the closure group scheme `scheme G` and its closed immersion `incl G` into
$\mathrm{GL}_n$, from `Langlands.Stabilization.StandardModel.MatrixClosureScheme`, and the
comparison of matrix tori with tori in `Langlands.Stabilization.StandardModel.MatrixTorusScheme`.
Then it applies the Library theorem `Langlands.GroupScheme.maximalTorusPointsConjugacy`, which
gives conjugacy of maximal tori on rational points. The statement also assumes that $G$ is
connected in the classical topology. The proof never uses this hypothesis.

## Auxiliary lemmas

These lemmas are in the namespace `Langlands.Stabilization.StandardModel.MatrixClosure`.

* `hom_ext_of_comp`: two homomorphisms of group schemes $a,b:H_1\to H_2$ are equal if
  $m\circ a=m\circ b$ for a homomorphism $m:H_2\to K$ whose underlying morphism of schemes
  is a monomorphism (in Lean, `a ≫ m = b ≫ m`).
* `mem_pointsSubgroup_incl_iff`: the subgroup `pointsSubgroup (incl Γ)` of the matrices of the
  $\mathbb C$-points of the image of `incl Γ` equals `closure Γ`, the Zariski closure of
  $\Gamma$. This combines `mem_range_incl_iff` with `ratMat_bijective`.
* `isMatrixTorus_closure`: the Zariski closure of a matrix torus $S$ is a matrix torus. By
  `isSplitTorus_scheme`, `scheme S` is a split torus, hence a torus, so
  `isMatrixTorus_pointsSubgroup` applies to `incl S`. Its points subgroup is `closure S`.
* `closure_eq_of_isMaximalMatrixTorus`: a maximal matrix torus $S$ of a Zariski-closed $G$ is
  Zariski closed. Indeed $S\subseteq\overline S\subseteq\overline G=G$ (`closure_mono`,
  `closure_eq_of_algebraic`), and $\overline S$ is a matrix torus. So maximality gives
  $\overline S=S$.
* `range_incl_mono`: if $\Gamma\subseteq\Gamma'$, then the image of `incl Γ` is contained in
  the image of `incl Γ'`. Both images are closed subgroups, `scheme Γ` is reduced and locally
  of finite type over $\mathbb C$, and the containment holds on $\mathbb C$-points by
  `closure_mono`. So `SubgroupFunctor.range_le_of_algClosed_points` applies.
* `pointMap G` is the group homomorphism that sends a $\mathbb C$-point $x$ of `scheme G` to
  the matrix of its image in $\mathrm{GL}_n$ (`pointMap_apply`). If $G$ is Zariski closed, then
  `pointMap_mem` shows that its values lie in $G$, and `exists_pointMap_eq` shows that every
  element of $G$ is such a value.

## Maximal matrix tori give maximal tori

`exists_isMaximalTorus`: let $S$ be a maximal matrix torus of a Zariski-closed $G$. Then there
is a commutative group scheme $T$ with a homomorphism $t:T\to$ `scheme G` such that
`IsMaximalTorus t` holds. In addition, a $\mathbb C$-point $x$ of `scheme G` lies in the image
of $t$ if and only if `pointMap G x ∈ S`.

The proof goes as follows.

1. By `closure_eq_of_isMaximalMatrixTorus`, $\overline S=S$. By `isSplitTorus_scheme`, there
   is an isomorphism $e$ from `scheme S` onto a split torus $T=\mathbb G_m^I$. Since
   $S\subseteq G$, `range_incl_mono` and `SubgroupFunctor.exists_factor_of_range_le` give
   $j_S:$ `scheme S` $\to$ `scheme G` with `incl G` $\circ j_S=$ `incl S`.
2. Put $t=j_S\circ e^{-1}$. Then `incl G` $\circ t=$ `incl S` $\circ e^{-1}$ is a
   monomorphism, so $t$ is a monomorphism. $T$ is a torus (`isSplitTorus_splitTorus`), so
   `IsTorus.isClosedSubgroup_of_mono` makes $t$ a closed subgroup.
3. Maximality: let $i':T'\to$ `scheme G` be a closed subgroup with $T'$ a torus, and let
   $f:T\to T'$ satisfy $i'\circ f=t$. By `isMatrixTorus_pointsSubgroup`, the matrices $U$ of
   the $\mathbb C$-points of the image of `incl G` $\circ i'$ form a matrix torus. Every point
   of $S=\overline S$ comes from `scheme S`, and so through $f$ from $T'$. Hence
   $S\subseteq U$. Moreover $U\subseteq G$ by `pointMap_mem`. Maximality of $S$ gives $U=S$.
   The torus $T'$ is smooth over $\mathbb C$ (`IsTorus.smooth`), hence reduced
   (`Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field`). So
   `SubgroupFunctor.range_le_of_algClosed_points` puts the image of `incl G` $\circ i'$ inside
   the image of `incl S`. Factoring gives $h':T'\to$ `scheme S` with
   `incl S` $\circ h'=$ `incl G` $\circ i'$. Then $e\circ h'$ is inverse to $f$: both
   composites are checked after the monomorphisms `incl G` $\circ t$ and `incl G` $\circ i'$,
   by `hom_ext_of_comp`. So $f$ is an isomorphism.
4. Points: a $\mathbb C$-point $x$ of `scheme G` lies in the image of $t$ exactly when
   the image of $x$ under `incl G` lies in the image of `incl S`. Since `incl G` is a monomorphism, this
   follows from `incl G` $\circ\,t=$ `incl S` $\circ e^{-1}$ and the fact that $e$ is an
   isomorphism. By `mem_range_incl_iff` and $\overline S=S$, the second condition says
   `pointMap G x ∈ S`.

## The main theorem

`matrixMaximalTorusConjugacy`: apply `exists_isMaximalTorus` to $S$ and $S'$. This gives
maximal tori $t$ and $t'$ of `scheme G`. `scheme G` is smooth and affine over $\mathbb C$, so
`maximalTorusPointsConjugacy` gives a $\mathbb C$-point $g$ of `scheme G` such that, for
every $\mathbb C$-point $x$, $x$ lies in the image of $t$ if and only if $gxg^{-1}$ lies in the
image of $t'$. The conjugating matrix is `pointMap G g`, which lies in $G$ by `pointMap_mem`.

* If $s\in G$, write $s=$ `pointMap G x` (`exists_pointMap_eq`). Since `pointMap G` is a
  homomorphism, the points description of $t$ and $t'$ turns the claim into the conjugacy
  statement for $x$.
* If $s\notin G$, then $s\notin S$ because $S\subseteq G$. Also
  $gsg^{-1}\notin S'$: otherwise $s=g^{-1}(gsg^{-1})g\in G$. So both sides of the equivalence
  are false.

## Mathematical origin

The statement is the conjugacy of maximal tori in a connected linear algebraic group over an
algebraically closed field, Borel, *Linear Algebraic Groups*, second enlarged edition (1991),
Corollary 11.3(1), as cited on the statement page `MatrixTorusConjugacy.md`. The same page
cites Conrad, *Reductive group schemes* (2014), Theorem 1.1.19(2), which states conjugacy for
every linear algebraic group over an algebraically closed field. This is why connectedness is
not needed here. The Lean proof does not reprove that theorem. It reduces the matrix-level
statement to the Library theorem `maximalTorusPointsConjugacy`.
