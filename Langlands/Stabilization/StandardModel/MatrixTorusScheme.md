# Matrix tori and split tori in $\mathrm{GL}_n$ over $\mathbb C$

The module `Langlands.Stabilization.StandardModel.MatrixTorusScheme` (namespace
`Langlands.Stabilization.StandardModel.MatrixClosure`) compares the matrix-level tori
`IsMatrixTorus` of `Langlands.Stabilization.StandardModel.MatrixTorusConjugacy` with tori in
the sense of group schemes. It proves two things. The closure group scheme `scheme S` of the
module `Langlands.Stabilization.StandardModel.MatrixClosureScheme` is a split torus when $S$
is a matrix torus (`isSplitTorus_scheme`). Conversely, the $\mathbb C$-points of the image of
any torus in $\mathrm{GL}_n$ form a matrix torus (`isMatrixTorus_pointsSubgroup`).

## Matrix tori are classically connected

`diagUnit d` is the invertible diagonal matrix with diagonal $d\in(\mathbb C^\times)^n$, and
`continuous_diagUnit` shows that it depends continuously on $d$. By the definition of
`IsMatrixTorus`, a matrix torus $S$ with data $(r,p,a)$ is the image of
$(\mathbb C^\times)^r$ under
$t\mapsto p^{-1}\operatorname{diag}\bigl(\prod_k t_k^{a_{ik}}\bigr)_i\,p$. This map is
continuous, and $(\mathbb C^\times)^r$ is connected. Hence `isConnected_of_isMatrixTorus`:
$S$ is connected in the classical topology.

## The closure scheme of a matrix torus is a split torus

* `conjEntryPoly p a b` is the polynomial in the matrix entries whose value at $g$ is the
  $(a,b)$ entry of $pgp^{-1}$ (`eval_conjEntryPoly`). By `eval_eq_zero_of_mem_closure`, if
  $pyp^{-1}$ is diagonal for all $y\in\Gamma$, then $pgp^{-1}$ is diagonal for all $g$ in the
  Zariski closure of $\Gamma$ (`isDiagonalGL_conj_of_mem_closure`).
* `mem_range_diagonalTorus`: a $\mathbb C$-point of $\mathrm{GL}_n$ whose matrix is diagonal
  lies in the image of the diagonal torus `GeneralLinear.diagonalTorus`. It lifts through
  `GeneralLinear.diagonalLocusLift` and `GeneralLinear.locusToDiagonalTorus`.
* `conjDiagonal c` is the diagonal torus followed by the inner automorphism by a
  $\mathbb C$-point $c$. It is a closed subgroup (`isClosedSubgroup_conjDiagonal`). A point $x$
  with $c^{-1}xc$ diagonal lies in its image (`mem_range_conjDiagonal`, using
  `constantPoint_base`).
* `isSplitTorus_scheme`: let $S$ be a matrix torus with data $(r,p,a)$, and let $c$ be the
  point with matrix $p^{-1}$. Every $\mathbb C$-point of `scheme S` has matrix in
  $\overline S$, which is conjugated into the diagonal by $p$. So
  `SubgroupFunctor.range_le_of_algClosed_points` (for a reduced source locally of finite type
  over an algebraically closed field, containment in a closed subgroup is detected on rational
  points) puts the image of `incl S` inside that of `conjDiagonal c`.
  `SubgroupFunctor.exists_factor_of_range_le` factors `incl S` through the split torus by a
  closed immersion. Then `exists_diagonalizableIso_of_isClosedSubgroup_splitTorus` makes
  `scheme S` isomorphic to a diagonalizable group $D(\Lambda)$ with $\Lambda$ finitely
  generated. `scheme S` is smooth and, by `connectedSpace_scheme` and the previous section,
  connected, and both properties pass to $D(\Lambda)$. So `Diagonalizable.free_of_smooth_connected`
  shows that $\Lambda$ is free, and a basis gives `Diagonalizable.splitIso` onto a split
  torus.

## Images of tori are matrix tori

* `pointsSubgroup ρ` is the subgroup of the matrices of the $\mathbb C$-points of the image of
  a homomorphism $\rho:H\to\mathrm{GL}_n$. By `mem_pointsSubgroup`, $g$ lies in it if and only
  if $g$ is the matrix of $\rho(y)$ for a $\mathbb C$-point $y$ of $H$.
* `isMatrixTorus_of_param`: a subgroup $U$ with
  $U=\{g : pgp^{-1}=\operatorname{diag}(\prod_{a\in I}s_a^{w_{ia}})_i,\ s\in(\mathbb C^\times)^I\}$
  for a finite type $I$ is a matrix torus, by reindexing $I$ by $\operatorname{Fin} |I|$.
* `isMatrixTorus_pointsSubgroup_splitTorus`: for $\rho$ from a split torus
  $\mathbb G_m^I$, `GeneralLinear.CocharacterDiagonal.exists_diagonalizingMatrix` gives
  $B\in\mathrm{GL}_n(\mathbb C)$ and weights $w$ with
  $B^{-1}\rho(s)B=\operatorname{diag}(\prod_a s_a^{w_{ia}})_i$ for all
  $s\in(\mathbb C^\times)^I$. The $\mathbb C$-points of $\mathbb G_m^I$ are exactly
  $(\mathbb C^\times)^I$ (`splitTorus.algebraPointsEquiv`), so `isMatrixTorus_of_param`
  applies with $p=B^{-1}$. This argument follows the proof of `FlagCore.exists_torusDiagonal`.
* `isMatrixTorus_pointsSubgroup`: for any torus $H$ over $\mathbb C$, `torusFiniteGaloisSplitting`
  and `IsTorus.isSplitTorus_of_finiteGaloisSplitting` make $H$ split. Precomposing $\rho$
  with the splitting isomorphism does not change `pointsSubgroup ρ`.

## Mathematical origin

These are the standard facts that a torus over an algebraically closed field is split and
diagonalizable in every representation, and that a closed connected smooth subgroup of a
split torus is a split torus, as treated in the theory of diagonalizable groups and tori in
Borel, *Linear Algebraic Groups*, second enlarged edition (1991). The Lean proofs combine the
Library results named above.
