# Conjugacy of maximal tori in connected matrix groups

The module `Langlands.Stabilization.StandardModel.MatrixTorusConjugacy` defines tori and maximal tori of subgroups of $\mathrm{GL}_n(\mathbb C)$ (`ComplexGL n`) in matrix terms and states that maximal tori of a connected linear algebraic group over $\mathbb C$ are conjugate.

## Definitions

* `IsMatrixTorus S`: there are $r\in\mathbb N$, a matrix $p\in\mathrm{GL}_n(\mathbb C)$ and integers $a_{ik}$ ($1\le i\le n$, $1\le k\le r$) such that
  $$S=\Bigl\{g : pgp^{-1}=\mathrm{diag}\Bigl(\prod_k t_k^{a_{1k}},\dots,\prod_k t_k^{a_{nk}}\Bigr)\text{ for some }t\in(\mathbb C^\times)^r\Bigr\}.$$
  So $S$ is the image of the algebraic homomorphism $(\mathbb C^\times)^r\to\mathrm{GL}_n(\mathbb C)$, $t\mapsto p^{-1}\,\mathrm{diag}(\chi_1(t),\dots,\chi_n(t))\,p$, whose diagonal entries are the characters $\chi_i(t)=\prod_k t_k^{a_{ik}}$.
* `IsMaximalMatrixTorus G S`: `IsMatrixTorus S`, $S\subseteq G$, and every subgroup $U$ with `IsMatrixTorus U` and $S\subseteq U\subseteq G$ equals $S$.

These subgroups are exactly the tori of $\mathrm{GL}_n(\mathbb C)$, i.e. its Zariski-closed, connected, diagonalizable subgroups. The image of a torus under a morphism of algebraic groups is a torus. Conversely, a torus $S\cong\mathbb G_m^r$ is simultaneously diagonalizable, and after conjugating it into the diagonal each diagonal entry is a character of $\mathbb G_m^r$, i.e. a monomial $\prod_k t_k^{a_{ik}}$. So `IsMaximalMatrixTorus G S` says that $S$ is a maximal torus of $G$ in the usual sense.

## Statement

`MatrixMaximalTorusConjugacyStatement`: let $G\subseteq\mathrm{GL}_n(\mathbb C)$ be a subgroup that is Zariski closed (`Algebraic G`, from `Langlands.Stabilization.StandardModel.SigmaData`) and connected in the classical topology of $\mathrm{GL}_n(\mathbb C)$. If $S$ and $S'$ are maximal tori of $G$ in the above sense, there is a $g\in G$ with $gSg^{-1}=S'$, written as: $s\in S$ if and only if $gsg^{-1}\in S'$.

## Mathematical origin

* A Zariski-closed subgroup of $\mathrm{GL}_n(\mathbb C)$ that is connected in the classical topology is connected in the Zariski topology, because the Zariski topology is coarser. So $G$ is a connected linear algebraic group over $\mathbb C$. (The two notions of connectedness in fact agree: Borel, *Lie Groups and Linear Algebraic Groups, I. Complex and Real Groups*, §3.5.)
* In a connected affine algebraic group over an algebraically closed field all maximal tori are conjugate: Borel, *Linear Algebraic Groups*, second enlarged edition (1991), Corollary 11.3(1), p. 148; Conrad, *Reductive group schemes* (2014), Theorem 1.1.19(2), p. 14 (stated for every linear algebraic group over an algebraically closed field).

The module states the theorem and does not prove it.
