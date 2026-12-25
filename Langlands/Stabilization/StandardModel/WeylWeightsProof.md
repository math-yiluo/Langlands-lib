# Evaluation of the Weyl averages

The theorem `weylWeights` proves `WeylWeightsStatement` from the module
`Langlands.Stabilization.StandardModel.WeylWeights`. Each of the three
assertions of the statement is a separate lemma. All computations take
place in $\mathbb Q$ after unfolding `weylWeight` and `rootSign`.

## Rank one

`rankOneWeight_eq a` proves `rankOneWeight a = -1/4` for every integer
$a$. The hypothesis $0<a$ of the statement is not used. The Weyl index
type is `Bool`, so the average is one half of a sum of two terms
(`Fintype.sum_bool`).

* For `false` the action is the $1\times1$ identity matrix. Then
  $\det(A_w-I)=0$ and the filter removes the term.
* For `true` the action is $-1$. Then $\det(A_w-I)=-2$
  (`Matrix.det_fin_one`) and $|\det(A_w-I)|=2$. The root set is the
  singleton $\{\alpha\}$ with coordinate $a$. Since
  $-((-1)\cdot\alpha)=\alpha$ lies in it (`Matrix.neg_mulVec`,
  `Finset.filter_singleton`), the filter in `rootSign` keeps one root and
  the sign is $-1$.

The average is $\tfrac12\cdot(-1)\cdot\tfrac12=-\tfrac14$, which `norm_num`
evaluates.

## Torus

The private lemma `diag_det` computes
$\det(\operatorname{diag}(x)-I)=\prod_i(x_i-1)$ (`Matrix.diagonal_sub`,
`Matrix.det_diagonal`). If every $x_i$ is $-1$, the product is $(-2)^q$.
Otherwise some $x_i\ne-1$. An integer unit different from $-1$ is $1$
(`Int.units_eq_one_or`), so that factor and the product vanish.

`torusWeight_eq` substitutes `diag_det` into `weylWeight`. The index type
is `Unit`, so $|W|=1$, and the root set is empty, so `rootSign` is
$(-1)^0=1$. When all signs are $-1$ the determinant $(-2)^q$ is nonzero,
the single term is kept, and $|(-2)^q|=2^q$ (`Int.natAbs_pow`) gives
$1/2^q$. Otherwise the determinant is zero, the filter removes the term
and the weight is zero.

## The unitary component group

`doubleSigns_iff` proves the support identity. For the forward direction,
lift $x$ to a sign vector $s$ (`QuotientGroup.mk_surjective`). Then
`doubleSigns h x i` is the coordinate of $s$ at `Fin.castLE h i`, so the
hypothesis says $s_j=-1$ for every $j$ in `Fin r` with $j<q$. This is the
condition defining `MokComponents.ellSigns q r`, and $x$ is the image of
$s$ in `ell1 q r`. Conversely, if $x$ is the image of some $s$ in
`ellSigns q r`, then for $i$ in `Fin q` the coordinate of $s$ at
`Fin.castLE h i` is $-1$ because $i<q$.

`unitaryWeight_eq` rewrites `unitaryWeight h x` with
`MokComponents.card_case1`, which gives
$|\texttt{Case1}\ q\ r|=2^{r-t}$ for $t=\texttt{tIndex}\ q\ r$, and with
`torusWeight_eq` applied to `doubleSigns h x`. Since $t$ is $0$ for
$r=q$ and $1$ for $r>q$, it satisfies $t\le r$. Hence
$q+r-t=q+(r-t)$ (`Nat.add_sub_assoc`) and $2^{q+r-t}=2^q\,2^{r-t}$.
By `doubleSigns_iff` the condition in the torus formula is membership in
`ell1 q r`. On that set both sides are $2^{-(r-t)}\,2^{-q}$, and off it
both sides are zero.

Finally `weylWeights` assembles the three assertions.
