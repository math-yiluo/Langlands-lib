# Closure group schemes of subgroups of $\mathrm{GL}_n(\mathbb C)$

The module `Langlands.Stabilization.StandardModel.MatrixClosureScheme` (namespace
`Langlands.Stabilization.StandardModel.MatrixClosure`) attaches to every subgroup
$\Gamma\subseteq\mathrm{GL}_n(\mathbb C)$ (`ComplexGL n`) a closed subgroup scheme of the group
scheme $\mathrm{GL}_n$ over $\operatorname{Spec}\mathbb C$. It is the reduced closed subgroup
scheme whose $\mathbb C$-points are the Zariski closure of $\Gamma$. The module proves the
properties of this scheme that the module
`Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof` uses.

## The ambient group scheme and its points

* `glScheme n` is `GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ)`, the group scheme
  $\mathrm{GL}_n$ over $\operatorname{Spec}\mathbb C$. `base` is $\operatorname{Spec}\mathbb C$
  over itself, so morphisms `base ⟶ X` are the $\mathbb C$-points of `X`.
* `ratMat n` sends a $\mathbb C$-point of `glScheme n` to its matrix. It is the rational
  matrix of the standard representation, `MatrixRepresentation.standard`. `ratMat_eq`
  expresses it by the affine points of $\mathrm{GL}_n$. `ratMat_bijective` shows that it is
  bijective, and `ratMatEquiv` is the resulting group isomorphism.

## The closure scheme

Let $B$ be the coordinate ring of $\mathrm{GL}_n$ (`GeneralLinear.CoordinateRing`).

* `vanishing Γ` is the ideal of the $b\in B$ that vanish at every point of $\Gamma$
  (`RationalPointClosure.vanishingIdeal`).
* `closure Γ` is the subgroup of the matrices at which every element of `vanishing Γ`
  vanishes (`RationalPointClosure.closureSubgroup`), i.e. the Zariski closure of $\Gamma$.
  `mem_closure_iff` unfolds this. `le_closure` gives $\Gamma\subseteq\overline\Gamma$, and
  `closure_mono` shows that the closure is monotone.
* `scheme Γ` is the closed subgroup scheme of $\mathrm{GL}_n$ cut out by `vanishing Γ`,
  namely $\operatorname{Spec}(B/I_\Gamma)$ built by `Corepresented.cutGroupScheme`, and
  `incl Γ` is its inclusion (`Corepresented.cutHom`). `isCutOutBy` records that the ideal cuts
  out the subgroup functor `RationalPointClosure.closureSubgroup`.
* `mem_range_incl_iff`: a $\mathbb C$-point $x$ of $\mathrm{GL}_n$ lies in the image of
  `incl Γ` if and only if `ratMat n x ∈ closure Γ`. So the $\mathbb C$-points of `scheme Γ`
  are the Zariski closure of $\Gamma$.

## Polynomials in the matrix entries

`entryFunction p` is the function on $\mathrm{GL}_n$ given by a polynomial
$p\in\mathbb C[x_{ij}]$ in the matrix entries. By `homEquiv_symm_entryFunction`, its value at
$g$ is $p(g)$. `eval_eq_zero_of_mem_closure` follows: if $p$ vanishes on $\Gamma$, it vanishes
on `closure Γ`. Hence `closure_eq_of_algebraic`: if $G$ is Zariski closed (`Algebraic G`, from
`Langlands.Stabilization.StandardModel.SigmaData`, which asks that every matrix at which all
polynomials vanishing on $G$ vanish lies in $G$), then `closure G = G`.

## Geometric properties

* `isAffine_scheme`, `isAffineHom_scheme`: `scheme Γ` is affine.
* `isReduced_scheme`: it is reduced, since $B/I_\Gamma$ is reduced
  (`RationalPointClosure.isReduced_quotient`).
* `locallyOfFiniteType_scheme`: it is locally of finite type over $\mathbb C$, because it is
  closed in $\mathrm{GL}_n$, which is smooth (`smooth_glScheme`, from
  `GeneralLinear.smoothStatement`).
* `smooth_scheme`: it is smooth, by `RationalPointClosure.smooth_of_grpObj_of_isAlgClosed`
  (a reduced group scheme locally of finite type over an algebraically closed field is
  smooth).
* `isClosedSubgroup_incl`: `incl Γ` is a closed subgroup (`Corepresented.isClosedSubgroup_cutHom`).

## Connectedness

`connectedSpace_scheme`: if $\Gamma$ is connected in the classical topology of
$\mathrm{GL}_n(\mathbb C)$, then `scheme Γ` is connected. The proof works on the spectrum of
$Q=B/I_\Gamma$:

* `connectedSpace_primeSpectrum`: the spectrum of a nontrivial commutative ring whose only
  idempotents are $0$ and $1$ is connected. This uses Mathlib's correspondence between
  idempotents and clopen subsets, `PrimeSpectrum.isIdempotentElemEquivClopens`.
* $Q$ is nontrivial because the identity matrix lies in the closure.
* `continuous_homEquiv_symm`: for each $b\in B$, the function $g\mapsto b(g)$ on
  $\mathrm{GL}_n(\mathbb C)$ is continuous. It is a polynomial in the entries of $g$ and of
  $g^{-1}$.
* If $b$ maps to an idempotent of $Q$, then $b^2-b$ vanishes on $\Gamma$. So $g\mapsto b(g)$
  takes only the values $0$ and $1$ on $\Gamma$, hence is constant on the connected set
  $\Gamma$. Then $b$ minus that constant lies in $I_\Gamma$, so the idempotent is $0$ or $1$.

## Mathematical origin

These are the standard facts that the Zariski closure of an abstract subgroup of an algebraic
group is a closed algebraic subgroup and that, over an algebraically closed field, a reduced
group scheme of finite type is smooth. The construction here is the cut construction of the
Library (`RationalPointClosure`, `Corepresented.cutGroupScheme`) applied to
$\mathrm{GL}_n$ over $\mathbb C$, with the points described by explicit matrices.
