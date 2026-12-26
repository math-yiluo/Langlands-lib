# Evaluation of the exceptional Weyl fibre

`rankOne` proves `RankOneStatement`. This is the signed coefficient
computed by Arthur, *The Endoscopic Classification of Representations*,
§4.5, pp. 207–209, (4.5.11)–(4.5.13) and the calculation on p. 209,
and by Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, arXiv:1206.0882v5, §5.7, pp. 134–135, (5.7.12)–(5.7.15).

## The Weyl fibre over one component

Fix a `RankOneBlock` presentation `M` of a matrix group $G$, an element
$g\in G$, and, by `RankOneBlock.signs`, an element $s$ of the component
of $g$ that commutes with the image of $\mathrm{SL}_2$.

`RankOneBlock.fibre` is a `WeylFibre` over that component, indexed by
`Bool`. Its based torus is `RankOneBlock.base` (module `RankOneRoots`):
the image of the diagonal torus, with chart `RankOneBlock.chart` of rank
one and the single positive root of coordinate $3-e$. Its
representatives are `RankOneBlock.normalizerRep s`: $s$ for `false` and
$s$ times the image of the reflection, with rows $(0,-1),(1,0)$, for
`true` (module `RankOneNormalizer`). These lie in the component and
normalize the torus (`normalizerRep_mem`). Every normalizing element of
the component lies in exactly one of the two torus cosets
(`normalizerRep_complete`). The action on the character lattice
$\mathbf Z$ is $1$ for `false` and $-1$ for `true`.

The compatibility of the action with conjugation is checked directly.
Since $s$ commutes with each $M(\operatorname{diag}(t))$, it commutes
with the torus. For `false`, an equation $s\,z'=z\,s$ between torus
elements therefore gives $z=z'$, and the characters agree. For `true`,
the reflection inverts the torus (`reflect_inv`), so
$s\,r\,z'=z\,s\,r$ gives $z=z'^{-1}$. The character with exponent
$-\alpha$ at $z'^{-1}$ equals the character with exponent $\alpha$ at
$z'$.

The torus has rank one and one positive root, and $\#\mathrm{Bool}=2$.
For the $1\times1$ matrices, $\det(1-1)=0$ and $\det(-1-1)=-2$. So the
reflection is the unique regular element and $|\det(w-1)|=2$. It sends
the positive root $a$ to $-a$, so exactly one positive root changes
sign and `rootSign` gives $(-1)^1=-1$. These root-sign and determinant
values hold for every coordinate $a$ of the positive root.

The average is unfolded from the definition of `weylWeight`. Only the
reflection contributes to the regular sum:
$$
 \frac{1}{2}\cdot(-1)\cdot\frac{1}{2}=-\frac14 .
$$
Thus `rankOneWeight a = -1/4` for every integer $a$, as in `rankOneWeight_eq`
of [WeylWeightsProof](WeylWeightsProof.md). In particular this
holds for $a=3-e$ with $e=1$ or $e=2$, the simply connected and adjoint
lattices. By definition `iWeight` of the fibre is
`rankOneWeight (3 - M.e)`, so it equals $-1/4$ (`RankOneBlock.value`).
This first part does not use `SigmaStatement`.

## Coefficients of the barred centralizer

Let `h : SigmaStatement`, a parameter image `ψ`, a `Barred` realization
`B` of its centralizer and a `RankOneBlock` presentation of `B.group` be
given. The single-component law (`SigmaComponent`) of the constants
`h.constants` is in Arthur, §4.1, pp. 167–169, Proposition 4.1.1 and
(4.1.11), and Mok, §5.1, pp. 100–101, Proposition 5.1.1. Take the
representative `Quotient.out x` of a component `x` and the elliptic
representatives `B.ellReps h.1 x`. The law says that the Weyl average of
every Weyl fibre over the component equals `B.ePsi h.1 h.constants x`.

* With the explicit fibre of the first part, this gives
  `B.ePsi h.1 h.constants x = -1/4`.
* With the fibre `B.weyl h.1 x` chosen in the definition of `Barred.iPsi`,
  it gives `B.iPsi h.1 x = -1/4` after casting from ℚ to ℝ.
* `B.ePsi` is the sum `eWeight` over `B.ellReps h.1 x`. That sum is
  $-1/4\neq0$, so the set is nonempty. By `ellReps_spec`, any member is
  an elliptic element of `B.component x`.

For $y$ in the parameter component group, apply the last point to
$x = $ `ψ.barredEquiv B y`. This shows $y\in$ `ψ.ellipticSet B`, so the
elliptic set is all of `Set.univ`.
