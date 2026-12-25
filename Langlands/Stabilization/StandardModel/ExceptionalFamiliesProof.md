# Separation and the rank-one exceptional comparison

The theorem `exceptionalFamilies` proves `ExceptionalFamiliesStatement`
from the module `Langlands.Stabilization.StandardModel.ExceptionalFamilies`.
The analytic content is in the hypotheses of the statement: the rank-one
Weyl calculation `RankOneStatement`, the leading-row argument
`PositiveCharacters.BlockVanishing`, the comparison `ClassicalComparison`,
the identities `CriticalBalance.Identities` and the positive character
expansion of the augmented family. The proof combines them by finite-sum
algebra in three private lemmas, `augmented`, `separate` and `construct`.

## Nonzero constants

By `HeckeSystem.SimpleFamily.coefficient`, $\iota(g)$ is the simple weight
of $g$, which `J.positive g` makes positive, so $\iota(g)\ne0$.
`ClassicalComparison.coefficient` identifies $\iota(g)$ with
`arthurCoefficient D`, which is therefore nonzero. The definition of
`arthurCoefficient` has the factor `(Nat.card D.Out)⁻¹`, and `Nat.card` of
an infinite type is $0$. So the outer group of $g$ is finite. The component
group is finite by `ComponentForms.components`. Then
$b=[\operatorname{Out}:\operatorname{Out}_\psi]\,|\mathcal S_\psi|^{-1}$
is positive, since the index is the cardinality of a finite nonempty
quotient, and $c=\iota(g)b/4\ne0$.

## The rank-one coefficient

The second conjunct of `RankOneStatement`, applied to the barred datum
`X.barred` and its `RankOneBlock`, gives the full elliptic set and the
coefficient $-1/4$ at every component. The membership criterion of
`ComponentForms.Identities`, held in `ClassicalComparison.terms`, turns
the full elliptic set into `C.ell = Finset.univ`. With these, the
comparison of `ClassicalComparison` satisfies `CriticalBalance.Weighted`
on `C.ell` with the constant $-c$: the product $\iota(g)\,b\,(-1/4)$ is
$-c$ by ring arithmetic.

## The augmented total

`Identities.ordinary`, with `Away` at $\{g\}$, now gives
$$
 \sum_{G^*\in U}\iota(G^*)\operatorname{tr}R^{G^*}_{\mathrm{disc}}(Y)
 = -c\sum_{x}\varepsilon(x)\bigl(f'(s_\psi x)-f(x)\bigr),\qquad f=Y_g,
$$
with the endoscopic term first as in `ComponentTerms.signedSum`. The
spectral side `Q.spectralWith (correction Q c)` has the pieces of `Q` and
the further piece `correction Q c`, indexed by `Option`. In `augmented`,
`Fintype.sum_option` splits its total into the ordinary total and the
correction, and the two cancel. This is the first conclusion.

## Separation

`separate` takes the presentation of every piece by the indicator sums of
the expansion, the finite evaluated support on each family, an orbit block
for each index and the zero total. For a fixed family $Y$ it restricts all
sums over indices to the finite support, interchanges the finite sum over
indices with the finite sum over pieces, and sums out the indicator of the
piece of each index. This gives $\sum_l c_l\chi_l(Y)=0$ for every $Y$, the
hypothesis of `BlockVanishing`. The orbit block containing an index then
forces its coefficient to vanish. Inserting $c_l=0$ in the presentation
gives zero for every piece. This gives the second conclusion.

At the piece of $g$, $\iota(g)\operatorname{tr}R_{\mathrm{disc}}(Y_g)=0$,
and at the extra piece, $c\cdot\mathrm{signedSum}(Y_g)=0$. Cancelling the
nonzero factors $\iota(g)$ and $c$, and writing each test function as the
member of a family by surjectivity of `J.system.member g`, gives the
vanishing of the discrete trace `T.zeroR` and of the full signed sum on
every test function.

## The two exceptional pairs

`Compared.difference` expresses $T_{\mathrm{zeroS}}-T_{\mathrm{zeroR}}$ as
$b$ times the sum of the Weyl coefficients times signs times the operator
minus endoscopic terms; the rank-one coefficient puts $-1/4$ in every term.
In `construct`, reversing the subtraction writes that sum as
$1/4$ times the signed sum, so $T_{\mathrm{zeroS}}=0$ as well. This gives
the third conclusion. The record `ArthurSummed.ExceptionalPair` is built
from the actual terms `C`, the functions `T.zeroR` and `T.zeroS`, the
constants $b>0$ and $-1/4$, and these vanishing facts, which gives `Arthur`.

For `Mok`, a trivial outer group makes the outer stabilizer the whole
group, so the index is $1$ and $b=|\mathcal S_\psi|^{-1}$. The record
`MokSummed.ExceptionalPair` is built from `C`, the given generic terms,
the given labelling `loc`, the same two functions and the constant
coefficient $-1/4$. Its expansion is the same identity after converting
`Nat.card` to `Fintype.card` and commuting the sign with the coefficient.
The dependent pair of terms and labelling is then equal to `⟨C, loc⟩` by
reflexivity.

The main theorem raises `maxHeartbeats` to the finite value 1000000.
