# Finite order for the finite part of a Hecke L-function

Let \(K\) be a number field in the universe of `Hecke.partialL`, let
\(\chi\) be a Hecke character, let \(V\) be a finite set of finite places,
and take \(k\in\mathbb R\setminus\{0\}\). `Hecke.finiteOrder` proves
`PartialL.FiniteOrder` for `Hecke.partialL χ k hk V`. Thus the meromorphic
function is represented by a quotient of entire functions of finite order,
with the cleared identity at its analytic points. Unitarity of \(\chi\) is
unnecessary.

The proof first establishes `finiteMellin_order`. Use the standard global
additive character and `HeckeFunctionalEquation.localData` to obtain the
local characters, measures, and archimedean presentations. By
`Theta.classSum_order` there are entire functions \(P,Q\) of finite order
with \(Q\ne 0\) on a right half-plane and

\[
 P(s)=w Z(s)\,\mathrm{finiteMellin}(\chi,s)\,Q(s)
\]

there. Here \(w\) is the order of the torsion units and \(Z\) is the
archimedean Gaussian integral. Let \(D\) be `heckeInfiniteDenominator`,
the product of the reciprocal archimedean L-factors. On that half-plane
`integral_mul_infiniteDenominator` gives \(ZD=E\), where \(E\) is
`archimedeanZetaRatio`. Consequently

\[
 (PD)(s)=\mathrm{finiteMellin}(\chi,s)\,(w E Q)(s).
\]

`zetaMultiplier` is \(wE\), a nowhere vanishing product of constants
and powers with affine exponents. The affine power estimates and the
reciprocal Gamma estimates of `OutsideGamma` give finite order of both
new entire functions.

The finite Euler product identifies `finiteMellin χ` with `value χ ∅`
on a common right half-plane. `HasContinuation.partialL` and uniqueness
of meromorphic germs transfer the estimate to `partialL χ k hk ∅`.
Finally `Hecke.finiteOrder_iff` removes the places of \(V\).

This is a derived estimate for the Hecke character case of the outside
factors in Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and
Lemma 3.2. It uses the Gaussian integral evaluation in
`Langlands.Global.Factors.HeckeArchimedeanZeta`.
