# Smoothness of `λ` at the archimedean places

Module `Langlands.TraceFormula.TwistedDiscrete.HeightTwistSmoothStatement` contains one
`Prop`-valued definition, `CanonicalHeightTwistSmoothStatement`, and no theorem. This file
states the property below and does not prove it.

## Statement

For a number field $F$, an affine group scheme $G$ over $F$ that is locally of finite type and
smooth of relative dimension $d$ (`hsmooth`), and a real linear form
`p : RealCharacterDual F G →ₗ[ℝ] ℝ` on $\mathfrak a_G$, the function
$$y\mapsto\lambda(\iota y)=e^{\,i\,p(H_G(\iota y))}\in\mathbb C$$
on $G(F_\infty)$ is smooth (`ContMDiff … ∞`) for the Library's manifold structure
`InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth`. Here $\lambda$ is
`heightTwist F G p`, $H_G$ is `characterLog F G` and $\iota$ is `ofInfinite F G`
(module `CanonicalSelectionShift`).

## Use

It is the hypothesis `hp` of `selectedSubspace_heightTwist` and
`isSelectedIrreducible_heightTwist_iff`: with it, twisting the right regular representation on
the canonical $L^2$ by $\lambda$ shifts the infinitesimal character by $d\lambda$
(Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed
p. 1206, $\pi_{\mathrm{disc},\nu,\lambda}(c^V)=\pi_{\mathrm{disc},\nu}(c^V)\otimes\lambda$).

## Why it should hold

The group $X^*(G)$ of rational characters is finitely generated ($G$ is of finite type over
$F$), so $\mathfrak a_G$ is finite-dimensional and
$p(H_G(g))=\sum_i a_i\log\|\chi_i(g)\|_{\mathbb A}$ for finitely many characters $\chi_i$ and
real $a_i$. For $g=\iota y$ the finite components are $1$, so
$\log\|\chi_i(\iota y)\|_{\mathbb A}=\sum_{v\mid\infty}\log|\chi_i(y_v)|_v$ for the
archimedean absolute values $|\cdot|_v$ (a power of the usual absolute value). Each $y_v\mapsto\chi_i(y_v)$ is the
evaluation of a regular function that does not vanish, smooth by
`InfiniteAdelicGroupPoints.contMDiff_completionEvaluation`, and $\log|\cdot|_v$ is smooth on
$F_v^\times$; composing with $t\mapsto e^{it}$ gives the claim. The formal proof has to connect
`characterLog` of `ofInfinite y` with these evaluations at the archimedean completions.
