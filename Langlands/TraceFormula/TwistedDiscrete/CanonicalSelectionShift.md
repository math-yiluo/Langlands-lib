# The shift by `λ ∈ i𝔞*_G` on the canonical `L²`

Module `Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectionShift` defines the unitary
characters $\lambda$ of $G(\mathbb A)$ attached to $i\mathfrak a_G^*$ and specializes the
twist results of `Langlands.TraceFormula.TwistedDiscrete.SelectionCharacterShift` to the right
regular representation on the canonical $L^2$ with the selection of
`Langlands.TraceFormula.TwistedDiscrete.CanonicalSelection`.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed
p. 1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`): an element
$\lambda\in i\mathcal A_{\tilde G}^*$ is extended to a unitary character of
$\tilde G(\mathbb A_F)$ trivial on $G(\mathbb A_F)^1$, and
$\pi_{\mathrm{disc},\nu,\lambda}(c^V)=\pi_{\mathrm{disc},\nu}(c^V)\otimes\lambda$. Twisting by
$\lambda$ moves the infinitesimal character by the differential of $\lambda$ and replaces $c^V$
by $c^V\otimes\lambda$.

## The character

$F$ is a number field and $G$ a group scheme over $F$. The Library's logarithmic map
`characterLog F G : G(𝔸) → RealCharacterDual F G` is the map
$H_G(g)(\chi)=\log\|\chi(g)\|_{\mathbb A}$ into $\mathfrak a_G=\mathrm{Hom}(X^*(G),\mathbb R)$;
its kernel is the norm-one subgroup $G(\mathbb A)^1$ (`normOneSubgroup F G`).

- `heightTwist F G p`, for a real linear form `p : RealCharacterDual F G →ₗ[ℝ] ℝ`, is the
  homomorphism $\lambda(g)=e^{\,i\,p(H_G(g))}$ from $G(\mathbb A)$ to the unit circle
  (`heightTwist_apply`). Thus $p$ is the source's $\lambda$ read as a real form on
  $\mathfrak a_G$; the source's $\lambda\in i\mathcal A_{\tilde G}^*$ are the forms $p$ that
  factor through $\mathcal A_G\to\mathcal A_{\tilde G}$, and the module allows any $p$.
- `heightTwist_eq_one_of_mem_normOneSubgroup`: $\lambda$ is trivial on $G(\mathbb A)^1$.
- `heightTwist_rational`: $\lambda$ is trivial on $G(F)$.
- `heightTwist_eq_one_of_isCompact`: $\lambda$ is trivial on every compact subgroup of
  $G(\mathbb A)$, in particular on a level $K^V$ with compact components.

## The twist on the canonical `L²`

Now $G$ is affine, locally of finite type, connected reductive (`hG`) and smooth of relative
dimension $d$ (`hsmooth`); $R$ is `canonicalL2RightAction F G centralSplitTorusCharacter hG`,
$G(F_\infty)$ carries the Lie group structure `InfiniteAdelicGroupPoints.smoothLieGroup`, and
$\iota$ is `ofInfinite F G : G(F_∞) → G(𝔸)`. For a character $\nu$ of the centre of the
complexified enveloping algebra of the Lie algebra of $G(F_\infty)$, subgroups $K$, $G_V$ of
$G(\mathbb A)$ and $c : G(\mathbb A)\to\mathbb C$:

- `selectedSubspace_heightTwist`: assume that $y\mapsto\lambda(\iota y)$ is smooth on
  $G(F_\infty)$ (hypothesis `hp`) and $K\le G(\mathbb A)^1$. Then the selected subspace of
  $R\otimes\lambda$ (`characterTwist`) for the infinitesimal character
  $\nu\circ(X\mapsto X+d\lambda(X))$ (`centerShift` of `twistDifferential`) and the spherical
  character $g\mapsto\lambda(g)c(g)$ equals `canonicalSelectedSubspace F G hG hsmooth ν K GV c`.
- `isSelectedIrreducible_heightTwist_iff`: under the same hypotheses, a closed subspace $V$ is a
  selected irreducible subspace for $R\otimes\lambda$, $\nu\circ(X\mapsto X+d\lambda(X))$ and
  $\lambda c$ exactly when it is one for $R$, $\nu$ and $c$.

So the selected subspace of $\pi\otimes\lambda$ is the source's
$\pi_{\mathrm{disc},\nu,\lambda}(c^V)$ read on the same Hilbert space: the subspace does not
move, only the labels $(\nu,c)$ do. On the operator side the twist is absorbed into the test
function: `integratedIsometricAction_characterTwist` (module `SelectionNormalization`) gives
$\int f(g)(\rho\otimes\lambda)(g)\,dg=\int\lambda(g)f(g)\rho(g)\,dg$.

The smoothness hypothesis `hp` is the statement `CanonicalHeightTwistSmoothStatement` of module
`HeightTwistSmoothStatement`, which is not proved in the Library.

## Proof

Both theorems are `selectedSubspace_characterTwist_of_contMDiff` and
`isSelectedIrreducible_characterTwist_iff_of_contMDiff` for $\rho=R$, $\iota=$ `ofInfinite`,
$\chi=\lambda$; the hypothesis that $\chi$ is trivial on $K$ comes from $K\le G(\mathbb A)^1$
and `heightTwist_eq_one_of_mem_normOneSubgroup`. The right side is
`canonicalSelectedSubspace` by definition.
