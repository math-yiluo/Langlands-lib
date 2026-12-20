# The standard global intertwiner at zero

For two `InducingParabolic` presentations $X,Y$ write $P_X,P_Y$ for
their parabolics. The order of arguments in `X.IsStandardAtZero Y T`
is **source first**, so $T=M_{P_Y|P_X}(0)$. In the proper term take
$P_X=u.P$ and $P_Y=P$. The element $u$ has already acted in forming
the source space. The change of parabolic uses rational representative
$1$ and the identity on $M$.

`Compatible` requires the two maps from the Levi into $G$ to coincide.
It also requires that restriction to $M$ followed by pullback along the
target projection preserve Lebesgue measure in the two real charts. This
matches the parameter measures while the Iwasawa normalization in each
presentation fixes the two Levi Haar measures relative to the same ambient
Haar measure. The Hilbert norms are those of `InducingParabolic.Space`.

`Expansion` specializes `IsRegularIntertwiningExpansion` to this pair.
For the normalized source form $v$ it gives a finite family of target
square-integrable inducing forms $ψ_j$ and coefficients $c_j$ meromorphic in
linear coordinates with a common domain of holomorphy containing the
imaginary axis. Their sum $\sum_j c_j(λ)ψ_j$ agrees pointwise on a sufficiently
regular chamber with the standard global `intertwiningOperator`. The latter
uses the rational subgroup of the intersection in the target radical and
measure of rational covolume one on that radical. Source invariance along
the common radical explains the rational quotient convention. There are no
local normalizing factors. At zero one evaluates the coefficients, without
requiring the defining integral to converge there.

`StandardAtZeroStatement` asserts that for every compatible pair

* each inducing form has such an expansion, including for noncuspidal
  discrete data,
* there is a surjective complex linear isometry $T$ of the completions
  agreeing in the weighted restriction space with every such expansion at
  zero, and every bounded complex linear map with this agreement equals $T$,
* the inverse has the reversed agreement and equals the Hilbert adjoint,
* for a further compatible change from $Y$ to $Z$ by a bounded map $S$
  with this agreement, $ST$ has the agreement for the direct change from
  $X$ to $Z$. Thus uniqueness identifies it with the direct operator for
  compatible $X,Z$.

This is a statement. It does not assert norm holomorphy on the completion,
construct the actions, or assert their intertwining. It concerns normalized
inducing functions before a common character twist.

## Sources and scope

The direction of the map and zero parameter are those of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1205 (PDF pp. 643–644),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
Their *Spectral Decomposition and Eisenstein Series*, VI.2.1(i), p. 260,
`moeglin-waldspurger-1995-spectral-decomposition`, file
`9.4.2_pp_259_272_Spectral_decomposition.pdf`, PDF p. 2, SHA-256
`aeed96df43d7724c109e2bd8a977c3f85798c5a10ba5903d860c4e0703206c1c`,
gives meromorphic continuation and holomorphy on the unitary axis for
standard Levi data. Arthur, *An introduction to the trace formula*, §7,
(7.2), (7.4) and Theorem 7.2(a), pp. 34–35 (PDF pp. 46–47),
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`,
gives the product law and unitary extension for standard parabolics over
$\mathbb Q$. The formulation for independently presented parabolics over a
number field derives from the scope of the Library's
`IntertwiningSquareIntegrableExpansionStatement`,
`ImaginaryIntertwiningExistenceStatement` and the composition and Gram
comparisons in `AdelicImaginaryIntertwiningProperties`. It keeps their
common compact and the measure hypotheses. The identity representative
uses equality of Levi embeddings in place of a standard position hypothesis.
