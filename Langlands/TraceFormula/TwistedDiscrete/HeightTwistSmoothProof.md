# Smooth height twists in exponential coordinates

`Langlands.TraceFormula.TwistedDiscrete.canonicalHeightTwistSmooth` proves
[`CanonicalHeightTwistSmoothStatement`](HeightTwistSmoothStatement.md).
Let $F$ be a number field and $G$ an affine group scheme over $F$, locally of
finite type and smooth of relative dimension $d$. Write $\iota$ for `ofInfinite F G`
and $H(y)=H_G(\iota y)$ for the restriction of `characterLog F G` to $G(F_\infty)$.
For every real linear form $p$ on $\operatorname{Hom}(X^*(G),\mathbb R)$, the function
$$
y\longmapsto \exp(i\,p(H(y)))
$$
is smooth for `smoothChartedSpace F G hsmooth`. The proof uses neither connectedness
nor reductivity and imposes no continuity hypothesis on $p$.

## Proof

Choose a closed matrix representation by
`InfinitePlaceGroupPoints.exists_closedMatrixRealization_of_finiteType`.
By `isClosedLinearRealization_matrixRealization_of_smooth`, the archimedean group
with the given atlas has a closed linear realization. Its `rangeEquiv` identifies
it smoothly in both directions with the image $K$ equipped with exponential
charts. Transport $H$ to $K$ along the inverse of this equivalence.
The identity $H(ab)=H(a)+H(b)$ follows from `characterLog_mul`. For each rational
character $\chi$, the coordinate $a\mapsto H(a)(\chi)$ is smooth by
[`contMDiff_infiniteCharacterLog`](../../Global/AdelicNormOneTangentFlow.md)
and `contMDiff_iff_comp_symm`.

The private lemma `contMDiff_linearForm_height` uses these two properties.
Let $L$ be the Lie algebra in the exponential charts of $K$ and put
$f_\chi(Y)=H(\exp Y)(\chi)$. For fixed $Y\in L$, the smooth real function
$c(t)=f_\chi(tY)$ is additive by `expG_add_smul`. As a continuous additive map
it is real linear, so its derivative at zero is $c(1)$. The line derivative of
$f_\chi$ gives the same derivative as $df_\chi(0)[Y]$. Consequently
$$
H(\exp Y)(\chi)=df_\chi(0)[Y].
$$
Since this holds for every $\chi$, equality of additive maps by evaluation gives
linearity of $D\colon Y\mapsto H(\exp Y)$ on $L$. Now at each $a\in K$ the
translated chart gives
$$
p(H(a\exp Y))=p(H(a))+(p\circ D)(Y).
$$
The domain $L$ is finite-dimensional, hence the linear functional $p\circ D$ is
continuous and smooth. `contMDiffAt_iff_expG` gives smoothness at $a$. Transport
back by `contMDiff_iff_comp_symm` and compose with $t\mapsto\exp(ti)$, the
complex value of `Circle.exp t`, to obtain the claimed twist.

## Application to selection

For connected reductive $G$ with witness `hG`, the term

```lean
selectedSubspace_heightTwist F G hG hsmooth p
  (canonicalHeightTwistSmooth F G d hsmooth p)
```

supplies the smoothness argument of
[`selectedSubspace_heightTwist`](CanonicalSelectionShift.md). The remaining
arguments are the infinitesimal character, subgroups `K` and `GV`, the function
`c` and the inclusion `K ≤ normOneSubgroup F G`.

For $G=\mathrm{GL}_2$ over $\mathbb Q$, take
`hG = isConnectedReductive_generalLinear ℚ (Fin 2)`, `hsmooth = hG.smoothDimension_spec`
and `p = dualEval ℚ G (determinantCharacter (Fin 2) (CommRingCat.of ℚ))`.
This parameter detects a nonzero archimedean height. At the real scalar matrix
$eI_2$ with finite component one, `characterNorm_determinantCharacter` and
`adelicHomeomorph_ofInfinite` identify the norm with that of the determinant
idele. By `AdelicGL.determinant_ofInfinite` and `Matrix.GeneralLinearGroup.det_scalar`
this idele is the square of `PositiveRealIdeles.full ℚ (PositiveRealTorus.expUnit 1)`.
`PositiveRealIdeles.absoluteValue_full` gives norm $e$ for the latter idele since
$[\mathbb Q:\mathbb Q]=1$. Thus the determinant height at this point is
$\log(e^2)=2$.
