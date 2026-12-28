# A trace-class criterion from a positive coroot gradient

`canonicalTraceClass_of_positiveCorootGradient` concerns a connected
reductive group over a number field with one simple relative root for
the given maximal split torus and generic cocharacter. Fix the smooth
induction data, a minimal Iwasawa decomposition with its maximal
compact subgroup, and an `AdaptedFrame` at infinity. Assume maximal
compactness of the induced subgroups in all the standard Levis,
`InducedFormSmoothStatement`, `HeightSectionAutomorphyStatement`,
and `HasPositiveCorootGradient` at the minimal parabolic. The conclusion
is `CanonicalDiscreteTraceClass` for the group. In particular the
choice of split path and frame is independent of finite level.

## Gradient and normalization

For a standard parabolic $P$ the gradient hypothesis requires flows
with tangents given by the norm-one projections of the frame, a real
linear height functional $\ell$ and a positive scalar $r$. Write $v$
for the image under `corootHeight` of the constant coordinate $r$.
The hypothesis requires $\ell(v)>0$ and `HasSplitHeightGradient` for
$\ell,v$ and those flows. It does not require unit speed.

`HasSplitHeightGradient.smul` replaces $\ell,v$ by $u\ell,uv$ by
precomposing the left split path with $t\mapsto ut$. Differentiation
at zero multiplies both sides of the gradient identity by $u$. The
right flows are unchanged. `DirectionalFlow.mem_normOne` uses the
formula for the character logarithm of a smooth one-parameter subgroup
and the vanishing character differentials in norm-one directions.

With at most one relative simple root, choose $u=1/\sqrt{\ell(v)}$.
The scaled vector has positive coordinate $ur$ and the new pairing
is one. `isNormOneHeightAxis_corootHeight` supplies the axis condition.
`HasSplitHeightGradient.balanced` and `BalancedHeightFlows.radialPart`
then give `HasPositiveCorootGradient.radialPart` for every intercept.

## Application in relative rank one

The minimal parabolic has a singleton set of relative simple roots.
The real image of the generic cocharacter has positive simple root
value and therefore positive full fundamental weight by
`fullWeight_pos_of_simple_pos`. Rescale it so this weight is $ur$.
Linearity of `corootHeight` identifies the resulting ray, with zero
intercept, with the normalized radial path above. The result now
follows from `canonicalTraceClass_of_ellipticRadialPart`.
