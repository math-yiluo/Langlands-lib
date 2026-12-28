# Real adelic derivatives at fixed level

`IsRealSmoothAtLevel hs L f` asks that the real function $f$ have smooth
archimedean slices and be fixed by right translations by the open finite
subgroup $L$. These conditions imply continuity. In fact the complexified
slices are plot-smooth and their assignment is constant on each right
$L$-coset, so `continuous_evaluatePlotSmoothSlices` applies. The lemma
`IsRealSmoothAtLevel.ofReal` obtains `IsAdelicSmoothFunction` for the
complexification. The level is retained by adding a constant, multiplying,
exponentiating and taking finite sums.

For a smooth one-parameter subgroup $c$ with tangent $Y$,
`realFlowDeriv c f` is the derivative of $t\mapsto f(g\,c(t))$ at zero,
where $c(t)$ enters through the infinite adeles. On a slice it is the real
part of `groupDirectionalValue` for $Y$ applied to the complexified slice,
by `hasDerivAt_mul_smoothOneParameter`. This proves smoothness of its
slices. Finite translations commute with the flow and therefore preserve
the same level. Translation of the time variable gives the derivative
at every $s$ by evaluating `realFlowDeriv c f` at $g\,c(s)$, yielding
`HasRightFlowDerivative` as used in compact modular integration. In
particular these results allow repeated differentiation of real height
pairings without changing the level.
