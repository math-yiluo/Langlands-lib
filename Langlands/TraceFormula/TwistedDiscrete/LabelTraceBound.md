# Summing selected traces over labels

`NormalizedDiscrete.LabelTraceBound labels L V B P hf` describes the absolute bound needed before restricting the radius in `NormalizedDiscrete.atRadius`. It is a sufficient analytic condition for the sum in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206. The set of labels is an input. In the application it should contain one representative of each admissible pair of infinitesimal character and away character, since the latter is only tested on the away subgroup.

Let $T_{j,p}$ be the virtual operator `piDisc` for label $j$ at height frequency $p$. The bound asks for integrability of the trace of each main and proper component at each label and for

$$
 \sum_j \int_A |\operatorname{tr}T_{j,p}|\,dp < \infty.
$$

Here the sum uses `Summable` on the entire label subtype, with no choice of enumeration. The trace includes the proper terms with their regular-class weights. The estimate does not require cancellation among them.

## Reduction to operator estimates

`AbsoluteTraces` requires integrability and summability of absolute integrals for a scalar family. `AbsoluteTraces.weighted` applies the triangle inequality inside the integral and moves each absolute coefficient out of the integral. Closure under finite sums and domination proves summability. `labelTraceBound_of_components` specializes this argument to the virtual trace, retaining componentwise integrability.

For a family of endomorphisms of possibly different Hilbert spaces, `TraceNormEstimate` asks for measurable traces, pointwise trace class, and integrable real majorants $g_j$ with summable integrals. For almost every parameter in each block the majorant must bound `traceNormIn` in every basis indexed by a subset of the space. `TraceNormEstimate.absolute` takes a basis from the witness for trace class. Given `TraceNormBoundsStatement`, the absolute trace is bounded by the sum of absolute diagonal entries, hence by the trace norm and then by $g_j$. Integral comparison proves the scalar estimate. `labelTraceBound_of_traceNorm` applies this to the main and proper compressions and uses the finite sum result. It takes the trace-norm inequalities at the universes of both kinds of spaces.

These reductions are conditional. Establishing the majorants and trace-class and measurability hypotheses for adelic tests requires spectral estimates. The reductions make no assertion of discreteness or multiplicity bounds for the supplied labels.
