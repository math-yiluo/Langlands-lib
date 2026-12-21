# Fourier separation of the normalized coefficient

`Langlands.Stabilization.Spectral.sliceSeparation` proves `SliceSeparationStatement` under the two analytic implications `SliceTraceClassStatement` and `TraceNormBoundsStatement`, with the Fourier regularity and joint trace norm estimates in the statement.

Fix a label $s$ and a test $f_t$. Write $W$ for the closed span of `Label.parts` in the normalized canonical action, $X_t$ for `Slice.operator`, $U$ for `B.U`, and $R_t(p)$ for `ProperTerms.remainder` of `selected` evaluated on `B.test` at frequency $p$. The theorem gives integrability of the individual frequency traces, trace class of the compression of $X_t U$ to $W$, and the equality

$$
  \operatorname{coefficient}_s(f_t,0)
  = \operatorname{tr}\bigl(P_W X_t U|_W\bigr) + \int_A R_t(p)\,dp .
$$

Here $P_W$ denotes orthogonal projection. The proof specializes `ProperLevi.discreteTermSeparation_fourier` to `NormalizedDiscrete` as follows.

1. Apply `TraceNormEstimate.absolute` to each family of blocks to obtain integrability of all component traces at the given label. For the slice measure, retain the selected proper actions and operators, using `Slice.orbit` to supply measurability. The fixed-height lifts act trivially by hypothesis on each proper space and by `Datum.action_lift` on the normalized canonical space.
2. The canonical quotient is second countable with its Borel structure and has finite measure. Thus its $L^2$ space is separable. The same property is assumed on the induced source spaces. Choose a countable Hilbert basis in each closed selected span, using a single basis per Levi for all its classes.
3. By `Slice.integrated_eq`, each compressed frequency operator is the height-twisted operator in the split coordinates, composed with the same twist and compressed to the same span. Specialize the joint trace norm estimate to the given label and the chosen basis. `SliceTraceClassStatement` now gives `FourierInput` for all these operators.
4. Apply `discreteTermSeparation_fourier`. For the top term the relative height space $\mathfrak a_G/\mathfrak a_G$ is zero. The auxiliary top datum uses zero coordinates for this calculation. Its rational subgroup is $G(F)$, so `regularClass_top` gives one class and `coefficient_of_top` gives weight one. The normalized test already contains the reciprocal central determinant.
5. Termwise equality of the proper compressions identifies `remainderAt` with the original selected `ProperTerms.remainder` at each frequency. This comparison preserves the coefficient of each regular class in the finite sum. `ProperTerms.integral_remainderAt` then identifies the proper term on the zero fibre with that frequency integral. The equality `trace_piDisc` and the disappearance of the phase at zero identify the whole integral with `coefficient` at zero.
