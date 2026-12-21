# The normalized trace on the zero-height coset

`NormalizedDiscrete.sliceDisc` is the virtual family on the fibre of height zero in the coordinates of `NormalizedSlice`. It uses the same closed selected subspaces and the same twist operators as `piDisc`. For a test $f$ and origin $a$ write $F(g,x)=\delta f(gz(x))$ for `Datum.splitTest`, where $\delta$ is the reciprocal central determinant. The fibre measure $\nu$ is supported on $h(g)=0$ and normalized by adelic Haar and height volume. In the main component use the normalized action on the canonical automorphic space. In a proper class use the induced action and the operator given by transfer followed by the intertwiner at zero.

In each case, with twist operator $U$ and projection $P_W$ onto the selected span, the operator is

$$P_W\left(\int_H F(g,0)\rho(g)\,d\nu(g)\right)U\big|_W.$$

Here $F(g,0)=\delta f(g)$. The integral before composition and compression is `Slice.operator`. The trace combines the components with the regular-class coefficients of `Operators.trace`.

## Fourier inversion

The origin of the identification is Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206. `coefficient_zero_eq_slice` proves that the individual traces in the frequency variable are integrable and

$$I_\nu(c^V,0,f)=\operatorname{tr}(\texttt{sliceDisc}).$$

The subscript on $I$ denotes the infinitesimal character. The theorem has the following hypotheses beyond the data of the operators and finite indexing of the proper classes.

* The adelic test is integrable. `Slice.FourierRegular` asks for integrability of the partial Fourier transform of $F$ on the product and for continuity of $F(g,\cdot)$ at zero for almost all $g$.
* The automorphism preserves the positive split centre. The proper actions are trivial on $z(A)$. For the main action the corresponding triviality follows from `Datum.action_lift`.
* Each frequency family of compressions satisfies `FrequencyEstimate`, and all the fibre compressions are trace class.

`FrequencyEstimate` requires trace class at every frequency and one countable Hilbert basis $b$ with an integrable bound $g$ for the absolute diagonal sum almost everywhere. For a separable block, `TraceNormEstimate.frequency` derives this condition from `TraceNormEstimate` and `TraceNormBoundsStatement`. A basis witnessing trace class at frequency zero is countable by separability. The trace-norm inequality in that basis bounds the absolute diagonal sum by the supplied majorant.

`FrequencyEstimate.diagonal` bounds all finite sums of the integrals of absolute diagonal entries by $\int g$ when each diagonal coefficient is integrable. It moves the finite sum inside the integral, then compares to the full summable diagonal by `operatorTraceBasis`. This proves summability over the basis.

`Slice.integral_compression` changes coordinates using `Slice.integrated_eq`. The integrable partial transform gives integrable vector orbits in frequency, hence integrable diagonal coefficients. By the preceding summability lemma and `inner_summandCompression`, the hypotheses of `ProperLevi.FourierInput.integral_trace` hold. That theorem gives Fourier inversion at zero on each selected span. Finally `coefficient_zero_split` exchanges the finite weighted sum and the integral. These steps allow general tests without a tensor factorization and leave the stated analytic estimates as hypotheses.
