# The integrated representation and the inducing kernel

In `Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel`,
`integrated` applies `TwistedDiscrete.integratedOperator` to the unitary
representation `induced` of `OutsideKernelUnitary`. For a continuous
compactly supported test \(f\) it sends \(x\) to
\[
  \int_G f(g)\,\operatorname{induced}(g)x\,dg.
\]
The integral is taken in the Hilbert space `picture I w dk`. The
construction uses the translation norm identity `hn` and a measure
finite on compact sets. The continuity of the orbits gives the required
strong measurability.

For a continuous covariant section \(\varphi\), `integrated_embed`
computes the ambient \(L^2(K,dk)\) class of this integral. It is the
class of the integral in \(C(K,\mathbb C)\) of
\(g\mapsto f(g)(k\mapsto\varphi(kg))\). Both vector integrands are
continuous with compact support. The inclusion of the picture into
\(L^2\) and the map from \(C(K,\mathbb C)\) to \(L^2\) commute with
integration, and `induced_embed` equates the integrands there. Evaluation
of the continuous representative gives `integrated_section`.

For multiplicative \(w\), left invariant \(dg\), Haar measures on the
Levi and radical, and the Iwasawa integration formula with these
measures and \(dk\), `sectionOperator_section` gives the same formula.
Density and continuity therefore identify the integrated operator
with the compressed kernel in `integrated_eq`.

For `LeftFinite I f`, the trace class result `traceClass` and the
compression identity `sectionOperator_trace` give `integrated_trace`.
When \(w=\delta\chi\), `trace_of_leftFinite` then gives
\[
  \operatorname{tr}(\operatorname{integrated}(f))
     =\int_M \operatorname{descend}(f,\delta)(m)\,\chi(m)\,dm
\]
in `integrated_character`. This last step only uses the factorization
of the weight. The interpretation of \(\delta\) as the square root
of the modulus and \(\chi\) as a unitary character belongs to the
normalized case.
