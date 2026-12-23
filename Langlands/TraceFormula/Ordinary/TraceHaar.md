# Change of norm-one Haar measure in the discrete trace

Take a component `D` with its own norm-one Haar measure `D.dg` and real
height coordinates `e`. The measure `ordinaryDatum.fibreHaar` is fixed by
the adelic Haar measure and the volume in these coordinates. Define
`D.fibreFactor e` by Haar comparison, with the convention

\[
 d n_{\rm fibre} = c\,d g_D, \qquad c=\texttt{D.fibreFactor e}>0.
\]

For any selection of unitary classes and any compactly supported continuous
function on the norm-one group satisfying the translate estimates for
`D.dg`, `estimated_fibre` transfers those estimates to the fibre measure.
`trace_fibre` multiplies the selected trace by exactly \(c\) when passing
from `D.dg` to this measure. The comparison keeps the test and the chosen
representations, including their Hilbert spaces, fixed.

The proof works first for scalar multiples of measures on a group. The
approximating functions and the dimensions of their translate spaces remain
unchanged. Only the constant in the integral error bound is multiplied by
the scalar. On a traceable class the vector integral defining the integrated
operator scales by the same factor. `operatorTrace_smul` gives the scaling
of the character. `TraceFamily.expansion_support` then gives the scaling of
the whole trace by uniqueness of the sum. Restricting to the support allows
`TraceFamily.traceable` to justify every use of trace linearity. Finally
Haar uniqueness supplies the positive factor for the actual height fibre
from `NormalizedHaar`.
