# The rational GL₂ exchange as a difference of coefficients

`RationalGLTwo.data` uses height coordinates \(e\) and a Cartan frame for
the radius. The measured pair of opposite Borels comes from `glTwoFamily`.
`leviHeightAction` supplies the action on heights, and `glTwoCoefficient`
computes the regular classes in the measured diagonal Levi. This specializes
the construction of `MeasuredGLTwo` to the ordinary rational split group.

By `index_eq` every regular pair equals `index`, represented by the exchange
matrix. `factors` gives Weyl order two, determinant zero for the identity
and determinant \(-2\) for the regular class. The relative Weyl factor
\(1/2\) and the inverse absolute determinant \(1/2\) give a weight \(1/4\).
`intertwiner` exhibits the unitary operator on the inducing space as transfer
followed by the standard intertwiner.

Write \(m(\pi)\) for the main coefficient of the regular representation.
Its value on a class of a main isotypic part is given by `mainTerm.coefficient`.
The correction is defined by
\[
 c(\pi)=a_{\rm disc}(\pi)-m(\pi).
\]
`correction_eq` subtracts the main summand in `MeasuredGLTwo.aDisc`.
It gives one quarter of the exchange coefficient.
`correction_support` uses the extension by zero of the multiplicity trace.
The difference is nonzero exactly for a class of an exchange isotypic part
on which this trace is nonzero.

For any selection \(s\) of unitary classes and a norm-one test \(g\) with
standard infinite compact, `traceClass` and `expansion` give trace class
of the selected exchange compression, traceability for every nonzero
correction in \(s\), and the convergent character expansion
\[
 \sum_{\pi\in s} c(\pi)\operatorname{tr}\pi(g)
 =\tfrac14\operatorname{tr}\bigl(\mathrm{exchange}(g)|_s\bigr).
\]
The trace on the right is the trace of the compression. The two sides
use `ordinaryDatum.fibreHaar` for \(e\). The proof scales the isotypic
expansion of the exchange from `MeasuredGLTwo.exchange_traceClass`.
In particular it uses no convergence hypothesis for the main term.
