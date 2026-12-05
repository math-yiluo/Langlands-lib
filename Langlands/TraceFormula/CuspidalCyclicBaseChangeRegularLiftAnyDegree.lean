import Langlands.TraceFormula.CuspidalCyclicBaseChangeRegularLiftAnyDegreeReduction
import Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparison
import Langlands.BaseChange.RegularNormTraceNonvanishing

/-!
# The global cuspidal cyclic lift of any degree with the regular σ-lift identity

This file proves `CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement` (Arthur–Clozel 1989,
Chapter 1, §6.3; Henniart–Lemaire 2011, II.6.13): the reduction
`cuspidalCyclicBaseChangeRegularLiftAnyDegreeReduction` applied to the spectral comparison
`cuspidalCyclicLiftSpectralComparison` and to the nonvanishing of ordinary traces on regularly
supported norm tests `Langlands.BaseChange.regularNormTraceNonvanishing`. See the paired
Markdown.
-/

universe u uV uW

namespace Langlands.TraceFormula

/-- **The global cuspidal cyclic lift of any degree with the regular σ-lift identity.** Let
`L/K` be a cyclic extension of number fields with generator `σ`, split with cyclic shift action
at every infinite place, with compact adele quotients, and let `S` be a cuspidal operator
realization of `GL_{r+1}` over `K` with unitary central character and a spectral presentation
`D` with irreducible admissible components at every finite place, supercuspidal at two distinct
finite places that split with cyclic shift action. Then `S` has a cuspidal
lift `T` with presentation `P` over `L`: an arithmetic weak base change with the residue-degree
Satake comparison at every finite place outside the exceptional set of `D` all of whose places
above are unramified, components isomorphic to those of `D` at every
place above a finite place that splits with cyclic shift action, and the regular σ-lift
identity `IsRegularSigmaLift` at every finite place with a single place above it. That
identity holds with one nonzero constant and one intertwiner for all Haar measures and all
concordant pairs with σ-regular and regular support whose ordinary test has norm determinants
on its support. The proof applies `cuspidalCyclicBaseChangeRegularLiftAnyDegreeReduction` to
`cuspidalCyclicLiftSpectralComparison` and `Langlands.BaseChange.regularNormTraceNonvanishing`. -/
theorem cuspidalCyclicBaseChangeRegularLiftAnyDegree :
    CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement.{u, uV, uW} :=
  cuspidalCyclicBaseChangeRegularLiftAnyDegreeReduction
    cuspidalCyclicLiftSpectralComparison.{u, uV, uW}
    Langlands.BaseChange.regularNormTraceNonvanishing.{u, u, u}

end Langlands.TraceFormula
