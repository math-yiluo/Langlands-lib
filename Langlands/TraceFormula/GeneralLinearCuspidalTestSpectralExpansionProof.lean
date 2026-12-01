import Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionReduction
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof

/-!
# The spectral expansion on `L²([GL_n])` for tests cuspidal at one place

This module proves `GeneralLinearCuspidalTestSpectralExpansionStatement`: the expansion of
`tr R(f)` on `L²([GL_n])` over irreducible summands of the cuspidal subspace, for test functions
cuspidal at one finite place, with strong multiplicity one for the summands.

The proof applies `generalLinearCuspidalTestSpectralExpansion_of_recovery` to the Euler-polynomial
constituent recovery of Jacquet–Shalika, the third conjunct of `cuspidalSpectralRigidity`. See
`GeneralLinearCuspidalTestSpectralExpansionProof.md`.
-/

namespace Langlands.TraceFormula

/-- **Spectral expansion of `tr R(f)` on `L²([GL_n])` for a test function cuspidal at one
place, with strong multiplicity one.** -/
theorem generalLinearCuspidalTestSpectralExpansion :
    GeneralLinearCuspidalTestSpectralExpansionStatement :=
  generalLinearCuspidalTestSpectralExpansion_of_recovery
    Automorphic.Unramified.cuspidalSpectralRigidity.{0, 0}.2.2

end Langlands.TraceFormula
