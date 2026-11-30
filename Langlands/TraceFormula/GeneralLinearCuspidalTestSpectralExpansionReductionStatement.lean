import Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionStatement
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityStatement

/-!
# Reduction of the cuspidal-test spectral expansion for `GL_n` to constituent recovery

The proposition `GeneralLinearCuspidalTestSpectralExpansionReductionStatement` says that
Jacquet–Shalika's recovery of cuspidal constituents from Euler polynomials
(`CuspidalEulerConstituentRecoveryStatement`, for number fields in `Type` and presentations in
the factor universe `0`) implies `GeneralLinearCuspidalTestSpectralExpansionStatement`: the
spectral expansion of `tr R(f)` on `L²([GL_n])` over irreducible summands of the cuspidal
subspace, for test functions cuspidal at one finite place, with strong multiplicity one for the
summands. The module contains no proof. See
`GeneralLinearCuspidalTestSpectralExpansionReductionStatement.md`.
-/

namespace Langlands.TraceFormula

/-- **Reduction of the spectral expansion for tests cuspidal at one place.** Cuspidal Euler
constituent recovery (Jacquet–Shalika 1981, II, Theorem 4.4), for number fields `F : Type` and
spectral presentations in the factor universe `0`, implies
`GeneralLinearCuspidalTestSpectralExpansionStatement`. -/
def GeneralLinearCuspidalTestSpectralExpansionReductionStatement : Prop :=
  Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement.{0, 0} →
    GeneralLinearCuspidalTestSpectralExpansionStatement

end Langlands.TraceFormula
