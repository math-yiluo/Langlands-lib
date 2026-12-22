import Langlands.TraceFormula.GeometricKernel.RadicalSemisimple
import Langlands.TraceFormula.GeometricKernel.LeviSemisimple
import Langlands.TraceFormula.GeometricKernel.ParabolicLeviReduction

/-! # Proof of quasi-semisimple conjugacy along the rational unipotent radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme TwistedParabolic

/-- Right multiplication of a rational point of a standard twisted parabolic by a rational
point of its unipotent radical changes the quasi-semisimple part only by twisted conjugation by
a rational point of the radical. -/
theorem radicalSemisimpleConjugacy : RadicalSemisimpleConjugacyStatement := by
  intro hJordan F _ _ G _ _ hG T i _ hi ν hν θ _ b _ I J d hd n hn s t hs ht
  exact semisimpleConjugacy_of_levi hG hi hν (roots_subset b.perm I) θ
    (fun d => ((hJordan F G hG θ).1 d).exists)
    (leviSemisimpleConjugacy hJordan hG hi hν b I) hd hn hs ht

end Langlands.TraceFormula.GeometricKernel
