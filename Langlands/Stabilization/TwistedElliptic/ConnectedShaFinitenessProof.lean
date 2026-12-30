import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaSteps
import Langlands.Stabilization.TwistedElliptic.FactoredZExtensionProof
import Langlands.Stabilization.TwistedElliptic.ShaOneHasseEmbeddingProof
import Langlands.Stabilization.TwistedElliptic.SimplyConnectedDerivedHasseFinite
import Langlands.Stabilization.TwistedElliptic.ZExtensionHasseLift

/-! # Finiteness of the localization kernel for a connected reductive group -/

universe u

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme HasseFinite

/-- The Borel–Serre finiteness assertion used in the connected Tamagawa formula. -/
theorem connectedShaFiniteness : ConnectedShaFinitenessStatement.{u} := by
  intro F _ _ G hG
  apply finite_shaOne_of_finite_hasseKernel hG
  obtain ⟨z, A, m, r, hm, hr⟩ := exists_factored_zExtension hG
  let : Finite (NumberFieldHasseKernel F z.H) :=
    finite_of_simplyConnectedDerived z.isZExtension.source_reductive
      z.isZExtension.derived_simplyConnected
  exact Finite.of_surjective _ (surjective_zExtension z hm r hr)

end Langlands.Stabilization.TwistedElliptic
