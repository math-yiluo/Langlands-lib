import Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationReductionStatement
import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationReduction

/-!
# Restricted tensor product trace factorization from its three local inputs: proof

This module proves `GroupSchemeL2RestrictedTraceFactorizationReductionStatement`
(`groupSchemeL2RestrictedTraceFactorizationReduction`): the restricted tensor product trace
factorization on an irreducible summand `P` of `L²([G])` follows from the occurrence statements
at the finite places (`FinitePlaceFactorOccurrenceStatement`) and at `∞`
(`InfiniteFactorOccurrenceStatement`) and from the commutativity of the Hecke corners of an
integral family at almost all places (`Hecke.IntegralFamilyCornerCommutativityStatement`). It is
the part of `groupSchemeL2ExactRestrictedTraceFactorizationReduction` without the normalization
of the Haar measures outside the exceptional set and the volume identity for the constant.
-/

namespace Langlands.TraceFormula

/-- **Restricted tensor product trace factorization from its three local inputs.** -/
theorem groupSchemeL2RestrictedTraceFactorizationReduction :
    GroupSchemeL2RestrictedTraceFactorizationReductionStatement := by
  intro hA hB hC F _ _ G _ _ hG _ U hU hUint hii μp _ hμ μinf _ R Rloc P _ hP
  obtain ⟨V, hV1, hV2, ρ, hρ, H, hH1, hH2, hH3, σ, hσnorm, hσmeas, Ebad, h1, h2, h3, h4, h5, h6,
      h7, h8, h9, c, hc, -, -, htr⟩ :=
    groupSchemeL2ExactRestrictedTraceFactorizationReduction hA hB hC F G hG U hU hUint hii μp hμ
      μinf P hP
  exact ⟨V, hV1, hV2, ρ, hρ, H, hH1, hH2, hH3, σ, hσnorm, hσmeas, Ebad, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, c, hc, htr⟩

end Langlands.TraceFormula
