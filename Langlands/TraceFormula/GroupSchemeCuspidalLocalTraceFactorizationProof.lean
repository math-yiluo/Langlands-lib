import Langlands.TraceFormula.GroupSchemeCuspidalLocalTraceFactorizationStatement
import Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof

/-!
# Proof of the local trace factorization on an irreducible cuspidal summand

`groupSchemeCuspidalLocalTraceFactorization` proves
`GroupSchemeCuspidalLocalTraceFactorizationStatement`. The statement
`GroupSchemeCuspidalIsotypicTraceFactorizationStatement` has the same data and hypotheses and
the same untwisted and twisted trace clauses for the same irreducible admissible local factor
`ρ`, together with two further clauses (a nonzero `G(F_v)`-equivariant map from `ρ` into the
summand `P`, and isotypy of `P` for `ρ`). Its proof `groupSchemeCuspidalIsotypicTraceFactorization`
is applied to the same arguments, and the two further clauses are dropped.
-/

universe u

namespace Langlands.TraceFormula

/-- **Local trace factorization on an irreducible cuspidal summand.** The isotypic
strengthening `groupSchemeCuspidalIsotypicTraceFactorization`, with its realization and isotypy
clauses forgotten, proves `GroupSchemeCuspidalLocalTraceFactorizationStatement`. -/
theorem groupSchemeCuspidalLocalTraceFactorization :
    GroupSchemeCuspidalLocalTraceFactorizationStatement.{u} := by
  intro F _ _ G _ _ hPD hG T i hi _ I _ e hc _ v _ _ _ _ μv _ ν _ S πc P _ hP0 hPinv hPirr
  obtain ⟨V, _, _, ρ, hρ, hirr, -, -, huntw, htw⟩ :=
    groupSchemeCuspidalIsotypicTraceFactorization F G hPD hG T i hi I e hc v μv ν P hP0
      hPinv hPirr
  exact ⟨V, _, _, ρ, hρ, hirr, huntw, htw⟩

end Langlands.TraceFormula
