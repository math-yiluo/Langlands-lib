import Langlands.TraceFormula.TwistedDiscrete.TraceStatement
import Langlands.TraceFormula.TwistedDiscrete.TransportProof
import Langlands.TraceFormula.TwistedDiscrete.IsotypicDecompositionProof
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # Finite-rank tests on the twisted discrete part

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed pp. 1203–1206. If an operator `X` in the bicommutant of a norm-preserving
representation `ρ` has finite rank on the closed discrete part, then the twisted compression
of `X U` to the discrete part is trace class, and `X` is nonzero on at most `rank` isotypic
parts. The proof reduces to the transport of the discrete part under the twist
(`TransportStatement`) and to the isotypic decomposition (`IsotypicDecompositionStatement`),
both proved in the Library.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.Analysis.OperatorIdeals

universe uG uH

/-- A bounded endomorphism of a Hilbert space with finite-dimensional range is trace class:
it factors through its range, which is finite-dimensional. -/
private theorem isTraceClass_of_finiteDimensional_range_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E)
    (hT : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) : IsTraceClass T := by
  let _ : CompleteSpace (LinearMap.range T.toLinearMap) := FiniteDimensional.complete ℂ _
  change IsTraceClass ((LinearMap.range T.toLinearMap).subtypeL.comp T.rangeRestrict)
  exact (operatorTrace_finite_compression (LinearMap.range T.toLinearMap).subtypeL
    T.rangeRestrict).1

/-- **Finite-rank tests, from transport and the isotypic decomposition.** The transport of
the discrete part under a twist and the isotypic decomposition of the discrete part imply
`FiniteRankStatement`. -/
theorem finiteRankStatement_of_transport_of_isotypicDecomposition
    (hT : TransportStatement.{uG, uH}) (hI : IsotypicDecompositionStatement.{uG, uH}) :
    FiniteRankStatement.{uG, uH} := by
  classical
  intro G _ H _ _ _ ρ hρ θ ω U hU X hX hfin
  -- The twist maps the discrete part into itself.
  have hUD : ∀ x : discretePart ρ, U x ∈ discretePart ρ := by
    intro x
    have h : U x ∈ twistImage U (discretePart ρ) := Submodule.mem_map_of_mem x.2
    rwa [(hT ρ hρ θ ω U hU).2.1] at h
  -- Trace class: the compression factors through the projection of the finite range.
  have htc : IsTraceClass (summandCompression (discretePart ρ)
      (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) := by
    apply isTraceClass_of_finiteDimensional_range_aux
    have hle : LinearMap.range (summandCompression (discretePart ρ)
        (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)).toLinearMap ≤
        (LinearMap.range (X ∘L (discretePart ρ).subtypeL).toLinearMap).map
          ((discretePart ρ).orthogonalProjectionOnto).toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact ⟨X (U x), ⟨⟨U x, hUD x⟩, rfl⟩, rfl⟩
    exact Submodule.finiteDimensional_of_le hle
  -- The isotypic decomposition.
  obtain ⟨hI1, hI2, -, hI4⟩ := hI ρ hρ
  have hXE : ∀ E : isotypicParts ρ hρ, ∀ y ∈ (E.1 : Submodule ℂ H),
      X y ∈ (E.1 : Submodule ℂ H) := by
    rintro ⟨E, V, hV, rfl⟩ y hy
    exact hI4 X hX _ (Submodule.isClosed_topologicalClosure _) (hI1 V hV).2.2 y hy
  have hED : ∀ E : isotypicParts ρ hρ, (E.1 : Submodule ℂ H) ≤ discretePart ρ := by
    rintro ⟨E, V, hV, rfl⟩
    exact (hI1 V hV).2.1
  have hortho : ∀ E F : isotypicParts ρ hρ, E ≠ F → (E.1 : Submodule ℂ H).IsOrtho F.1 := by
    rintro ⟨E, V, hV, rfl⟩ ⟨F, W, hW, rfl⟩ hne
    exact (hI2 V W hV hW).2 fun h => hne (Subtype.ext h)
  -- One nonzero image vector for each isotypic part on which `X` does not vanish.
  set S := {E : isotypicParts ρ hρ | ∃ x ∈ (E.1 : Submodule ℂ H), X x ≠ 0} with hS
  have hchoose : ∀ E : S, ∃ x ∈ (E.1.1 : Submodule ℂ H), X x ≠ 0 := fun E => E.2
  choose x hxE hxX using hchoose
  let v : S → LinearMap.range (X ∘L (discretePart ρ).subtypeL).toLinearMap :=
    fun E => ⟨X (x E), ⟨⟨x E, hED E.1 (hxE E)⟩, rfl⟩⟩
  -- These vectors are nonzero and pairwise orthogonal, hence linearly independent.
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp
      (LinearMap.range (X ∘L (discretePart ρ).subtypeL).toLinearMap).subtype
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro E
      exact hxX E
    · intro E F hne
      exact Submodule.isOrtho_iff_inner_eq.mp
        (hortho E.1 F.1 fun h => hne (Subtype.ext h)) _ (hXE E.1 _ (hxE E)) _
        (hXE F.1 _ (hxE F))
  have := hfin
  have hfinS : Finite S := hv.finite_of_isNoetherian
  refine ⟨htc, Set.toFinite S, ?_⟩
  have := Fintype.ofFinite S
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hv.fintype_card_le_finrank

/-- **Finite-rank tests on the twisted discrete part.** `FiniteRankStatement` holds: it
follows from `transportStatement` and `isotypicDecomposition`. -/
theorem finiteRankStatement : FiniteRankStatement.{uG, uH} :=
  finiteRankStatement_of_transport_of_isotypicDecomposition transportStatement
    isotypicDecomposition

end Langlands.TraceFormula.TwistedDiscrete
