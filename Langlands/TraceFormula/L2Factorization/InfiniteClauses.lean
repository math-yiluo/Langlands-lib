import Langlands.TraceFormula.L2Factorization.FiniteClauses
import Langlands.TraceFormula.RestrictedTensor.Archimedean
import Langlands.Representation.Unitary.InfiniteFactorOccurrenceStatement

/-!
# The archimedean factor of an irreducible summand of `L²([G])`

`InfiniteFactorOccurrenceStatement` gives a closed subspace `Winf ≤ P` on which `G(F_∞)` acts
irreducibly (`exists_infinite_factor`); the splitting of an adelic point into an archimedean
point and a point commuting with `G(F_∞)` is the Library's
`RestrictedTensor.exists_ofInfinite_split`. Every topologically irreducible unitary
representation of `G(F_∞)` with a nonzero bounded intertwiner into `P` is unitarily equivalent
to the action on `Winf` (`infinite_factor_isotypic`): the inclusion of `Winf` into `P` is a
nonzero intertwiner, so the Library's `RestrictedTensor.span_boundedIntertwiners_eq_top` and
`RestrictedTensor.unitary_isotypy` apply to the action on `P`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.TraceFormula.L2Factorization

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  [∀ v : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]

variable (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
  (hP : Langlands.Analysis.IsIrreducibleSubrepresentation
    (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) P)

theorem summand_restrict_continuous_infinite (x : P) :
    Continuous fun g => restrictAction (Rb F G hG) P (summand_invariant F G hG P hP)
      ((ofInfinite F G).toMonoidHom g) x :=
  continuous_induced_rng.2
    (continuous_αinf F G hG (x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))

include hP in
/-- **The archimedean factor.** -/
theorem exists_infinite_factor (hB : InfiniteFactorOccurrenceStatement.{0, 0, 0}) :
    ∃ Winf : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)),
      IsClosed (Winf : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) ∧
      Winf ≠ ⊥ ∧ Winf ≤ P ∧ (∀ g, ∀ x ∈ Winf, αinf F G hG g x ∈ Winf) ∧
      ∀ Q : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)), Q ≤ Winf →
        IsClosed (Q : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) →
        (∀ g, ∀ x ∈ Q, αinf F G hG g x ∈ Q) → Q = ⊥ ∨ Q = Winf := by
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP.2.1
  set π := restrictAction (Rb F G hG) P (summand_invariant F G hG P hP)
  obtain ⟨W, hW0, hWc, hWinv, hWirr⟩ := hB F G hG (AdelicGroupPoints F G) P π
    (ofInfinite F G).toMonoidHom (summand_restrict_inner F G hG P hP)
    (summand_restrict_continuous_infinite F G hG P hP)
    RestrictedTensor.exists_ofInfinite_split (summand_restrict_irreducible F G hG P hP)
  have hPc : IsClosed (P : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) :=
    hP.1
  refine ⟨W.map P.subtype, ?_, ?_, Submodule.map_subtype_le P W, ?_, ?_⟩
  · have : ((W.map P.subtype : Submodule ℂ _) : Set _) = Subtype.val '' (W : Set P) := by
      ext x
      simp
    rw [this]
    exact hPc.isClosedEmbedding_subtypeVal.isClosedMap _ hWc
  · intro h
    apply hW0
    rw [eq_bot_iff]
    intro x hx
    have : (x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) ∈ W.map P.subtype :=
      ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact Subtype.ext this
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨π ((ofInfinite F G).toMonoidHom g) x, hWinv g x hx, rfl⟩
  · intro Q hQ hQc hQinv
    let Q' : Submodule ℂ P := Q.comap P.subtype
    have hQ'W : Q' ≤ W := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hQ hx
      rwa [Subtype.ext hyx] at hy
    have hQ'c : IsClosed (Q' : Set P) := hQc.preimage continuous_subtype_val
    have hQ'inv : ∀ g, ∀ x ∈ Q', π ((ofInfinite F G).toMonoidHom g) x ∈ Q' :=
      fun g x hx => hQinv g x hx
    rcases hWirr Q' hQ'W hQ'c hQ'inv with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hQ hx
      have : y ∈ Q' := hx
      rw [h, Submodule.mem_bot] at this
      rw [this, Submodule.mem_bot]
      rfl
    · right
      apply le_antisymm hQ
      rintro _ ⟨y, hy, rfl⟩
      rw [← h] at hy
      exact hy

include hP in
/-- **Unitary isotypy at the archimedean places.** -/
theorem infinite_factor_isotypic
    (Winf : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [CompleteSpace Winf] (hW0 : Winf ≠ ⊥) (hWP : Winf ≤ P)
    (hWinv : ∀ g, ∀ x ∈ Winf, αinf F G hG g x ∈ Winf)
    (hWirr : ∀ Q : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)),
      Q ≤ Winf → IsClosed (Q : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) →
      (∀ g, ∀ x ∈ Q, αinf F G hG g x ∈ Q) → Q = ⊥ ∨ Q = Winf)
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (σ' : InfiniteAdelicGroupPoints F G →* (H' →L[ℂ] H'))
    (hσ' : ∀ g x y, inner ℂ (σ' g x) (σ' g y) = inner ℂ x y)
    (hσ'irr : Archimedean.IsTopologicallyIrreducible σ')
    (J : H' →L[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) (hJ0 : J ≠ 0)
    (hJP : ∀ x, J x ∈ P) (hJ : ∀ g x, J (σ' g x) = αinf F G hG g (J x)) :
    ∃ U : H' ≃ₗᵢ[ℂ] Winf, ∀ g x, U (σ' g x) = restrictAction (αinf F G hG) Winf hWinv g (U x) := by
  obtain ⟨x₀, hx₀, hx₀0⟩ := Winf.ne_bot_iff.mp hW0
  let π := restrictAction (Rb F G hG) P (summand_invariant F G hG P hP)
  let σ := restrictAction (αinf F G hG) Winf hWinv
  have hσirr : Archimedean.IsTopologicallyIrreducible σ :=
    ⟨Submodule.nontrivial_iff_ne_bot.mpr hW0,
      restrictAction_irreducible (αinf F G hG) Winf hWinv hWirr⟩
  -- the inclusion of `Winf` into `P` is a nonzero intertwiner
  let I : Archimedean.boundedIntertwiners σ (π.comp (ofInfinite F G).toMonoidHom) :=
    ⟨Winf.subtypeL.codRestrict P (fun x => hWP x.2), fun g x => by
      apply Subtype.ext
      simp only [π, σ, ContinuousLinearMap.coe_codRestrict_apply, Submodule.subtypeL_apply,
        MonoidHom.comp_apply, restrictAction_apply]⟩
  have hI : I.val ≠ 0 := by
    intro h
    apply hx₀0
    have h' := congrArg (fun T : Winf →L[ℂ] P =>
      ((T ⟨x₀, hx₀⟩ : P) : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) h
    simpa only [I, ContinuousLinearMap.coe_codRestrict_apply, Submodule.subtypeL_apply,
      zero_apply, Submodule.coe_zero] using h'
  have hspan := RestrictedTensor.span_boundedIntertwiners_eq_top π (ofInfinite F G).toMonoidHom σ
    RestrictedTensor.exists_ofInfinite_split (summand_restrict_irreducible F G hG P hP) I hI
  -- `J` as an intertwiner into `P`
  let D : Archimedean.boundedIntertwiners σ' (π.comp (ofInfinite F G).toMonoidHom) :=
    ⟨J.codRestrict P hJP, fun g x => by
      apply Subtype.ext
      simp only [π, ContinuousLinearMap.coe_codRestrict_apply, MonoidHom.comp_apply,
        restrictAction_apply]
      exact hJ g x⟩
  have hD : D.val ≠ 0 := by
    intro h
    apply hJ0
    refine ContinuousLinearMap.ext fun x => ?_
    have h' := congrArg (fun T : H' →L[ℂ] P =>
      ((T x : P) : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) h
    simpa only [D, ContinuousLinearMap.coe_codRestrict_apply, zero_apply,
      Submodule.coe_zero] using h'
  exact RestrictedTensor.unitary_isotypy (π.comp (ofInfinite F G).toMonoidHom) σ σ'
    (fun g x y => summand_restrict_inner F G hG P hP _ x y)
    (restrictAction_inner (αinf F G hG) Winf hWinv (fun g x y => inner_Rb F G hG _ x y))
    hσ' hσirr hσ'irr hspan D hD

end Langlands.TraceFormula.L2Factorization
