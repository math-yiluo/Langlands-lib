import Langlands.TraceFormula.SummandArchimedeanComponent

/-!
# Summands of `L²([G])` with the same archimedean component

Let `P` and `P₀` be irreducible summands of the canonical `L²([G])` with factorization data
(`SummandFactorization`) and let `einf : G(F ⊗ ℝ) ≃ₜ* GL_n(F ⊗ ℝ)` be an isomorphism of
topological groups. If the archimedean components of `P` and `P₀`, transported to
`GL_n(F ⊗ ℝ)`, are unitarily equivalent, then `P₀` contains a closed subspace which is
irreducible for the action of `GL_n(F ⊗ ℝ)` on `L²([G])` through `einf` and admits a linear
isometry into `P` that commutes with this action. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.ArchimedeanGL

namespace Langlands.TraceFormula

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {n : ℕ} (einf : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGL F n)

/-- The right regular representation of `G(𝔸_F)` on the canonical `L²([G])`, restricted to
`GL_n(F ⊗ ℝ)` through the inverse of the chart `einf` and the inclusion of the archimedean
points. -/
abbrev summandInfiniteAction :
    Representation ℂ (InfiniteAdelicGL F n)
      (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) :=
  (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG).comp
    ((ofInfinite F G).toMonoidHom.comp einf.symm.toMonoidHom)

variable {hG}
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  {U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v)))}
  {μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v))}
  [∀ v, (μp v).IsHaarMeasure]
  {μinf : Measure (InfiniteAdelicGroupPoints F G)} [μinf.IsHaarMeasure]

omit [μinf.IsHaarMeasure] in
/-- **Summands with the same archimedean component.** If the archimedean components of the
summands `P` and `P₀`, transported to `GL_n(F ⊗ ℝ)` through `einf`, are unitarily equivalent,
then some closed subspace `W ≤ P₀`, irreducible for the action of `GL_n(F ⊗ ℝ)` on `L²([G])`
through `einf`, admits a linear isometry into `P` commuting with that action. -/
theorem SummandFactorization.exists_archimedean_isometry
    {P P₀ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))}
    [CompleteSpace P] [CompleteSpace P₀]
    (D : SummandFactorization hG U hU μp μinf P)
    (D₀ : SummandFactorization hG U hU μp μinf P₀)
    (heq : ArchimedeanUnitary.UnitarilyEquivalent (D.archimedeanTransport einf)
      (D₀.archimedeanTransport einf)) :
    ∃ W : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)),
      W ≤ P₀ ∧
      Langlands.Analysis.IsIrreducibleSubrepresentation (summandInfiniteAction hG einf) W ∧
      ∃ f : W →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G),
        (∀ x : W, f x ∈ P) ∧
        ∀ (g : InfiniteAdelicGL F n) (x y : W),
          (y : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) =
              summandInfiniteAction hG einf g x →
            f y = summandInfiniteAction hG einf g (f x) := by
  obtain ⟨j₀, hj₀P, hj₀⟩ := D₀.embedding_σ
  obtain ⟨j, hjP, hj⟩ := D.embedding_σ
  obtain ⟨Eq, hEq⟩ := heq
  have hact₀ : ∀ (g : InfiniteAdelicGL F n) (a : D₀.H),
      summandInfiniteAction hG einf g (j₀ a) = j₀ (D₀.σ (einf.symm g) a) :=
    fun g a => (hj₀ _ a).symm
  have hact : ∀ (g : InfiniteAdelicGL F n) (a : D.H),
      summandInfiniteAction hG einf g (j a) = j (D.σ (einf.symm g) a) :=
    fun g a => (hj _ a).symm
  have hEq' : ∀ (g : InfiniteAdelicGL F n) (a : D₀.H),
      Eq.symm (D₀.σ (einf.symm g) a) = D.σ (einf.symm g) (Eq.symm a) := by
    intro g a
    apply Eq.injective
    rw [Eq.apply_symm_apply]
    have h := hEq g (Eq.symm a)
    rw [Eq.apply_symm_apply] at h
    exact h.symm
  refine ⟨LinearMap.range j₀.toLinearMap, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hj₀P a
  · exact j₀.isometry.isClosedEmbedding.isClosed_range
  · intro hbot
    have := D₀.irreducible_σ.1
    obtain ⟨a, ha⟩ := exists_ne (0 : D₀.H)
    have h0 : j₀ a ∈ (⊥ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) :=
      hbot ▸ ⟨a, rfl⟩
    exact ha (j₀.injective (((Submodule.mem_bot ℂ).1 h0).trans (map_zero j₀).symm))
  · rintro g _ ⟨a, rfl⟩
    exact ⟨D₀.σ (einf.symm g) a, (hact₀ g a).symm⟩
  · intro W' hW' hclosed hinv
    rcases D₀.irreducible_σ.2 (W'.comap j₀.toLinearMap) (hclosed.preimage j₀.continuous)
      (fun g w hw => by
        have h := hinv (einf g) (j₀ w) hw
        rw [hact₀, einf.symm_apply_apply] at h
        exact h) with h | h
    · left
      rw [eq_bot_iff]
      intro w hw
      obtain ⟨a, rfl⟩ := hW' hw
      have ha : a ∈ W'.comap j₀.toLinearMap := hw
      rw [h, Submodule.mem_bot] at ha
      rw [ha]
      exact (map_zero j₀).symm ▸ Submodule.zero_mem _
    · right
      refine le_antisymm hW' ?_
      rintro _ ⟨a, rfl⟩
      have ha : a ∈ W'.comap j₀.toLinearMap := h ▸ Submodule.mem_top
      exact ha
  · refine ⟨j.comp (Eq.symm.toLinearIsometry.comp j₀.equivRange.symm.toLinearIsometry),
      fun x => hjP _, ?_⟩
    intro g x y hxy
    obtain ⟨a, ha⟩ : ∃ a, j₀.equivRange a = x := j₀.equivRange.surjective x
    have hx : j₀.equivRange.symm x = a := by rw [← ha, LinearIsometryEquiv.symm_apply_apply]
    have hy : j₀.equivRange.symm y = D₀.σ (einf.symm g) a := by
      apply j₀.equivRange.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [hxy, ← ha]
      exact hact₀ g a
    change j (Eq.symm (j₀.equivRange.symm y)) =
      summandInfiniteAction hG einf g (j (Eq.symm (j₀.equivRange.symm x)))
    rw [hx, hy, hEq', hact]

end Langlands.TraceFormula
