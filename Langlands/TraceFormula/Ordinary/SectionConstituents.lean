import Langlands.TraceFormula.Ordinary.ChamberIntertwiners

/-! # Local constituents in the outside fixed space -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.Global Langlands.GroupScheme
open scoped Classical InnerProductSpace CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

universe v w r

variable {F : Type} [Field F] [NumberField F]

namespace CentralDatum.Level.SectionAction

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {A : CentralDatum F G} {L : A.Level} {V : Type v} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] (R : L.SectionAction V)

/-- A finite orthogonal decomposition, retaining multiplicity in the label multiset. -/
structure Constituents (d : Multiset L.Unitary.{0}) where
  label : Fin d.card → L.Unitary.{0}
  labels : Finset.univ.val.map label = d
  embed : ∀ i, (label i).val.model.P.space →ₗᵢ[ℂ] V
  equivariant : ∀ i g x, embed i ((label i).val.model.act g x) = R.ρ g (embed i x)
  orthogonal : ∀ i j, i ≠ j → ∀ x y, ⟪embed i x, embed j y⟫_ℂ = 0
  total : Dense (↑(⨆ i, (embed i).toLinearMap.range) : Set V)

variable {R}

theorem Constituents.singleton {π : L.Unitary.{0}} (I : R.Constituents {π}) :
    ∃ e : π.val.model.P.space ≃ₗᵢ[ℂ] V, ∀ g x, e (π.val.model.act g x) = R.ρ g (e x) := by
  let i : Fin (Multiset.card {π}) := ⟨0, by simp⟩
  have hπ : I.label i = π := by
    have hm : I.label i ∈ Finset.univ.val.map I.label :=
      Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
    rwa [I.labels, Multiset.mem_singleton] at hm
  have hs : Function.Surjective (I.embed i) := by
    have he : (⨆ j, (I.embed j).toLinearMap.range) = (I.embed i).toLinearMap.range := by
      refine le_antisymm (iSup_le fun j => ?_) (le_iSup (fun j => (I.embed j).toLinearMap.range) i)
      have hj : j = i := by
        apply Fin.ext
        have hj' : j.val < 1 := lt_of_lt_of_eq j.isLt (Multiset.card_singleton π)
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj')
      rw [hj]
    intro y
    have hy := I.total y
    rw [he] at hy
    exact closure_minimal (Set.Subset.refl _) (I.embed i).isometry.isClosedEmbedding.isClosed_range hy
  have hk : ∀ ρ : L.Unitary.{0}, ρ = I.label i →
      ∃ e : ρ.val.model.P.space ≃ₗᵢ[ℂ] V, ∀ g x, e (ρ.val.model.act g x) = R.ρ g (e x) := by
    rintro _ rfl
    exact ⟨LinearIsometryEquiv.ofSurjective (I.embed i) hs, I.equivariant i⟩
  exact hk π hπ.symm

end CentralDatum.Level.SectionAction

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

variable {S : LeviSystem F} {B : LeviInputs S} {L : B.Level}
  [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}} {t : ℝ}
  {C : GlobalLabels.{w} P t} {M N : S.Levi} (A : SectionFamily.{v,w} C N)
  (h : M ≤ N) (σ : C.Spherical M) (ω : L.RelativeTwists h)
  (hd : IsClosed (CentralFibre.domain (B.group N).A.Z : Set (AdelicGroupPoints F (B.group N).G)))

/-- The local action on the outside fixed space, before choosing a constituent. -/
def onFixed : (L.atLevi N).SectionAction (A.fixedSpace M h σ.val ω) :=
  (A.fixedModel M h σ.val ω 1 1).localAction hd

theorem onFixed_localizes : (A.onFixed h σ ω hd).Localizes (A.selected M h σ.val ω).ρ
    (A.fixedSpace M h σ.val ω).subtypeₗᵢ :=
  (A.fixedModel M h σ.val ω 1 1).localizes hd

namespace ParabolicFactorization

variable {A} {D : OutsideData C} (T : ParabolicFactorization D A)
  (W : L.SpectralOperators.{0,r})

theorem ae_diagonal (hi : ∀ᵐ ω ∂P.axis h, T.Realized h σ ω)
    (hc : ∀ᵐ ω ∂P.axis h, Nonempty ((A.onFixed h σ ω hd).Constituents
      (P.constituents h (C.inside M σ) ω))) :
    ∀ᵐ ω ∂P.axis h, Nonempty (T.chambers.DiagonalModel W h σ ω) := by
  filter_upwards [T.ae_normalized_origin h σ hi, P.regular h (C.inside M σ), hc] with ω ho hr hu
  rw [hr] at hu
  obtain ⟨e, he⟩ := hu.some.singleton
  obtain ⟨Q, hQ, h0⟩ := ho
  let i := (A.fixedSpace M h σ.val ω).subtypeₗᵢ.comp e.toLinearIsometry
  have hm : ∀ y, y ∈ Set.range i ↔ y ∈ A.fixedSpace M h σ.val ω := by
    intro y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨v, rfl⟩
      exact (e v).property
    · obtain ⟨v, hv⟩ := e.surjective ⟨y, hy⟩
      exact ⟨v, congrArg Subtype.val hv⟩
  refine ⟨⟨⟨i, hm⟩, ?_, Q, hQ, fun v => h0 (i v) (e v).property⟩⟩
  intro x y z hy hz v
  exact (A.onFixed_localizes h σ ω hd x y z hy hz (e v)).trans
    (congrArg (fun u => _ • (A.fixedSpace M h σ.val ω).subtypeₗᵢ u) (he y v).symm)

end ParabolicFactorization
end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
