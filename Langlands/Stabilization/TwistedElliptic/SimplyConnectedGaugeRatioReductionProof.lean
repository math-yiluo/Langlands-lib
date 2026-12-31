import Langlands.Stabilization.TwistedElliptic.SimplyConnectedTamagawaOne
import Langlands.Stabilization.TwistedElliptic.RationalGaugeIndependenceProof
import Langlands.GroupScheme.Reductive.TitsIndexSplitRankProof

/-! # From an absolute Tamagawa volume to the simply connected ratio -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u

namespace TraceDensity

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} {d e : ℕ}

theorem unitBallCovolume_pos (F : Type u) [Field F] [NumberField F] :
    0 < unitBallCovolume F := by
  have hd : (NumberField.discr F : ℝ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero F
  unfold unitBallCovolume
  exact div_pos (Real.sqrt_pos.2 (abs_pos.2 hd)) (by positivity)

theorem additiveUnitMass_pos (K : Type u) [NontriviallyNormedField K] [ProperSpace K]
    (d : ℕ) : 0 < additiveUnitMass K d := by
  let := borel (Fin d → K)
  let : BorelSpace (Fin d → K) := ⟨rfl⟩
  exact mass_pos_of_compact_nhds Measure.addHaar (isCompact_closedBall (0 : Fin d → K) 1)
    (Metric.closedBall_mem_nhds _ one_pos)

theorem gaugeUnitMass_pos (d : ℕ) (p : Place F) : 0 < gaugeUnitMass d p := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    let := (ChartField.infinitePlace w).1
    exact additiveUnitMass_pos w.Completion d
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    let := (ChartField.finitePlace v).1
    exact additiveUnitMass_pos (FiniteCompletion F v) d

namespace GaugeLevel

theorem dim_eq (a : GaugeLevel A d) (b : GaugeLevel A e) : d = e := by
  let := a.reductive.isAffineHom
  obtain ⟨X, _⟩ := a.basis
  obtain ⟨Y, _⟩ := b.basis
  simpa only [Fintype.card_fin] using
    (Module.finrank_eq_card_basis X).symm.trans (Module.finrank_eq_card_basis Y)

/-- In the semisimple case the strip is the whole group and has no torsion factor. -/
theorem strip_eq_of_semisimple (a : GaugeLevel A d) (hA : IsSemisimple A)
    {D : Set (AdelicGroupPoints F A)}
    (hD : IsFundamentalDomain (AdelicGroupPoints.rationalSubgroup F A) D (a.m.map Subtype.val)) :
    a.t = ((a.m.map Subtype.val) D).toReal := by
  have := hA.subsingleton_rationalCharacters
  let χ : Fin 0 → rationalCharacters A := Fin.elim0
  have hχ : IsCharacterBasis χ :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hs : logStrip χ = Set.univ := Set.eq_univ_of_forall fun _ j => Fin.elim0 j
  have hc : Nat.card (characterTorsion A) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩
  simpa only [hs, Set.inter_univ, hc, Nat.cast_one, one_mul] using
    (a.strip.2.2.2.2.2 0 χ hχ D hD).symm

/-- Divide each finite volume by the corresponding product of additive unit masses. -/
theorem normalized_limit (ht : SimplyConnectedTamagawaOneStatement.{u}) (hA : IsSimplyConnected A)
    (a : GaugeLevel A d) :
    Tendsto (fun s => a.volume s / ∏ p ∈ s, gaugeUnitMass d p) atTop
      (𝓝 (unitBallCovolume F ^ d)) := by
  obtain ⟨e, b, D, hD, hmass, hp⟩ := ht hA
  have he := b.dim_eq a
  subst e
  have hb : b.t = 1 := by
    rw [b.strip_eq_of_semisimple hA.isSemisimple hD, hmass, ENNReal.toReal_one]
  have hlim : Tendsto (fun s => ∏ p ∈ s, sliceMass b.dm p b.K / gaugeUnitMass d p) atTop
      (𝓝 (((b.m.map Subtype.val) b.K).toReal * unitBallCovolume F ^ d)) := hp
  have h := (rationalGaugeIndependence a b).mul (hlim.div_const ((b.m.map Subtype.val) b.K).toReal)
  rw [one_mul, mul_div_cancel_left₀ _ b.mass_pos.ne'] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  rw [Finset.prod_div_distrib, div_right_comm (∏ p ∈ s, sliceMass b.dm p b.K),
    ← one_mul (∏ p ∈ s, sliceMass b.dm p b.K), ← hb]
  exact div_mul_div_cancel₀ (b.volume_pos s).ne'

end GaugeLevel
end TraceDensity

theorem simplyConnectedGaugeRatioReduction : SimplyConnectedGaugeRatioReductionStatement.{u} := by
  intro ht F _ _ A B d hA hB a b
  have hne := (pow_pos (unitBallCovolume_pos F) d).ne'
  have h := (a.normalized_limit ht hA).div (b.normalized_limit ht hB) hne
  rw [div_self hne] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  have hp : 0 < ∏ p ∈ s, gaugeUnitMass d p := Finset.prod_pos fun p _ => gaugeUnitMass_pos d p
  exact div_div_div_cancel_right₀ hp.ne' _ _

end Langlands.Stabilization.TwistedElliptic
