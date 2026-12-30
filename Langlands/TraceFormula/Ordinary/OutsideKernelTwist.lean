import Langlands.TraceFormula.Ordinary.OutsideKernelPicture
import Langlands.TraceFormula.Local.ConstantTerm.IwasawaProof
import Langlands.Global.RankinSelberg.CompactFactorDescent

/-! # Compact pictures for weights agreeing on the projected compact subgroup -/

noncomputable section

open MeasureTheory Langlands.Global.RankinSelbergGlobal.GaugeDescent

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
open Local.ConstantTerm

variable {G M : Type} [Group G] [TopologicalSpace G] [Group M] [TopologicalSpace M]
  (I : IwasawaChart G M)

/-- The Levi component of a parabolic element. -/
def projectLevi : I.P →ₜ* M where
  toFun p := (I.leviHomeomorph.symm p).1
  continuous_toFun := continuous_fst.comp I.leviHomeomorph.symm.continuous
  map_one' := by
    have h : (1 : I.P) = I.leviHomeomorph (1, 1) := by
      apply Subtype.ext
      simp
    rw [h, I.leviHomeomorph.symm_apply_apply]
  map_mul' p q := by
    obtain ⟨⟨m, u⟩, rfl⟩ := I.leviHomeomorph.surjective p
    obtain ⟨v, rfl⟩ := I.leviHomeomorph.surjective q
    rw [I.leviHomeomorph_mul, I.leviHomeomorph.symm_apply_apply,
      I.leviHomeomorph.symm_apply_apply, I.leviHomeomorph.symm_apply_apply]

theorem projectLevi_apply (m : M) (u : I.U) :
    projectLevi I (I.leviHomeomorph (m, u)) = m := by
  change (I.leviHomeomorph.symm (I.leviHomeomorph (m, u))).1 = m
  rw [I.leviHomeomorph.symm_apply_apply]

/-- The projection to the Levi of the intersection of the parabolic with the compact. -/
def compactLevi : Subgroup M :=
  (I.K.comap I.P.subtype).map (projectLevi I).toMonoidHom

theorem compactLevi_compact : IsCompact (compactLevi I : Set M) :=
  (I.isClosed_P.isClosedEmbedding_subtypeVal.isCompact_preimage I.compact).image
    (projectLevi I).continuous

variable [IsTopologicalGroup G]

/-- A multiplicative function trivial on the projected compact extends to a
continuous covariant function equal to one on the compact. -/
theorem exists_multiplier (d : C(M, ℂ)) (hd : ∀ a b, d (a * b) = d a * d b)
    (hK : ∀ m ∈ compactLevi I, d m = 1) :
    ∃ F : C(G, ℂ), Covariant I d F ∧ ∀ k : I.K, F k.val = 1 := by
  have hs : Function.Surjective (fun p : I.P × I.K => p.1.val * p.2.val) := by
    intro g
    obtain ⟨p, hp, k, hk, rfl⟩ := I.factor_P g
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), rfl⟩
  obtain ⟨F, hF, he⟩ := exists_continuous_compact_factor_descent I.P I.K I.isClosed_P I.compact
    hs (fun p => d (projectLevi I p)) (d.continuous.comp (projectLevi I).continuous) (by
      intro b c h
      have hh := hK (projectLevi I (b⁻¹ * c)) ⟨b⁻¹ * c, h, rfl⟩
      have heq := hd (projectLevi I b) (projectLevi I (b⁻¹ * c))
      rwa [hh, mul_one, ← map_mul, mul_inv_cancel_left, eq_comm] at heq)
  refine ⟨⟨F, hF⟩, ?_, ?_⟩
  · intro m u g
    obtain ⟨⟨p, k⟩, rfl⟩ := hs g
    change F (I.i m * u.val * (p.val * k.val)) = d m * F (p.val * k.val)
    rw [← mul_assoc, ← I.leviHomeomorph_apply (m, u), ← Subgroup.coe_mul,
      he, he, map_mul, hd, projectLevi_apply]
  · intro k
    have h := he 1 k
    rw [Subgroup.coe_one, one_mul, map_one, hK 1 (one_mem _)] at h
    exact h

variable [IsTopologicalGroup M] [MeasurableSpace G] [BorelSpace G]
  (dk : Measure I.K) [IsFiniteMeasure dk]
  (w z : C(M, ℂ)) (hw : ∀ a b, w (a * b) = w a * w b)
  (hz : ∀ a b, z (a * b) = z a * z b) (hw1 : w 1 = 1) (hz1 : z 1 = 1)
  (hK : ∀ m ∈ compactLevi I, w m = z m)

include hw hz hw1 hK in
theorem restriction_le :
    (sections I w).map (restrictSection I dk) ≤ (sections I z).map (restrictSection I dk) := by
  let d : C(M, ℂ) := ⟨fun m => z m * w m⁻¹, z.continuous.mul (w.continuous.comp continuous_inv)⟩
  have hd (a b : M) : d (a * b) = d a * d b := by
    change z (a * b) * w (a * b)⁻¹ = z a * w a⁻¹ * (z b * w b⁻¹)
    rw [hz, mul_inv_rev, hw]
    ring
  have hdw (m : M) : d m * w m = z m := by
    change z m * w m⁻¹ * w m = _
    rw [mul_assoc, ← hw, inv_mul_cancel, hw1, mul_one]
  obtain ⟨F, hF, he⟩ := exists_multiplier I d hd (by
    intro m hm
    change z m * w m⁻¹ = 1
    rw [← hK _ hm, ← hw, mul_inv_cancel, hw1])
  rintro _ ⟨φ, hφ, rfl⟩
  refine ⟨F * φ, ?_, ?_⟩
  · intro m u g
    rw [ContinuousMap.mul_apply, hF m u g, hφ m u g, mul_mul_mul_comm, hdw]
    rfl
  · change ContinuousMap.toLp 2 dk ℂ ((F * φ).comp ⟨Subtype.val, continuous_subtype_val⟩) =
      ContinuousMap.toLp 2 dk ℂ (φ.comp ⟨Subtype.val, continuous_subtype_val⟩)
    congr 1
    ext k
    change F k.val * φ k.val = φ k.val
    rw [he, one_mul]

include hw hz hw1 hz1 hK in
theorem picture_eq : picture I w dk = picture I z dk := by
  unfold picture
  exact congrArg Submodule.topologicalClosure (le_antisymm
    (restriction_le I dk w z hw hz hw1 hK)
    (restriction_le I dk z w hz hw hz1 (fun m hm => (hK m hm).symm)))

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
