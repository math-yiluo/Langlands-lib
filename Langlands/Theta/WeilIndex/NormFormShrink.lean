import Langlands.Theta.WeilIndex.NormForm
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ShrinkTransport

/-! # The Weil index of a scaled norm form in every universe -/

noncomputable section

open Langlands.HarmonicAnalysis

universe u

namespace Langlands.Theta

variable {F : Type u} [Field F] [NeZero (2 : F)] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type u} [Field E] [Algebra F E] [TopologicalSpace E]
  [IsModuleTopology F E] {c : E →ₐ[F] E} {δ : E} {ψ : AddChar F ℂ}

open Classical in
/-- In every universe the norm form satisfies `γ(ψ ∘ t N) = η(t) γ(ψ ∘ N)`, where
`η(t)` is `1` if `t` is a norm from `E` and `-1` otherwise. The universe-zero case is
`weilIndex_mul_norm`. The general case transports the quadratic extension to its small
models `Shrink.{0} F ⊆ Shrink.{0} E`. -/
theorem weilIndex_mul_norm_shrink (hE : IsQuadraticInvolution c δ) (hψ : Continuous ψ)
    (hn : ∀ t, ‖ψ t‖ = 1) (h1 : ψ ≠ 1) (t : Fˣ) :
    weilIndex (fun z : E => ψ ((t : F) * Algebra.norm F z)) =
      (if ∃ y : E, Algebra.norm F y = t then 1 else -1) *
        weilIndex (fun z : E => ψ (Algebra.norm F z)) := by
  have : FiniteDimensional F E := hE.finite
  obtain ⟨b, hb0, hb1⟩ := hE.exists_basis
  let : Small.{0} F := LocalFieldTheory.smallLocalField F
  let : Small.{0} E := small_map b.equivFun.toEquiv
  let : ValuativeRel (Shrink.{0} F) := LocalFieldTheory.shrinkLocalFieldValuativeRel F
  have : IsNonarchimedeanLocalField (Shrink.{0} F) :=
    LocalFieldTheory.shrinkLocalField_isNonarchimedeanLocalField F
  let eF : Shrink.{0} F ≃+* F := Shrink.ringEquiv F
  let eE : Shrink.{0} E ≃+* E := Shrink.ringEquiv E
  have heF : ∀ a, eF a = (equivShrink F).symm a := fun _ => rfl
  have heE : ∀ a, eE a = (equivShrink E).symm a := fun _ => rfl
  have hcF : Continuous eF := (Shrink.homeomorph F).symm.continuous
  have hcF' : Continuous eF.symm := (Shrink.homeomorph F).continuous
  have hcE : Continuous eE := (Shrink.homeomorph E).symm.continuous
  have hcE' : Continuous eE.symm := (Shrink.homeomorph E).continuous
  let : Algebra (Shrink.{0} F) (Shrink.{0} E) :=
    (eE.symm.toRingHom.comp ((algebraMap F E).comp eF.toRingHom)).toAlgebra
  have halg : ∀ a, eE (algebraMap (Shrink.{0} F) (Shrink.{0} E) a) = algebraMap F E (eF a) :=
    fun a => eE.apply_symm_apply _
  have hsmul : ∀ (a : Shrink.{0} F) (z : Shrink.{0} E), eE (a • z) = eF a • eE z := by
    intro a z
    rw [Algebra.smul_def, map_mul, halg, ← Algebra.smul_def]
  have : NeZero (2 : Shrink.{0} F) := ⟨fun h => two_ne_zero (α := F) (by
    have h' := congrArg eF h
    rwa [map_ofNat, map_zero] at h')⟩
  -- the transported topology is the module topology
  have : RingHomInvPair (eF.symm : F →+* Shrink.{0} F) (eF : Shrink.{0} F →+* F) :=
    RingHomInvPair.of_ringEquiv eF.symm
  have : RingHomInvPair (eF : Shrink.{0} F →+* F) (eF.symm : F →+* Shrink.{0} F) :=
    RingHomInvPair.of_ringEquiv_symm eF.symm
  let eL : E ≃SL[(eF.symm : F →+* Shrink.{0} F)] Shrink.{0} E :=
    { toFun := eE.symm
      invFun := eE
      map_add' := map_add eE.symm
      map_smul' := fun a z => eE.injective (by
        rw [hsmul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
        simp)
      left_inv := eE.apply_symm_apply
      right_inv := eE.symm_apply_apply
      continuous_toFun := hcE'
      continuous_invFun := hcE }
  have : IsModuleTopology (Shrink.{0} F) (Shrink.{0} E) := IsModuleTopology.isoₛₗ hcF' hcF eL
  -- the quadratic involution on the small model
  let c₀ : Shrink.{0} E →ₐ[Shrink.{0} F] Shrink.{0} E :=
    { toRingHom := eE.symm.toRingHom.comp (c.toRingHom.comp eE.toRingHom)
      commutes' := fun a => eE.injective (by
        change eE (eE.symm (c (eE (algebraMap _ _ a)))) = eE (algebraMap _ _ a)
        rw [RingEquiv.apply_symm_apply, halg, AlgHom.commutes]) }
  have hc₀ : ∀ z, eE (c₀ z) = c (eE z) := fun z => eE.apply_symm_apply _
  let eB : Shrink.{0} E ≃ₗ[Shrink.{0} F] (Fin 2 → Shrink.{0} F) :=
    { toFun := fun z i => eF.symm (b.equivFun (eE z) i)
      invFun := fun f => eE.symm (b.equivFun.symm fun i => eF (f i))
      map_add' := fun z w => by
        funext i
        simp
      map_smul' := fun a z => by
        funext i
        simp [hsmul]
      left_inv := fun z => by simp
      right_inv := fun f => by
        funext i
        fin_cases i <;> simp }
  have hb₀ : ∀ i, eE (Module.Basis.ofEquivFun eB i) = b i := by
    intro i
    rw [Module.Basis.coe_ofEquivFun]
    change eE (eE.symm _) = _
    rw [RingEquiv.apply_symm_apply]
    have hs : (fun j => eF ((Pi.single i (1 : Shrink.{0} F) : Fin 2 → Shrink.{0} F) j)) = Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst h
        simp
      · simp [h]
    rw [hs, Module.Basis.equivFun_symm_apply]
    simp [Pi.single_apply]
  have hE₀ : IsQuadraticInvolution c₀ (eE.symm δ) := by
    refine ⟨hE.isUnit.map eE.symm, eE.injective ?_, ⟨Module.Basis.ofEquivFun eB, ?_, ?_⟩⟩
    · rw [hc₀, RingEquiv.apply_symm_apply, hE.map_eq_neg, map_neg, RingEquiv.apply_symm_apply]
    · exact eE.injective (by rw [hb₀, hb0, map_one])
    · exact eE.injective (by rw [hb₀, hb1, RingEquiv.apply_symm_apply])
  -- the small character and scalar
  let ψ₀ : AddChar (Shrink.{0} F) ℂ := ψ.compAddMonoidHom eF.toAddMonoidHom
  have hψ₀ : ∀ a, ψ₀ a = ψ (eF a) := fun _ => rfl
  have hcψ₀ : Continuous ψ₀ := hψ.comp hcF
  have hn₀ : ∀ a, ‖ψ₀ a‖ = 1 := fun a => hn _
  have h1₀ : ψ₀ ≠ 1 := by
    intro h
    apply h1
    ext x
    have := congrArg (fun χ : AddChar (Shrink.{0} F) ℂ => χ (eF.symm x)) h
    simpa [hψ₀] using this
  let t₀ : (Shrink.{0} F)ˣ := Units.map (eF.symm : F →* Shrink.{0} F) t
  have ht₀ : eF (t₀ : Shrink.{0} F) = t := eF.apply_symm_apply _
  have hN : ∀ z, Algebra.norm (Shrink.{0} F) z = eF.symm (Algebra.norm F (eE z)) := by
    intro z
    refine Algebra.norm_eq_of_equiv_equiv eF eE ?_ z
    ext a
    exact (halg a).symm
  have key := weilIndex_mul_norm hE₀ hcψ₀ hn₀ h1₀ t₀
  -- instances for the comparison of the two carriers
  have := IsModuleTopology.isTopologicalAddGroup F E
  have := locallyCompactSpace_of_finiteDimensional F E
  have := secondCountableTopology_of_finiteDimensional F E
  have := compactOpenExhaustion_of_finiteDimensional F E
  have := t2Space_of_finiteDimensional F E
  have : FiniteDimensional (Shrink.{0} F) (Shrink.{0} E) := hE₀.finite
  have := IsModuleTopology.isTopologicalAddGroup (Shrink.{0} F) (Shrink.{0} E)
  have := locallyCompactSpace_of_finiteDimensional (Shrink.{0} F) (Shrink.{0} E)
  have := secondCountableTopology_of_finiteDimensional (Shrink.{0} F) (Shrink.{0} E)
  have := compactOpenExhaustion_of_finiteDimensional (Shrink.{0} F) (Shrink.{0} E)
  have := t2Space_of_finiteDimensional (Shrink.{0} F) (Shrink.{0} E)
  let T : Shrink.{0} E ≃ₜ+ E :=
    { eE.toAddEquiv with
      continuous_toFun := hcE
      continuous_invFun := hcE' }
  have hT : ∀ z, T z = eE z := fun _ => rfl
  have hfun : ∀ s : F, (fun z₀ : Shrink.{0} E => ψ₀ (eF.symm s * Algebra.norm _ z₀)) =
      fun z₀ => ψ (s * Algebra.norm F (T z₀)) := by
    intro s
    funext z₀
    rw [hψ₀, hN, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hT]
  have hchar : ∀ s : Fˣ, IsCharacterOfSecondDegree (fun z : E => ψ ((s : F) * Algebra.norm F z)) := by
    intro s
    have h0 := isCharacterOfSecondDegree_mul_norm hE₀ hcψ₀ hn₀ h1₀
      (Units.map (eF.symm : F →* Shrink.{0} F) s)
    have h0' : IsCharacterOfSecondDegree
        (fun z₀ : Shrink.{0} E => ψ ((s : F) * Algebra.norm F (T z₀))) := by
      rw [← hfun]
      exact h0
    have h2 := h0'.comp_addEquiv T.symm
    simpa using h2
  have hchar1 : IsCharacterOfSecondDegree (fun z : E => ψ (Algebra.norm F z)) := by
    simpa using hchar 1
  have hw : ∀ s : Fˣ, weilIndex (fun z₀ : Shrink.{0} E =>
      ψ₀ (((Units.map (eF.symm : F →* Shrink.{0} F) s : (Shrink.{0} F)ˣ) : Shrink.{0} F) *
        Algebra.norm _ z₀)) = weilIndex (fun z : E => ψ ((s : F) * Algebra.norm F z)) := by
    intro s
    have h3 := weilIndex_comp_addEquiv (hchar s) T
    rw [← h3, ← hfun]
    rfl
  have hw1 : weilIndex (fun z₀ : Shrink.{0} E => ψ₀ (Algebra.norm _ z₀)) =
      weilIndex (fun z : E => ψ (Algebra.norm F z)) := by
    have := hw 1
    simpa using this
  have hsign : LocalClassField.normSign (Shrink.{0} E) t₀ =
      if ∃ y : E, Algebra.norm F y = t then 1 else -1 := by
    unfold LocalClassField.normSign
    congr 1
    apply propext
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨eE y, ?_⟩
      have := congrArg (fun u : (Shrink.{0} F)ˣ => eF (u : Shrink.{0} F)) hy
      simp only [Units.coe_map] at this
      rw [hN, RingEquiv.apply_symm_apply, ht₀] at this
      exact this
    · rintro ⟨y, hy⟩
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [Algebra.norm_zero] at hy
        exact t.ne_zero hy.symm
      refine ⟨Units.mk0 (eE.symm y) (by simpa using hy0), Units.ext ?_⟩
      simp only [Units.coe_map, Units.val_mk0]
      rw [hN, RingEquiv.apply_symm_apply, hy]
      rfl
  rw [← hw t, key, hw1, hsign]

end Langlands.Theta
