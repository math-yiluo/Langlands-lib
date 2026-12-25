import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupQuotient

/-! # The operator span and the cocycle of a normalized R-group section -/

noncomputable section

universe u v

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

attribute [local instance] trivialCoefficientAction

namespace WeylAction

variable {W : Type u} [Group W] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (U : WeylAction W V)

theorem mem_scalarSubgroup (w : W) :
    w ∈ U.scalarSubgroup ↔ ∃ c : ℂˣ, U.op w = (c : ℂ) • 1 := by
  change (∃ c : ℂˣ, U.op w = (c : ℂ) • U.op 1) ↔ _
  rw [U.one]

theorem project_eq (x y : W) :
    U.project x = U.project y ↔ ∃ c : ℂˣ, U.op x = (c : ℂ) • U.op y := by
  change (x : W ⧸ U.scalarSubgroup) = y ↔ U.scalarCongruence x y
  rw [QuotientGroup.eq, ← QuotientGroup.leftRel_apply]
  change QuotientGroup.con U.scalarCongruence.subgroup x y ↔ _
  rw [QuotientGroup.con_subgroup]

theorem representatives_nonempty : Nonempty U.Representatives := by
  classical
  have hs : Function.Surjective U.project := QuotientGroup.mk'_surjective _
  obtain ⟨t, ht⟩ := hs.hasRightInverse
  refine ⟨⟨fun r => if r = 1 then 1 else t r, by simp, ?_⟩⟩
  intro r
  split
  · next h => rw [h, map_one]
  · exact ht r

variable {U} (t : U.Representatives)

theorem Representatives.span_eq :
    Submodule.span ℂ (Set.range (U.op ∘ t.rep)) = Submodule.span ℂ (Set.range U.op) := by
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    obtain ⟨c, hc⟩ := (U.project_eq _ _).mp (t.rightInv (U.project w)).symm
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨U.project w, rfl⟩)

private theorem exists_factor (g h : U.R) :
    ∃ c : ℂˣ, U.op (t.rep (g * h)) = (c : ℂ) • (U.op (t.rep g) * U.op (t.rep h)) := by
  have e : U.project (t.rep (g * h)) = U.project (t.rep g * t.rep h) := by
    rw [map_mul, t.rightInv, t.rightInv, t.rightInv]
  obtain ⟨a, ha⟩ := (U.project_eq _ _).mp e
  obtain ⟨b, hb⟩ := U.product (t.rep g) (t.rep h)
  exact ⟨a * b, by rw [ha, hb, smul_smul, Units.val_mul]⟩

variable [Nontrivial V]

private theorem cancel_scalar {A : Module.End ℂ V} (hA : ∀ v, ‖A v‖ = ‖v‖)
    {a b : ℂˣ} (he : (a : ℂ) • A = (b : ℂ) • A) : a = b := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hn : A v ≠ 0 := norm_ne_zero_iff.mp ((hA v).symm ▸ norm_ne_zero_iff.mpr hv)
  apply Units.ext
  apply smul_left_injective ℂ hn
  exact congrArg (fun f : Module.End ℂ V => f v) he

private theorem norm_factor {A B : Module.End ℂ V} (hA : ∀ v, ‖A v‖ = ‖v‖)
    (hB : ∀ v, ‖B v‖ = ‖v‖) {a : ℂˣ} (he : A = (a : ℂ) • B) : ‖(a : ℂ)‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv)
  have h := hA v
  rw [he, LinearMap.smul_apply, norm_smul, hB] at h
  rw [h, one_mul]

private theorem exists_multiplier : ∃ η : CentralTwoCocycle U.R ℂˣ, HasMultiplier t η := by
  choose f hf using exists_factor t
  refine ⟨{ toFun := fun p => f p.1 p.2, cocycle := ?_, normalized := ?_ }, hf⟩
  · intro g h j
    change f (g * h) j * f g h = f h j * f g (h * j)
    apply cancel_scalar (A := U.op (t.rep g) * (U.op (t.rep h) * U.op (t.rep j)))
      (by intro v; simp only [Module.End.mul_apply, U.norm])
    have e := congrArg (U.op ∘ t.rep) (mul_assoc g h j)
    simp only [Function.comp_apply] at e
    rw [hf (g * h) j, hf g h, hf g (h * j), hf h j, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul, mul_assoc] at e
    rw [mul_comm (f h j), Units.val_mul, Units.val_mul]
    exact e
  · change f 1 1 = 1
    apply cancel_scalar (A := (1 : Module.End ℂ V)) (by intro v; rfl)
    simpa [t.one, U.one] using (hf 1 1).symm

variable {t} {η θ : CentralTwoCocycle U.R ℂˣ}

theorem HasMultiplier.unique (hη : HasMultiplier t η) (hθ : HasMultiplier t θ) : θ = η := by
  have e : θ.toFun = η.toFun := by
    funext p
    exact cancel_scalar (A := U.op (t.rep p.1) * U.op (t.rep p.2))
      (by intro v; simp only [Module.End.mul_apply, U.norm])
      ((hθ p.1 p.2).symm.trans (hη p.1 p.2))
  cases θ
  cases η
  dsimp at e
  cases e
  rfl

theorem HasMultiplier.norm (hη : HasMultiplier t η) (g h : U.R) : ‖(η (g,h) : ℂ)‖ = 1 :=
  norm_factor (U.norm _) (by intro v; simp only [Module.End.mul_apply, U.norm]) (hη g h)

theorem HasMultiplier.change (hη : HasMultiplier t η) (t' : U.Representatives)
    (hθ : HasMultiplier t' θ) :
    ∃ b : U.R → ℂˣ, b 1 = 1 ∧ (∀ g, ‖(b g : ℂ)‖ = 1) ∧
      (∀ g, U.op (t'.rep g) = (b g : ℂ) • U.op (t.rep g)) ∧
      ∀ g h, θ (g, h) * (b g * b h) = b (g * h) * η (g, h) := by
  choose b hb using fun g => (U.project_eq _ _).mp ((t'.rightInv g).trans (t.rightInv g).symm)
  refine ⟨b, ?_, fun g => norm_factor (U.norm _) (U.norm _) (hb g), hb, ?_⟩
  · apply cancel_scalar (A := (1 : Module.End ℂ V)) (by intro v; rfl)
    simpa [t.one, t'.one, U.one] using (hb 1).symm
  · intro g h
    apply cancel_scalar (A := U.op (t.rep g) * U.op (t.rep h))
      (by intro v; simp only [Module.End.mul_apply, U.norm])
    have e := hθ g h
    rw [hb, hb, hb, hη, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
      smul_smul, mul_assoc] at e
    simp only [Units.val_mul]
    exact e.symm

end WeylAction

/-- The quotient by scalar operators and the normalized cocycle of each section. -/
theorem quotient : QuotientStatement.{u, v} := by
  intro W _ V _ _ _ U
  refine ⟨U.mem_scalarSubgroup, U.project_eq, U.representatives_nonempty, ?_⟩
  intro t
  obtain ⟨η, hη⟩ := WeylAction.exists_multiplier t
  exact ⟨t.span_eq, η, hη, fun _ => hη.unique, hη.norm, fun t' _ => hη.change t'⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
