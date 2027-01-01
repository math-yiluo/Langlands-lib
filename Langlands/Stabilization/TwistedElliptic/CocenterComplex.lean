import Langlands.Stabilization.TwistedElliptic.TotalZero

/-! # Projecting an exact pair onto its cokernel in continuous cohomology -/

noncomputable section
universe u

namespace Langlands.Stabilization.TwistedElliptic.CocenterIntegration

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {D E : CoeffComplex Γ} [Subsingleton D.C] [Subsingleton E.A] [Subsingleton E.C]

omit [IsTopologicalGroup Γ] in
private theorem cycle_ext (hf : Function.Injective D.f) (x y : D.cycles)
    (h : x.val.2.1 = y.val.2.1) : x = y := by
  apply Subtype.ext
  refine Prod.ext (funext ?_) (Prod.ext h (Subsingleton.elim _ _))
  rintro ⟨σ, τ⟩
  apply hf
  apply mul_right_cancel (b := x.val.2.1 (σ * τ))
  rw [← x.property.2.2.2.1, h, y.property.2.2.2.1]

private theorem lift_cycle (hd : D.DiscreteAction) (hf : Function.Injective D.f)
    (b : Γ → D.B) (hb : IsLocallyConstant b)
    (h : ∀ σ τ, D.β σ (b τ) * b σ / b (σ * τ) ∈ D.f.range) :
    ∃ x : D.cycles, x.val.2.1 = b := by
  choose a ha using fun p : Γ × Γ => MonoidHom.mem_range.mp (h p.1 p.2)
  have hβ : IsLocallyConstant (fun p : Γ × Γ => D.β p.1 (b p.2)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    filter_upwards [(hb.comp_continuous (continuous_snd (X := Γ))).eventually_eq p,
      ((hd.2.1 (b p.2)).comp_continuous (continuous_fst (Y := Γ))).eventually_eq p]
      with q hq hσ
    change b q.2 = b p.2 at hq
    rw [hq]
    exact hσ
  refine ⟨⟨(a,b,1), ?_⟩, rfl⟩
  change D.IsCycle (a,b,1)
  refine ⟨?_, hb, ?_, fun σ τ => (div_eq_iff_eq_mul.mp (ha (σ,τ)).symm),
    fun _ => Subsingleton.elim _ _⟩
  · refine IsLocallyConstant.desc a D.f ?_ hf
    change IsLocallyConstant (fun p => D.f (a p))
    simp only [ha]
    exact (hβ.mul (hb.comp_continuous continuous_fst)).div (hb.comp_continuous continuous_mul)
  · intro σ τ υ
    apply hf
    simp only [map_mul, D.naturalF, ha, map_div, mul_assoc]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- For a complex concentrated in degrees `-2,-1`, an injection in degree `-2`
with cokernel `E.B` can be replaced by that cokernel in degree `-1`. -/
theorem project_bijective (φ : D.Map E) (hd : D.DiscreteAction)
    (hf : Function.Injective D.f) (hb : Function.Surjective φ.b)
    (he : ∀ z, φ.b z = 1 ↔ z ∈ D.f.range) : Function.Bijective φ.onH0 := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro w hw
    induction w using QuotientGroup.induction_on with
    | H x =>
    have h := (QuotientGroup.eq_one_iff (φ.cycles x)).mp hw
    change ∃ z, E.boundary z = φ.triples x.val at h
    obtain ⟨⟨u,v⟩, huv⟩ := h
    obtain ⟨y,rfl⟩ := hb v
    have hx (σ) : x.val.2.1 σ * y / D.β σ y ∈ D.f.range := by
      have e : E.f (u σ) * E.β σ (φ.b y) / φ.b y = φ.b (x.val.2.1 σ) :=
        congrFun (congrArg (fun t => t.2.1) huv) σ
      rw [Subsingleton.elim (u σ) 1, map_one, one_mul] at e
      rw [← he, map_div, map_mul, φ.actB, ← e, div_mul_cancel, div_self']
    choose a ha using fun σ => MonoidHom.mem_range.mp (hx σ)
    have hl : IsLocallyConstant a := by
      refine IsLocallyConstant.desc a D.f ?_ hf
      change IsLocallyConstant (fun σ => D.f (a σ))
      simp only [ha]
      exact (x.property.2.1.mul (IsLocallyConstant.const y)).div (hd.2.1 y)
    let z : LocallyConstant Γ D.A × D.B := (⟨a,hl⟩,y)
    have e : D.toCycles hd z = x := by
      apply cycle_ext hf
      funext σ
      change D.f (a σ) * D.β σ y / y = _
      rw [ha, div_mul_cancel, mul_div_cancel_right]
    exact (QuotientGroup.eq_one_iff x).mpr ⟨z, congrArg Subtype.val e⟩
  · intro w
    induction w using QuotientGroup.induction_on with
    | H x =>
    let b := Function.surjInv hb ∘ x.val.2.1
    have hb' (σ) : φ.b (b σ) = x.val.2.1 σ := Function.surjInv_eq hb _
    have h (σ τ) : D.β σ (b τ) * b σ / b (σ * τ) ∈ D.f.range := by
      rw [← he, map_div, map_mul, φ.actB, hb', hb', hb', x.property.2.2.2.1,
        Subsingleton.elim (x.val.1 (σ,τ)) 1, map_one, one_mul, div_self']
    obtain ⟨y,hy⟩ := lift_cycle hd hf b (x.property.2.1.comp _) h
    refine ⟨D.classOf y, congrArg E.classOf ?_⟩
    apply Subtype.ext
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext ?_) (Subsingleton.elim _ _))
    intro σ
    change φ.b (y.val.2.1 σ) = _
    rw [hy, hb']

end Langlands.Stabilization.TwistedElliptic.CocenterIntegration
