import Langlands.Stabilization.TwistedElliptic.TotalZero

/-! # Pullback squares of two-term coefficient complexes -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.CoeffComplex

universe u

variable {Γ : Type u} [Group Γ] {D E : CoeffComplex Γ} (φ : D.Map E)

/-- The first term is the pullback of the second term and the first term downstairs. -/
structure Map.CartesianPair : Prop where
  ext : ∀ {x y}, φ.a x = φ.a y → D.f x = D.f y → x = y
  lift : ∀ x y, E.f x = φ.b y → ∃ z, φ.a z = x ∧ D.f z = y

variable [TopologicalSpace Γ]

omit [TopologicalSpace Γ] in
private theorem lc_lift {X : Type u} [TopologicalSpace X] (h : φ.CartesianPair)
    (a : X → D.A) (ha : IsLocallyConstant (fun p => φ.a (a p)))
    (hf : IsLocallyConstant (fun p => D.f (a p))) : IsLocallyConstant a := by
  refine IsLocallyConstant.desc a (fun z => (φ.a z,D.f z)) (ha.prodMk hf) ?_
  exact fun _ _ e => h.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

variable [Subsingleton D.C] [Subsingleton E.C] [IsTopologicalGroup Γ]

omit [IsTopologicalGroup Γ] [Subsingleton E.C] in
private theorem cycle_ext (h : φ.CartesianPair) (x y : D.cycles)
    (ha : ∀ p, φ.a (x.val.1 p) = φ.a (y.val.1 p)) (hb : x.val.2.1 = y.val.2.1) :
    x = y := by
  apply Subtype.ext
  refine Prod.ext (funext ?_) (Prod.ext hb (Subsingleton.elim _ _))
  rintro ⟨σ, τ⟩
  apply h.ext (ha _)
  apply mul_right_cancel (b := x.val.2.1 (σ * τ))
  rw [← x.property.2.2.2.1, hb, y.property.2.2.2.1]

/-- A cartesian map in degrees `-2,-1`, surjective in degree `-1`, induces
an isomorphism on total degree-zero classes when both degree-zero terms vanish. -/
theorem Map.bijective_of_cartesianPair (h : φ.CartesianPair) (hd : D.DiscreteAction)
    (hb : Function.Surjective φ.b) : Function.Bijective φ.onH0 := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro w hw
    induction w using QuotientGroup.induction_on with
    | H x =>
    have e := (QuotientGroup.eq_one_iff (φ.cycles x)).mp hw
    change ∃ z, E.boundary z = φ.triples x.val at e
    obtain ⟨⟨u,v⟩, huv⟩ := e
    obtain ⟨y,rfl⟩ := hb v
    have hx (σ) : E.f (u σ) = φ.b (x.val.2.1 σ * y / D.β σ y) := by
      have he : E.f (u σ) * E.β σ (φ.b y) / φ.b y = φ.b (x.val.2.1 σ) :=
        congrFun (congrArg (fun t => t.2.1) huv) σ
      rw [map_div, map_mul, φ.actB, ← he, div_mul_cancel, mul_div_cancel_right]
    choose a ha hf using fun σ => h.lift _ _ (hx σ)
    have hl : IsLocallyConstant a := by
      apply lc_lift φ h
      · simp only [ha]; exact u.isLocallyConstant
      · simp only [hf]; exact (x.property.2.1.mul (IsLocallyConstant.const y)).div (hd.2.1 y)
    let z : LocallyConstant Γ D.A × D.B := (⟨a,hl⟩,y)
    have hz : D.toCycles hd z = x := by
      apply cycle_ext φ h
      · rintro ⟨σ,τ⟩
        change φ.a (D.α σ (a τ) * a σ / a (σ * τ)) = _
        simp only [map_div, map_mul, φ.actA, ha]
        exact congrFun (congrArg (fun t => t.1) huv) (σ,τ)
      · funext σ
        change D.f (a σ) * D.β σ y / y = _
        rw [hf, div_mul_cancel, mul_div_cancel_right]
    exact (QuotientGroup.eq_one_iff x).mpr ⟨z, congrArg Subtype.val hz⟩
  · intro w
    induction w using QuotientGroup.induction_on with
    | H x =>
    let b := Function.surjInv hb ∘ x.val.2.1
    have hl : IsLocallyConstant b := x.property.2.1.comp _
    have hb' (σ) : φ.b (b σ) = x.val.2.1 σ := Function.surjInv_eq hb _
    have hx (p : Γ × Γ) : E.f (x.val.1 p) =
        φ.b (D.β p.1 (b p.2) * b p.1 / b (p.1 * p.2)) := by
      rw [map_div, map_mul, φ.actB, hb', hb', hb', x.property.2.2.2.1, mul_div_cancel_right]
    choose a ha hf using fun p => h.lift _ _ (hx p)
    have hβ : IsLocallyConstant (fun p : Γ × Γ => D.β p.1 (b p.2)) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro p
      filter_upwards [(hl.comp_continuous (continuous_snd (X := Γ))).eventually_eq p,
        ((hd.2.1 (b p.2)).comp_continuous (continuous_fst (Y := Γ))).eventually_eq p]
        with q hq hσ
      change b q.2 = b p.2 at hq
      rw [hq]
      exact hσ
    have hy : D.IsCycle (a,b,1) := by
      refine ⟨lc_lift φ h a ?_ ?_, hl, ?_, fun σ τ => div_eq_iff_eq_mul.mp (hf (σ,τ)).symm,
        fun _ => Subsingleton.elim _ _⟩
      · simp only [ha]; exact x.property.1
      · simp only [hf]
        exact (hβ.mul (hl.comp_continuous continuous_fst)).div (hl.comp_continuous continuous_mul)
      · intro σ τ υ
        apply h.ext
        · simp only [map_mul, φ.actA, ha]; exact x.property.2.2.1 σ τ υ
        · simp only [map_mul, D.naturalF, hf, map_div, mul_assoc]
          simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    let y : D.cycles := ⟨(a,b,1),hy⟩
    refine ⟨D.classOf y, congrArg E.classOf ?_⟩
    apply Subtype.ext
    exact Prod.ext (funext ha) (Prod.ext (funext hb') (Subsingleton.elim _ _))

end Langlands.Stabilization.TwistedElliptic.CoeffComplex
