import Langlands.Stabilization.TwistedElliptic.ConeFiniteness

/-! # The order of the total cohomology of a shifted pair -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.CoeffComplex

universe u

variable {Γ : Type u} [Group Γ] (D : CoeffComplex Γ)

/-- The first differential, with both coefficients placed in degree `-1`. -/
def firstOnOne : (degreeOne D.α).Map (degreeOne D.β) where
  a := 1
  b := D.f
  c := 1
  actA _ _ := rfl
  actB := D.naturalF
  actC _ _ := rfl
  squareF _ := map_one D.f
  squareG _ := rfl

/-- The first differential, with both coefficients placed in degree `-2`. -/
def firstOnTwo : (degreeTwo D.α).Map (degreeTwo D.β) where
  a := D.f
  b := 1
  c := 1
  actA := D.naturalF
  actB _ _ := rfl
  actC _ _ := rfl
  squareF _ := rfl
  squareG _ := rfl

variable [TopologicalSpace Γ] [Subsingleton D.C]

theorem ker_fromDegreeOne :
    D.fromDegreeOne.onH0.ker = D.firstOnOne.onH0.range := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    change D.classOf (D.fromDegreeOne.cycles c) = 1 at hx
    obtain ⟨⟨u, v⟩, huv⟩ := (QuotientGroup.eq_one_iff _).mp hx
    have hu (σ τ : Γ) : D.α σ (u τ) * u σ / u (σ * τ) = 1 :=
      congrFun (congrArg Prod.fst huv) (σ, τ)
    have hb (σ : Γ) : D.f (u σ) * D.β σ v / v = c.val.2.1 σ :=
      congrFun (congrArg (fun z => z.2.1) huv) σ
    let z : (degreeOne D.α).cycles :=
      ⟨(1, u, 1), IsLocallyConstant.one, u.isLocallyConstant, fun _ _ _ => rfl,
        fun σ τ => div_eq_iff_eq_mul.mp (hu σ τ), fun _ => rfl⟩
    refine ⟨(degreeOne D.α).classOf z, ?_⟩
    change QuotientGroup.mk _ = QuotientGroup.mk _
    rw [QuotientGroup.eq]
    refine ⟨(1, v), Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (funext fun σ => ?_) (Subsingleton.elim _ _))⟩
    change 1 * D.β σ v / v = (D.f (u σ))⁻¹ * c.val.2.1 σ
    rw [← hb, one_mul, mul_div_assoc, inv_mul_cancel_left]
  · rintro ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    change D.classOf (D.fromDegreeOne.cycles (D.firstOnOne.cycles c)) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨(⟨c.val.2.1, c.property.2.1⟩, 1), Prod.ext (funext fun p => ?_)
      (Prod.ext (funext fun σ => ?_) (Subsingleton.elim _ _))⟩
    · change D.α p.1 (c.val.2.1 p.2) * c.val.2.1 p.1 / c.val.2.1 (p.1 * p.2) = 1
      exact div_eq_iff_eq_mul.mpr (c.property.2.2.2.1 p.1 p.2)
    · change D.f (c.val.2.1 σ) * D.β σ 1 / 1 = D.f (c.val.2.1 σ)
      rw [map_one, mul_one, div_one]

theorem ker_toDegreeTwo :
    D.toDegreeTwo.onH0.ker = D.fromDegreeOne.onH0.range := by
  refine le_antisymm D.ker_toDegreeTwo_le ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
  change (degreeTwo D.α).classOf (D.toDegreeTwo.cycles (D.fromDegreeOne.cycles c)) = 1
  exact map_one (degreeTwo D.α).classOf

theorem ker_firstOnTwo :
    D.firstOnTwo.onH0.ker = D.toDegreeTwo.onH0.range := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    change (degreeTwo D.β).classOf (D.firstOnTwo.cycles c) = 1 at hx
    obtain ⟨⟨u, _⟩, hu⟩ := (QuotientGroup.eq_one_iff _).mp hx
    have h (σ τ : Γ) : D.β σ (u τ) * u σ / u (σ * τ) = D.f (c.val.1 (σ, τ)) :=
      congrFun (congrArg Prod.fst hu) (σ, τ)
    let z : D.cycles := ⟨(c.val.1, u, 1), c.property.1, u.isLocallyConstant,
      c.property.2.2.1, fun σ τ => div_eq_iff_eq_mul.mp (h σ τ),
      fun _ => Subsingleton.elim _ _⟩
    refine ⟨D.classOf z, ?_⟩
    change (degreeTwo D.α).classOf (D.toDegreeTwo.cycles z) = (degreeTwo D.α).classOf c
    exact congrArg (degreeTwo D.α).classOf (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)))
  · rintro ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    change (degreeTwo D.β).classOf (D.firstOnTwo.cycles (D.toDegreeTwo.cycles c)) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨(⟨c.val.2.1, c.property.2.1⟩, 1), Prod.ext (funext fun p => ?_)
      (Subsingleton.elim _ _)⟩
    exact div_eq_iff_eq_mul.mpr (c.property.2.2.2.1 p.1 p.2)

/-- Order comparison without any finiteness hypothesis in degree two. -/
theorem pair_card :
    Nat.card (H1 D.α) * Nat.card D.H0 =
      Nat.card D.firstOnOne.onH0.ker * Nat.card (H1 D.β) * Nat.card D.firstOnTwo.onH0.ker := by
  rw [← Subgroup.card_ker_mul_card_range D.firstOnOne.onH0,
    ← Subgroup.card_ker_mul_card_range D.toDegreeTwo.onH0,
    ← Subgroup.card_ker_mul_card_range D.fromDegreeOne.onH0,
    D.ker_fromDegreeOne, D.ker_toDegreeTwo, D.ker_firstOnTwo, mul_assoc, mul_assoc,
    mul_assoc]

omit [Subsingleton D.C] in
/-- Suppose `M` consists of the elements whose image in the cokernel is fixed,
and `I` of those admitting a fixed lift. Their index is the order of the kernel
in degree one. -/
theorem first_kernel_card (hd : D.DiscreteAction) (hf : Function.Injective D.f)
    (M : Subgroup D.B) (hM : ∀ b, b ∈ M ↔ ∀ σ, D.β σ b / b ∈ D.f.range)
    (I : Subgroup M) (hI : ∀ b : M, b ∈ I ↔
      ∃ a : D.A, ∀ σ, D.β σ (b.val / D.f a) = b.val / D.f a) :
    Nat.card D.firstOnOne.onH0.ker = I.index := by
  choose u hu using fun (b : M) (σ : Γ) =>
    MonoidHom.mem_range.mp ((hM _).mp b.property σ)
  have hz (b : M) : (degreeOne D.α).IsCycle (1, u b, 1) := by
    refine ⟨IsLocallyConstant.one, ?_, fun _ _ _ => rfl, ?_, fun _ => rfl⟩
    · apply IsLocallyConstant.desc (u b) D.f _ hf
      change IsLocallyConstant (fun σ => D.f (u b σ))
      simp only [hu]
      exact (hd.2.1 b.val).div (IsLocallyConstant.const _)
    · intro σ τ
      change D.α σ (u b τ) * u b σ = 1 * u b (σ * τ)
      apply hf
      rw [one_mul, map_mul, D.naturalF, hu, hu, hu, map_div, map_mul, div_mul_div_cancel]
      rfl
  let d : M →* (degreeOne D.α).cycles :=
    { toFun := fun b => ⟨_, hz b⟩
      map_one' := by
        refine Subtype.ext (Prod.ext (Subsingleton.elim _ _)
          (Prod.ext (funext fun σ => hf ?_) (Subsingleton.elim _ _)))
        change D.f (u 1 σ) = D.f 1
        rw [hu, Subgroup.coe_one, map_one, div_one, map_one]
      map_mul' := by
        intro b c
        refine Subtype.ext (Prod.ext (Subsingleton.elim _ _)
          (Prod.ext (funext fun σ => hf ?_) (Subsingleton.elim _ _)))
        change D.f (u (b * c) σ) = D.f (u b σ * u c σ)
        rw [hu, Subgroup.coe_mul, map_mul, map_mul, hu, hu, div_mul_div_comm] }
  let δ := (degreeOne D.α).classOf.comp d
  have hr : D.firstOnOne.onH0.ker = δ.range := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
      change (degreeOne D.β).classOf (D.firstOnOne.cycles c) = 1 at hx
      obtain ⟨⟨_, b⟩, h⟩ := (QuotientGroup.eq_one_iff _).mp hx
      have hb (σ : Γ) : D.β σ b / b = D.f (c.val.2.1 σ) := by
        have e : 1 * D.β σ b / b = D.f (c.val.2.1 σ) :=
          congrFun (congrArg (fun z => z.2.1) h) σ
        rwa [one_mul] at e
      let m : M := ⟨b, (hM b).mpr fun σ => ⟨_, (hb σ).symm⟩⟩
      refine ⟨m, congrArg (degreeOne D.α).classOf ?_⟩
      refine Subtype.ext (Prod.ext (Subsingleton.elim _ _)
        (Prod.ext (funext fun σ => hf ?_) (Subsingleton.elim _ _)))
      exact (hu m σ).trans (hb σ)
    · rintro ⟨b, rfl⟩
      change (degreeOne D.β).classOf (D.firstOnOne.cycles (d b)) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      refine ⟨(1, b.val), Prod.ext (Subsingleton.elim _ _)
        (Prod.ext (funext fun σ => ?_) (Subsingleton.elim _ _))⟩
      change 1 * D.β σ b.val / b.val = D.f (u b σ)
      rw [one_mul, hu]
  have hk : δ.ker = I := by
    ext b
    rw [hI]
    change (degreeOne D.α).classOf (d b) = 1 ↔ _
    rw [show (degreeOne D.α).classOf (d b) = QuotientGroup.mk (d b) from rfl,
      QuotientGroup.eq_one_iff]
    have equ (a : D.A) (σ : Γ) :
        D.β σ (b.val / D.f a) = b.val / D.f a ↔ D.α σ a / a = u b σ := by
      rw [← hf.eq_iff, map_div, map_div, D.naturalF, hu, div_eq_div_iff_mul_eq_mul,
        div_eq_div_iff_mul_eq_mul, eq_comm, mul_comm b.val]
    constructor
    · rintro ⟨⟨_, a⟩, h⟩
      refine ⟨a, fun σ => (equ a σ).mpr ?_⟩
      have e : 1 * D.α σ a / a = u b σ := congrFun (congrArg (fun z => z.2.1) h) σ
      rwa [one_mul] at e
    · rintro ⟨a, ha⟩
      refine ⟨(1, a), Prod.ext (Subsingleton.elim _ _)
        (Prod.ext (funext fun σ => ?_) (Subsingleton.elim _ _))⟩
      change 1 * D.α σ a / a = u b σ
      rw [one_mul, ← equ, ha]
  rw [hr, ← Subgroup.index_ker, hk]

end Langlands.Stabilization.TwistedElliptic.CoeffComplex
