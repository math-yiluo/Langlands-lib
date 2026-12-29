import Langlands.Stabilization.TwistedElliptic.TotalZero
import Mathlib.GroupTheory.Index

/-! # Finiteness of total degree zero for a two-term cone

For a complex `[A → B → C]` with `C` trivial, total degree zero sits in the exact
sequence `H¹(Γ,B) → H⁰ → H²(Γ,A) → H²(Γ,B)`. A quasi-section `B → A` of the
differential up to an `n`-th power puts the kernel of the last map inside the
`n`-torsion of `H²(Γ,A)`.
-/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

universe u

namespace CoeffComplex

variable {Γ : Type u} [Group Γ]

/-- The complex `[1 → B → 1]` with `B` in degree `-1`. -/
abbrev degreeOne {B : Type u} [CommGroup B] (β : Γ →* Monoid.End B) : CoeffComplex Γ where
  A := PUnit
  B := B
  C := PUnit
  α := 1
  β := β
  «γ» := 1
  f := 1
  g := 1
  naturalF _ _ := (map_one _).symm
  naturalG _ _ := rfl
  complex _ := rfl

/-- The complex `[A → 1 → 1]` with `A` in degree `-2`. -/
abbrev degreeTwo {A : Type u} [CommGroup A] (α : Γ →* Monoid.End A) : CoeffComplex Γ where
  A := A
  B := PUnit
  C := PUnit
  α := α
  β := 1
  «γ» := 1
  f := 1
  g := 1
  naturalF _ _ := rfl
  naturalG _ _ := rfl
  complex _ := rfl

variable [TopologicalSpace Γ]

/-- Continuous cohomology `H¹(Γ,B)` with locally constant cochains. -/
abbrev H1 {B : Type u} [CommGroup B] (β : Γ →* Monoid.End B) := (degreeOne β).H0

/-- Continuous cohomology `H²(Γ,A)` with locally constant cochains. -/
abbrev H2 {A : Type u} [CommGroup A] (α : Γ →* Monoid.End A) := (degreeTwo α).H0

variable (D : CoeffComplex Γ)

/-- Inclusion of `[1 → B → 1]` when the last term of `D` is trivial. -/
def fromDegreeOne [Subsingleton D.C] : (degreeOne D.β).Map D where
  a := 1
  b := MonoidHom.id _
  c := 1
  actA _ _ := (map_one _).symm
  actB _ _ := rfl
  actC _ _ := Subsingleton.elim _ _
  squareF _ := (map_one D.f).symm
  squareG _ := Subsingleton.elim _ _

/-- Projection to `[A → 1 → 1]`. -/
def toDegreeTwo : D.Map (degreeTwo D.α) where
  a := MonoidHom.id _
  b := 1
  c := 1
  actA _ _ := rfl
  actB _ _ := rfl
  actC _ _ := rfl
  squareF _ := rfl
  squareG _ := rfl

/-- A class with vanishing image in `H²(Γ,A)` comes from `H¹(Γ,B)`. -/
theorem ker_toDegreeTwo_le [Subsingleton D.C] :
    D.toDegreeTwo.onH0.ker ≤ D.fromDegreeOne.onH0.range := by
  intro x hx
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨⟨a, b, z⟩, ha, hb, hcoc, hbcoc, hlast⟩ := c
  rw [MonoidHom.mem_ker] at hx
  change (QuotientGroup.mk _ : (degreeTwo D.α).H0) = 1 at hx
  rw [QuotientGroup.eq_one_iff] at hx
  obtain ⟨⟨u, v⟩, huv⟩ := hx
  have hu : ∀ p : Γ × Γ, D.α p.1 (u p.2) * u p.1 / u (p.1 * p.2) = a p := fun p =>
    congrFun (congrArg Prod.fst huv) p
  let b' : Γ → D.B := fun σ => b σ / D.f (u σ)
  have hb' : (degreeOne D.β).IsCycle (fun _ => PUnit.unit, b', PUnit.unit) := by
    refine ⟨IsLocallyConstant.const _, hb.div (u.isLocallyConstant.comp _),
      fun _ _ _ => rfl, ?_, fun _ => rfl⟩
    intro σ τ
    have h : D.β σ (b τ) * b σ = D.f (a (σ, τ)) * b (σ * τ) := hbcoc σ τ
    have hu' : a (σ, τ) = D.α σ (u τ) * u σ / u (σ * τ) := (hu (σ, τ)).symm
    rw [hu', map_div, map_mul, D.naturalF] at h
    change D.β σ (b τ / D.f (u τ)) * (b σ / D.f (u σ)) =
      1 * (b (σ * τ) / D.f (u (σ * τ)))
    rw [map_div, div_mul_div_comm, h, one_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    simp only [mul_comm, mul_left_comm, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, one_mul]
  refine ⟨QuotientGroup.mk ⟨_, hb'⟩, ?_⟩
  change QuotientGroup.mk _ = QuotientGroup.mk _
  rw [QuotientGroup.eq]
  refine ⟨(u, 1), ?_⟩
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) (Subsingleton.elim _ _))
  · exact (hu p).trans (by simp [Map.cycles, Map.triples, fromDegreeOne])
  · change D.f (u p) * D.β p 1 / 1 = (b p / D.f (u p))⁻¹ * b p
    rw [map_one, mul_one, div_one, inv_div, div_mul_cancel]

/-- Classes in the image in `H²(Γ,A)` are killed by `n` when a quasi-section
`g : B → A` satisfies `g ∘ f = (·)^n`. -/
theorem pow_toDegreeTwo_eq_one {n : ℕ} (g : D.B →* D.A)
    (hg : ∀ σ y, g (D.β σ y) = D.α σ (g y)) (hgf : ∀ x, g (D.f x) = x ^ n) (x : D.H0) :
    D.toDegreeTwo.onH0 x ^ n = 1 := by
  induction x using QuotientGroup.induction_on with
  | _ c =>
  obtain ⟨⟨a, b, z⟩, ha, hb, hcoc, hbcoc, -⟩ := c
  rw [← map_pow]
  change (QuotientGroup.mk _ : (degreeTwo D.α).H0) = 1
  rw [QuotientGroup.eq_one_iff]
  refine ⟨(⟨g ∘ b, hb.comp g⟩, 1), ?_⟩
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun _ => rfl) rfl)
  · obtain ⟨σ, τ⟩ := p
    have h := congrArg g (hbcoc σ τ)
    rw [map_mul, map_mul, hg, hgf] at h
    change D.α σ (g (b τ)) * g (b σ) / g (b (σ * τ)) = (a (σ, τ)) ^ n
    rw [h, mul_div_cancel_right]

/-- Total degree zero of `[A → B → 1]` is finite when `H¹(Γ,B)` and the
`n`-torsion of `H²(Γ,A)` are finite and `B → A` inverts `f` up to `n`. -/
theorem finite_H0_of_quasiSection [Subsingleton D.C] {n : ℕ} (g : D.B →* D.A)
    (hg : ∀ σ y, g (D.β σ y) = D.α σ (g y)) (hgf : ∀ x, g (D.f x) = x ^ n)
    (h1 : Finite (H1 D.β)) (h2 : Finite {x : H2 D.α // x ^ n = 1}) : Finite D.H0 := by
  rw [D.toDegreeTwo.onH0.finite_iff_finite_ker_range]
  constructor
  · have : Finite D.fromDegreeOne.onH0.range :=
      Finite.of_surjective _ D.fromDegreeOne.onH0.rangeRestrict_surjective
    exact Finite.of_injective _ (Subgroup.inclusion_injective D.ker_toDegreeTwo_le)
  · refine Finite.of_injective
      (fun y : D.toDegreeTwo.onH0.range => (⟨y.1, ?_⟩ : {x : H2 D.α // x ^ n = 1})) ?_
    · obtain ⟨x, hx⟩ := y.2
      rw [← hx]
      exact D.pow_toDegreeTwo_eq_one g hg hgf x
    · intro y y' h
      exact Subtype.ext (congrArg (fun w : {x : H2 D.α // x ^ n = 1} => w.val) h)

end CoeffComplex

end Langlands.Stabilization.TwistedElliptic
