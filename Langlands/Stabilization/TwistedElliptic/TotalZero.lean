import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Total degree zero in continuous cohomology of a three-term complex

The coefficient groups are written multiplicatively. Positive-degree
cochains with discrete coefficients are locally constant.
-/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- A complex in degrees `-2,-1,0` with an action by cochain maps. -/
structure CoeffComplex (Γ : Type u) [Group Γ] where
  A : Type u
  B : Type u
  C : Type u
  [commA : CommGroup A]
  [commB : CommGroup B]
  [commC : CommGroup C]
  α : Γ →* Monoid.End A
  β : Γ →* Monoid.End B
  γ : Γ →* Monoid.End C
  f : A →* B
  g : B →* C
  naturalF : ∀ σ x, f (α σ x) = β σ (f x)
  naturalG : ∀ σ y, g (β σ y) = γ σ (g y)
  complex : ∀ x, g (f x) = 1

attribute [instance] CoeffComplex.commA CoeffComplex.commB CoeffComplex.commC

namespace CoeffComplex

variable {Γ : Type u} [Group Γ] (D : CoeffComplex Γ)

/-- The ambient group in which the cocycle equations are tested. -/
abbrev Triples := (Γ × Γ → D.A) × (Γ → D.B) × D.C

/-- Equivariant homomorphisms commuting with both differentials. -/
structure Map (E : CoeffComplex Γ) where
  a : D.A →* E.A
  b : D.B →* E.B
  c : D.C →* E.C
  actA : ∀ σ x, a (D.α σ x) = E.α σ (a x)
  actB : ∀ σ x, b (D.β σ x) = E.β σ (b x)
  actC : ∀ σ x, c (D.γ σ x) = E.γ σ (c x)
  squareF : ∀ x, b (D.f x) = E.f (a x)
  squareG : ∀ x, c (D.g x) = E.g (b x)

variable [TopologicalSpace Γ]

/-- Continuity of the actions for the discrete coefficient topologies. -/
def DiscreteAction : Prop :=
  (∀ x, IsLocallyConstant fun σ => D.α σ x) ∧
  (∀ y, IsLocallyConstant fun σ => D.β σ y) ∧
  (∀ z, IsLocallyConstant fun σ => D.γ σ z)

/-- Inhomogeneous equations `∂a = 1`, `∂b = f a` and `∂c = g b`. -/
def IsCycle (x : D.Triples) : Prop :=
  IsLocallyConstant x.1 ∧ IsLocallyConstant x.2.1 ∧
  (∀ σ τ υ, D.α σ (x.1 (τ,υ)) * x.1 (σ,τ * υ) = x.1 (σ * τ,υ) * x.1 (σ,τ)) ∧
  (∀ σ τ, D.β σ (x.2.1 τ) * x.2.1 σ = D.f (x.1 (σ,τ)) * x.2.1 (σ * τ)) ∧
  (∀ σ, D.γ σ x.2.2 = D.g (x.2.1 σ) * x.2.2)

/-- Total cocycles, as a subgroup of the ambient triples. -/
def cycles : Subgroup D.Triples where
  carrier := {x | D.IsCycle x}
  one_mem' := by
    refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩ <;> simp
  mul_mem' := by
    rintro x y ⟨xa, xb, ha, hb, hc⟩ ⟨ya, yb, ka, kb, kc⟩
    refine ⟨xa.mul ya, xb.mul yb, ?_, ?_, ?_⟩
    · intro σ τ υ
      simp only [Prod.fst_mul, Pi.mul_apply, map_mul]
      rw [mul_mul_mul_comm, ha, ka, mul_mul_mul_comm]
    · intro σ τ
      simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul]
      rw [mul_mul_mul_comm, hb, kb, mul_mul_mul_comm]
    · intro σ
      simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul, hc, kc]
      exact mul_mul_mul_comm _ _ _ _
  inv_mem' := by
    rintro x ⟨xa, xb, ha, hb, hc⟩
    refine ⟨xa.inv, xb.inv, ?_, ?_, ?_⟩
    · intro σ τ υ
      simpa [mul_comm] using congrArg Inv.inv (ha σ τ υ)
    · intro σ τ
      simpa [mul_comm] using congrArg Inv.inv (hb σ τ)
    · intro σ
      simpa [mul_comm] using congrArg Inv.inv (hc σ)

/-- The total differential of `(u,v)` is `(∂u, f(u) ∂v, g(v))`. -/
def boundary : LocallyConstant Γ D.A × D.B →* D.Triples where
  toFun x :=
    (fun p => D.α p.1 (x.1 p.2) * x.1 p.1 / x.1 (p.1 * p.2),
     fun σ => D.f (x.1 σ) * D.β σ x.2 / x.2,
     D.g x.2)
  map_one' := by ext <;> simp
  map_mul' := by
    intro x y
    ext <;> simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

/-- For discrete actions the boundary homomorphism lands in continuous cycles. -/
def toCycles [IsTopologicalGroup Γ] (h : D.DiscreteAction) :
    LocallyConstant Γ D.A × D.B →* D.cycles :=
  D.boundary.codRestrict D.cycles (by
    rintro ⟨u,v⟩
    have hu := u.isLocallyConstant
    have hα : IsLocallyConstant (fun p : Γ × Γ => D.α p.1 (u p.2)) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro p
      filter_upwards [(hu.comp_continuous (continuous_snd (X := Γ))).eventually_eq p,
        ((h.1 (u p.2)).comp_continuous (continuous_fst (Y := Γ))).eventually_eq p]
        with q hq hσ
      change u q.2 = u p.2 at hq
      rw [hq]
      exact hσ
    change D.IsCycle (D.boundary (u,v))
    refine ⟨(hα.mul (hu.comp_continuous continuous_fst)).div (hu.comp_continuous continuous_mul),
      ((hu.comp D.f).mul (h.2.1 v)).div (IsLocallyConstant.const v), ?_, ?_, ?_⟩
    · intro σ τ υ
      simp [boundary, map_mul, mul_assoc, mul_comm, mul_left_comm,
        div_eq_mul_inv]
    · intro σ τ
      simp [boundary, D.naturalF, map_mul, mul_assoc, mul_comm,
        mul_left_comm, div_eq_mul_inv]
    · intro σ
      simp [boundary, D.naturalG, D.complex])

/-- Boundaries inside the subgroup of continuous cycles. -/
def boundaries : Subgroup D.cycles := D.boundary.range.comap D.cycles.subtype

/-- Continuous hypercohomology in degree zero for discrete actions. -/
abbrev H0 := D.cycles ⧸ D.boundaries

/-- The class of a total cocycle. -/
def classOf : D.cycles →* D.H0 := QuotientGroup.mk' D.boundaries

/-- Send invariant elements in the last term to classes of `(1,1,z)`. -/
def edge {P : Type u} [CommGroup P] (j : P →* D.C) (hj : ∀ σ x, D.γ σ (j x) = j x) :
    P →* D.H0 :=
  D.classOf.comp
    ({ toFun := fun x => ⟨(1,1,j x), by
         refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩ <;> simp [hj]⟩
       map_one' := by apply Subtype.ext; simp
       map_mul' := by intros; apply Subtype.ext; simp } : P →* D.cycles)

namespace Map

variable {D E : CoeffComplex Γ} (φ : D.Map E)

/-- Apply a cochain map componentwise. -/
def triples : D.Triples →* E.Triples where
  toFun x := (φ.a ∘ x.1, φ.b ∘ x.2.1, φ.c x.2.2)
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp

/-- The induced homomorphism on continuous cocycles. -/
def cycles : D.cycles →* E.cycles :=
  (φ.triples.comp D.cycles.subtype).codRestrict E.cycles (by
    rintro ⟨x, xa, xb, ha, hb, hc⟩
    change E.IsCycle (φ.a ∘ x.1, φ.b ∘ x.2.1, φ.c x.2.2)
    refine ⟨xa.comp _, xb.comp _, ?_, ?_, ?_⟩
    · intro σ τ υ
      simpa only [map_mul, φ.actA, Function.comp_apply] using congrArg φ.a (ha σ τ υ)
    · intro σ τ
      simpa only [map_mul, φ.actB, φ.squareF, Function.comp_apply] using congrArg φ.b (hb σ τ)
    · intro σ
      simpa only [map_mul, φ.actC, φ.squareG, Function.comp_apply] using congrArg φ.c (hc σ))

/-- The homomorphism on total degree-zero classes. -/
def onH0 : D.H0 →* E.H0 :=
  QuotientGroup.map D.boundaries E.boundaries φ.cycles (by
    intro x hx
    change ∃ y, D.boundary y = x.val at hx
    obtain ⟨⟨u, v⟩, h⟩ := hx
    change ∃ y, E.boundary y = φ.triples x.val
    refine ⟨(u.map φ.a, φ.b v), ?_⟩
    rw [← h]
    ext <;> simp [boundary, triples, φ.actA, φ.actB, φ.squareF, φ.squareG])

end Map

end CoeffComplex

end Langlands.Stabilization.TwistedElliptic
