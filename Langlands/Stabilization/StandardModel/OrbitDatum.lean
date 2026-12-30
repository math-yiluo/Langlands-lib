import Langlands.Stabilization.StandardModel.OrbitComponents
import Langlands.Stabilization.StandardModel.EllipticClasses
import Langlands.Stabilization.StandardModel.EndoscopicRegrouping

/-! # The endoscopic orbit associated with a full centralizer diagram -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Coefficient EllipticClasses EndoscopicRegrouping OrbitComponents
universe v w

/-- The outer action and the barred endoscopic quotient for one representative. -/
structure OrbitDatum {n : ℕ} (G : Subgroup (ComplexGL n)) (s : ComplexGL n) where
  J : Subgroup (ComplexGL n)
  le : J ≤ CommutingPair.full G s
  connected : neutral (CommutingPair.full G s) ≤ J
  Out : Type w
  [group : Group Out]
  [finite : Fintype Out]
  map : CommutingPair.full G s →* Out
  kernel : map.ker = J.subgroupOf (CommutingPair.full G s)
  Z : Subgroup (ComplexGL n)
  Q : Barred J Z
  [finiteCentre : Finite Q.proj.ker]

attribute [instance] OrbitDatum.group OrbitDatum.finite OrbitDatum.finiteCentre

namespace OrbitDatum
variable {n : ℕ} {S Z : Subgroup (ComplexGL n)} {B : Barred S Z} {I : Type} [Group I]
    {s : B.group} (D : OrbitDatum.{w} B.group s.val) (e : I ≃* B.Components)

/-- The three index calculations required for an orbit. -/
structure Indices : Prop where
  outer : Nat.card D.map.range = (project D.le).range.index
  stabilizer : Nat.card (stab e s) = (project (CommutingPair.le B.group s.val)).range.index
  components : componentOrder D.Q.group = (centre D.le D.Q).range.index

/-- Keep the groups and maps of the diagram in the coefficient formula. -/
def orbit (h : D.Indices (s := s) e) : Orbit.{w} I where
  Out := D.Out
  outer := D.map.range
  C := OrbitCount.Components (CommutingPair.full B.group s.val)
  cFinite := FiniteComponents.finite (CommutingPair.algebraic B.reductive.1 _)
  A := (project D.le).range
  T := (project (CommutingPair.le B.group s.val)).range
  Z := D.Q.proj.ker
  centre := centre D.le D.Q
  stab := stab e s
  outer_order := h.outer
  stab_order := h.stabilizer
  dim := D.Q.m
  H := D.Q.group
  components := h.components

end OrbitDatum

/-- Realize the orbit groups, split the full classes and compare connected
quotients at every representative, allowing a central translation. -/
def OrbitDatumStatement : Prop :=
  ∀ {n : ℕ} {S Z : Subgroup (ComplexGL n)} (B : Barred S Z) {I : Type} [Group I]
    (e : I ≃* B.Components) (R : I → Finset (ComplexGL B.m)),
    (∀ x, EllReps B.group (B.component (e x)) (R x)) →
    ∀ {Y : Type v} (s : Y → B.group), FullReps B.group s →
    ∀ D : ∀ y, OrbitDatum.{w} B.group (s y).val,
    ∃ (h : ∀ y, (D y).Indices (s := s y) e)
      (E : Classes R (fun y => (D y).orbit e (h y))),
      ∀ y c, ∃ a : B.group, coset e (s y) a = c ∧
        a.val * (s y).val * a.val⁻¹ = (E ⟨y,c⟩).2.val ∧
        ∀ z : ComplexGL B.m, (∀ g ∈ neutral B.group, g * z = z * g) →
          QuotientAt ((D y).orbit e (h y)) (cent B.group (z * (E ⟨y,c⟩).2.val))

end Langlands.Stabilization.StandardModel
