import Langlands.Stabilization.Vanishing.LeviObstruction
import Langlands.Endoscopy.Weighted.EllipticParameters
import Langlands.Endoscopy.Weighted.PlacedFixedCenter

/-! # The action of the intersection of centres on global endoscopic parameters -/

noncomputable section
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Stabilization.Vanishing

variable {D C : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] {I : Type*}

/-- Restrict a based action to a decomposition subgroup. -/
def restrictDual (M : TorusPlacedDual D Γ) (H : Subgroup Γ) : TorusPlacedDual D H :=
  ⟨M.datum, M.placement, M.action.comp H.subtype⟩

theorem fixed_le_restrict (M : TorusPlacedDual D Γ) (H : Subgroup Γ) :
    M.fixed ≤ (restrictDual M H).fixed := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, ⟨hz.1, fun g => hz.2 g.val⟩, rfl⟩

namespace LeviCentres

variable (B : LeviCentres D Γ I)

abbrev joint := (⨅ i, B.central i : Subgroup (DualTorus D))

def classOf (z : B.joint) : B.quotient := QuotientGroup.mk z

/-- Local induced parameters over the fixed datum on the smallest Levi. -/
def localCoset (s : DualTorus D) (i : I) (H : Subgroup Γ) : LiftCoset (DualTorus D) where
  s := s
  fixedG := (restrictDual (B.mid i) H).fixed
  fixedM := (restrictDual B.small H).fixed
  fixed_le := by
    apply dualTorusPlacementStatement
    obtain ⟨e, he, hr, ha⟩ := B.midSmall i
    exact ⟨e, he, hr, fun g => ha g.val⟩

variable [Nonempty I]

/-- Full global parameter coset, before any ellipticity condition. -/
def params (s : DualTorus D) : LiftCoset (DualTorus D) where
  s := s
  fixedG := B.common
  fixedM := B.small.fixed
  fixed_le := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (B.common_le i).trans (B.central_le i)

/-- Projection to the local Levi, retaining the given semisimple element. -/
def projection (s : DualTorus D) (i : I) (H : Subgroup Γ) :
    LiftProjection (B.params s) (B.localCoset s i H) where
  τ := MonoidHom.id _
  ambient := (B.common_le i).trans (fixed_le_restrict _ H)
  levi := fixed_le_restrict _ H

end LeviCentres

/-- The map from the simply connected torus to the ambient torus, given
contravariantly on characters. It identifies the coroot sets and respects
the equations of the intermediate fixed centres. -/
structure LeviCover (A : LeviCentres C Γ I) (B : LeviCentres D Γ I) where
  p : D.Y →+ C.Y
  coroots : p '' Set.range D.datum.coroot = Set.range C.datum.coroot
  equivariant : ∀ g z, dualProjection p (dualAction C (A.action g).val z) =
    dualAction D (B.action g).val (dualProjection p z)
  equations : ∀ i, (B.mid i).placement.fixedEquations (B.mid i).action ≤
    ((A.mid i).placement.fixedEquations (A.mid i).action).comap p

/-- Representatives for the orbits meeting a finite set, with multiplicity
one and a sum formula for functions supported on that set. -/
def OrbitSum {Q X : Type*} [Fintype Q] (act : Q → X → X) (S : Finset X) : Prop :=
  ∃ T : Finset X, T ⊆ S ∧
    Set.InjOn (fun u : X × Q => act u.2 u.1) {u | u.1 ∈ T} ∧
    (∀ x ∈ S, ∃ y ∈ T, ∃ a, act a y = x) ∧
    ∀ f : X → ℂ, (∀ x, x ∉ S → f x = 0) → ∑ x ∈ S, f x = ∑ y ∈ T, ∑ a, f (act a y)

/-- The ordinary intersection acts freely within fibres. Its subgroup (9.3)
therefore gives full orbit sums, even with a finite support cutoff. -/
def LiftOrbitsStatement {C D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] {I : Type*}
    [Nonempty I] (A : LeviCentres C Γ I) (B : LeviCentres D Γ I) (P : LeviCover A B)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E →ₗ[ℝ] DualDirections D)
    (_hs : B.Splits E c) (s : DualTorus D) (H : I → Subgroup Γ) : Prop :=
  Finite B.quotient ∧ Finite A.quotient ∧
  ∃ j : A.quotient →* B.quotient, Function.Injective j ∧
    (∀ z : A.joint, ∃ y : B.joint, y.val = dualProjection P.p z.val ∧
      j (A.classOf z) = B.classOf y) ∧
  ∃ act : B.quotient → (B.params s).Lift → (B.params s).Lift,
    (∀ (y : B.joint) x, (act (B.classOf y) x).val = x.val * QuotientGroup.mk y.val) ∧
    (∀ x, act 1 x = x) ∧ (∀ a b x, act (a * b) x = act a (act b x)) ∧
    (∀ x, Function.Injective fun a => act a x) ∧
    (∀ a x i, (B.projection s i (H i)).project (act a x) = (B.projection s i (H i)).project x) ∧
    ∀ [Fintype A.quotient] (S : Finset (B.params s).Lift), OrbitSum (fun a => act (j a)) S

end Langlands.Stabilization.Vanishing
