import Langlands.Stabilization.TwistedElliptic.MarkedComplex
import Langlands.Endoscopy.Principal.TorusComplex

/-! # The total cocycle of two marked matrix data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Multiplicative Endoscopy.Principal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

variable {F : Type} [Field F] {L : QuasiSplitChart F} {W : Type u} [Group W]
local notation "Γ" => Gal(AlgebraicClosure F/F)

namespace TorusDual

variable (S : CommGroupScheme (Spec (CommRingCat.of F)))

theorem action_mul (σ τ : Γ) (z : Points S) :
    action S (σ * τ) z = action S σ (action S τ z) := by
  refine MonoidHom.ext fun v => ?_
  change z (ofAdd (Adelic.latticeAction S (σ * τ)⁻¹ v.toAdd)) =
    z (ofAdd (Adelic.latticeAction S τ⁻¹ (Adelic.latticeAction S σ⁻¹ v.toAdd)))
  rw [mul_inv_rev, map_mul, Module.End.mul_apply]

theorem action_one (z : Points S) : action S 1 z = z := by
  refine MonoidHom.ext fun v => ?_
  change z (ofAdd (Adelic.latticeAction S (1 : Γ)⁻¹ v.toAdd)) = z v
  rw [inv_one, map_one]
  rfl

/-- The action on the dual torus, as a representation by group automorphisms. -/
def representation : Γ →* MulAut (Points S) where
  toFun σ :=
    { action S σ with
      invFun := action S σ⁻¹
      left_inv := fun z => (action_mul S σ⁻¹ σ z).symm.trans (by rw [inv_mul_cancel, action_one])
      right_inv := fun z => (action_mul S σ σ⁻¹ z).symm.trans (by rw [mul_inv_cancel, action_one]) }
  map_one' := MulEquiv.ext (action_one S)
  map_mul' σ τ := MulEquiv.ext (action_mul S σ τ)

variable {S} {R : CommGroupScheme (Spec (CommRingCat.of F))} [TopologicalSpace W]

/-- Complex dual to `R → S`, with continuity in every cocharacter coordinate. -/
def weilComplex (p : W →* Γ) (f : R.toGrp ⟶ S.toGrp) :
    TorusComplex W (Points S) (Points R) where
  act₀ := (representation S).comp p
  act₁ := (representation R).comp p
  d := pull f
  equivariant w z := pull_action f (p w) z
  regular u := ∀ t, Continuous fun w => u w t

variable (T : EndoscopicTorus L)

/-- The cochains in degrees one and zero, with the convention `d a = b⁻¹ σ(b)`. -/
def relativePair (d : Points T.R.T) (u : W → Points T.R.T) :
    (W → Points T.R.V) × Points T.R.Tsc :=
  (fun w => pull T.image (u w), (pull T.R.r d)⁻¹)

end TorusDual

namespace MatrixPairing

open TorusDual Elliptic.DualRealization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

variable [NumberField F] [TopologicalSpace W] {A A' : EllipticEndoscopy L}
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  {x : ComplexGL B.n} {e : A.Mark ≅ A'.Mark}

private theorem compare_commutators {G : Type*} [Group G] {s t g h x a b d u : G}
    (hg : s * g * s⁻¹ = a * g) (hh : t * h * t⁻¹ = b * h)
    (hx : x * a = a * x) (hd : d = x * s * x⁻¹ * t⁻¹) (hu : u = x * g * x⁻¹ * h⁻¹) :
    d * (t * u * t⁻¹) * b = a * (u * (h * d * h⁻¹)) := by
  have hb : b = t * h * t⁻¹ * h⁻¹ := by rw [hh, mul_inv_cancel_right]
  rw [hd,hu,hb]
  calc
    _ = x * (s * g * s⁻¹) * s * x⁻¹ * t⁻¹ * h⁻¹ := by group
    _ = _ := by rw [hg, ← mul_assoc x a, hx]; group

private theorem central_lift {a : ComplexGL B.n} (ha : a ∈ center B.toMatrixLGroup) :
    ∃ t : Points A'.E.torus.R.T, pull A'.E.torus.R.r t = 1 ∧ Q.fullMark t = a := by
  obtain ⟨t,h,e⟩ := (Q.ambient.central L.quasiSplit.isConnectedReductive
    A'.E.torus.choice a).mp ha
  exact ⟨t,(sc_iff _ _).mp h,e⟩

private theorem dual_identity {G : Type*} [CommGroup G] {d s u t : G}
    (h : d * t * 1 = 1 * (u * s)) : u * t⁻¹ = (d⁻¹)⁻¹ * s⁻¹ := by
  rw [mul_one, one_mul] at h
  rw [inv_inv]
  calc
    _ = u * s * (t * s)⁻¹ := by simp [mul_inv_rev, ← mul_assoc]
    _ = _ := by rw [← h, mul_comm t s, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

set_option maxHeartbeats 600000 in
/-- The twist difference and the Weil difference satisfy the second cocycle equation. -/
theorem restrict_compatible (hQ : Q.AmbientMarking) (hx : x ∈ B.dual)
    {d u : Points A'.E.torus.R.T} {w : W} (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹)
    (hu : Q.IsWeilDifference U x w u) :
    pull (A'.E.torus.R.r ≫ A'.E.torus.R.v) (pull A'.E.torus.image u) =
      ((pull A'.E.torus.R.r d)⁻¹)⁻¹ *
        action A'.E.torus.R.Tsc (Q.projection w) (pull A'.E.torus.R.r d)⁻¹ := by
  let T := A'.E.torus
  obtain ⟨g,h,hg,hh,ha,hu⟩ := hu
  obtain ⟨a,ha₀,ha₁⟩ := Q.central_lift (U.isCocycle.2.1 w)
  obtain ⟨c,hc₀,hc₁⟩ := Q.central_lift (V.isCocycle.2.1 w)
  have hg' : U.s * g * U.s⁻¹ = U.cocycle w * g := congrArg Prod.fst (U.conj _ hg)
  have hh' : V.s * h * V.s⁻¹ = V.cocycle w * h := congrArg Prod.fst (V.conj _ hh)
  have hx' : x * U.cocycle w = U.cocycle w * x :=
    Subgroup.mem_centralizer_iff.mp (U.isCocycle.2.1 w).2 _ hx
  have he : d * pull T.twistT.hom u * c = a * (u * action T.R.T (Q.projection w) d) := by
    apply (Q.ambient.model.isDual A'.E.torus.choice).1
    have ht : Q.fullMark (pull T.twistT.hom u) = V.s * Q.fullMark u * V.s⁻¹ :=
      (hQ.twist u).symm
    have hw : Q.fullMark (action T.R.T (Q.projection w) d) = h * Q.fullMark d * h⁻¹ :=
      (ha d).symm
    simp only [map_mul, ht, hw, ha₁, hc₁]
    exact compare_commutators hg' hh' hx' hd hu
  have hr := congrArg (pull A'.E.torus.R.r) he
  simp only [map_mul, ha₀, hc₀] at hr
  rw [pull_action A'.E.torus.R.r (Q.projection w) d] at hr
  rw [pull_comp, pull_difference, map_mul]
  exact dual_identity (G := Points T.R.Tsc) (d := pull T.R.r d)
    (s := action T.R.Tsc (Q.projection w) (pull T.R.r d))
    (u := pull T.R.r u) (t := pull T.R.r (pull T.twistT.hom u)) hr

/-- Given continuity in each cocharacter coordinate, the matrix differences
give a continuous total cocycle. -/
theorem relative_cycle (hQ : Q.AmbientMarking) (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    {d : Points A'.E.torus.R.T} {u : W → Points A'.E.torus.R.T}
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w))
    (hc : ∀ t, Continuous fun w => pull A'.E.torus.image (u w) t) :
    (weilComplex Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)).IsCycle
      (relativePair A'.E.torus d u) :=
  ⟨hc,P.restrict_cocycle Q hQ ha hu,fun w => Q.restrict_compatible hQ hx hd (hu w)⟩

private theorem boundary_coordinates {G H : Type*} [CommGroup G] [CommGroup H]
    {β : Type*} (d f : G) (y : H) (a b : β → H) :
    d * f = 1 ∧ (∀ w, y * a w = b w) ↔ (a, d⁻¹) = ((fun w => y⁻¹ * b w), f) := by
  rw [Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨hf,h⟩
    exact ⟨fun w => by rw [← h w, inv_mul_cancel_left], inv_eq_of_mul_eq_one_right hf⟩
  · rintro ⟨h,rfl⟩
    exact ⟨mul_inv_cancel _,fun w => by rw [h w, mul_inv_cancel_left]⟩

/-- Marked equivalence is exactly the vanishing test on total cochains. -/
theorem sectionMatch_iff_total (hQ : Q.AmbientMarking) (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    {d : Points A'.E.torus.R.T} {u : W → Points A'.E.torus.R.T}
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w)) :
    P.SectionMatch Q e ↔ ∃ y,
      relativePair A'.E.torus d u =
        (weilComplex Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)).boundary y := by
  rw [P.sectionMatch_iff_boundary Q hQ hx ha hd hu, isBoundary_iff]
  refine exists_congr fun y => ?_
  exact boundary_coordinates (pull A'.E.torus.R.r d)
    (pull (A'.E.torus.R.r ≫ A'.E.torus.R.v) y) y (fun w => pull A'.E.torus.image (u w))
      (fun w => action A'.E.torus.R.V (Q.projection w) y)

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
