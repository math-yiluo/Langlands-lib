import Langlands.Stabilization.TwistedElliptic.MarkedRealization
import Langlands.Stabilization.TwistedElliptic.PairTateAmbient

/-! # Fixed restriction and alignment of the twisted elements -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Elliptic.AdelicLocalization
  Elliptic.DualRealization TorusClass TorusClass.AtLevel TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] {L : QuasiSplitChart F}
  {W : Type*} [Group W] [TopologicalSpace W]

namespace TorusDual

variable (p : W →* Gal(AlgebraicClosure F/F)) (T : EndoscopicTorus L)
local notation "f₀" => T.R.r ≫ T.R.v

/-- The fixed torus accounts for the entire kernel on cocharacters. -/
theorem push_fixed_iff (x : Lattice T.R.Tsc) :
    push f₀ x = 1 ↔ ∃ y, push T.j y = x := by
  constructor
  · intro h
    have hz : cocharacterMap f₀ x.toAdd = 0 := congrArg toAdd h
    rw [cocharacterMap_comp] at hz
    have ht := T.image_v (cocharacterMap T.R.r x.toAdd)
    rw [hz,map_zero,eq_comm,sub_eq_zero] at ht
    have he : x.toAdd ≫ geomTorusMap T.twistSc.hom = x.toAdd := by
      apply T.r_injective
      change (x.toAdd ≫ geomTorusMap T.twistSc.hom) ≫ geomTorusMap T.R.r = _
      rw [Category.assoc,T.r_twist_geom,← Category.assoc]
      exact ht.symm
    obtain ⟨y,hy⟩ := T.exists_j_factor _ he
    exact ⟨ofAdd y,congrArg ofAdd hy⟩
  · rintro ⟨y,rfl⟩
    exact push_fixed T y

/-- Exactness on complex dual points, including the full kernel of restriction. -/
theorem pull_fixed_iff (t : Points T.R.Tsc) :
    (∃ u, pull f₀ u = t) ↔ pull T.j t = 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    refine MonoidHom.ext fun x => ?_
    change u (push f₀ (push T.j x)) = 1
    rw [push_fixed,map_one]
  · intro ht
    have hk : (push f₀).ker ≤ t.ker := by
      intro x hx
      obtain ⟨y,rfl⟩ := (push_fixed_iff T x).mp (MonoidHom.mem_ker.mp hx)
      exact DFunLike.congr_fun ht y
    obtain ⟨u,hu⟩ := Langlands.Topology.exists_complex_character_extension
      (QuotientGroup.kerLift (push f₀)) (QuotientGroup.kerLift_injective _)
      (QuotientGroup.lift _ t hk)
    exact ⟨u, MonoidHom.ext fun x => DFunLike.congr_fun hu (QuotientGroup.mk x)⟩

/-- Restriction of the total class to the dual of the fixed torus. -/
def fixedRestriction : H1 p f₀ →* Points T.Usc :=
  let j : Lattice T.Usc →* ChainCycles p f₀ :=
    MonoidHom.mk' (fixedVertex T p) fun x y => Subtype.ext (Prod.ext
      (one_mul (1 : Multiplicative (W →₀ Adelic.X T.R.V))).symm (map_mul (push T.j) x y))
  (MonoidHom.compHom' (P := ℂˣ) j).comp (pairing p f₀)

theorem fixedRestriction_classOf (z : cycles p f₀) :
    fixedRestriction p T (classOf p f₀ z) = pull T.j z.val.2 :=
  MonoidHom.ext fun y => pairing_vertex p f₀ z (push_fixed T y)

/-- A change of alignment is possible exactly when the restrictions agree. -/
theorem fixed_change_iff (d d' : Points T.R.T) :
    pull T.j (pull T.R.r d) = pull T.j (pull T.R.r d') ↔
    ∃ t : Points T.R.T, pull T.R.r (t * d * (pull T.twistT.hom t)⁻¹) = pull T.R.r d' := by
  have he (t : Points T.R.T) : pull T.R.r (t * d * (pull T.twistT.hom t)⁻¹) =
      pull f₀ (pull T.image t) * pull T.R.r d := by
    rw [pull_comp,pull_difference,← map_mul,mul_assoc t d,mul_comm d,← mul_assoc]
  rw [eq_comm, ← mul_inv_eq_one, ← map_inv (pull T.j) (pull T.R.r d), ← map_mul,
    ← pull_fixed_iff]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨t,rfl⟩ := pull_surjective T.image T.closedImage u
    exact ⟨t, by rw [he,hu,inv_mul_cancel_right]⟩
  · rintro ⟨t,ht⟩
    rw [he] at ht
    exact ⟨pull T.image t,eq_mul_inv_iff_mul_eq.mpr ht⟩

end TorusDual

namespace MatrixPairing

open private full_change from Langlands.Stabilization.TwistedElliptic.MarkedClass
open private vertex_comparison from Langlands.Stabilization.TwistedElliptic.MarkedRealization

variable [NumberField F] [IsTopologicalGroup W] [BaireSpace W]
  {A A' : EllipticEndoscopy L} {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n}
  {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  {e : A.Mark ≅ A'.Mark}
  {z : cycles Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)}
  (M : FullLift Q.projection A'.E.torus z)

theorem fixedRestriction_eq_iff_twist (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (hp : P.projection = Q.projection) {C : A.I.Space ≃ₜ* A'.I.Space}
    (hc : A.I.Transports A'.I (markPoints e) C) :
    fixedRestriction Q.projection A'.E.torus (P.markedClass Q hP hQ agree hp hc) =
        pull A'.E.torus.j z.val.2 ↔
      ∃ x ∈ B.dual, P.Aligns Q e x ∧
        ∃ c ∈ center B.toMatrixLGroup, x * U.s * x⁻¹ = c * Q.translatedS M := by
  have hr {x : ComplexGL B.n} (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
      {d : Points A'.E.torus.R.T} {u : W → Points A'.E.torus.R.T}
      (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w)) :
      fixedRestriction Q.projection A'.E.torus (P.markedClass Q hP hQ agree hp hc) =
        pull A'.E.torus.j z.val.2 ↔ pull A'.E.torus.j (pull A'.E.torus.R.r d) =
          pull A'.E.torus.j (pull A'.E.torus.R.r M.d) := by
    rw [P.markedClass_eq Q hP hQ agree hp hc hx ha hd hu,obstruction,fixedRestriction_classOf]
    let T := A'.E.torus
    change pull T.j (pull T.R.r d)⁻¹ = pull T.j z.val.2 ↔ _
    rw [map_inv (pull T.j) (pull T.R.r d), M.vertex,map_inv (pull T.j) z.val.2]
    exact @inv_eq_iff_eq_inv (Points T.Usc) _
      (pull T.j (pull T.R.r d)) (pull T.j z.val.2)
  constructor
  · intro h
    obtain ⟨l⟩ := hc.2.1
    obtain ⟨x,hx,ha⟩ := P.aligns_of_lift Q hP hQ agree l
    obtain ⟨d,u,hd,hu⟩ := P.representatives Q hQ hp hc.1 hx ha
    obtain ⟨t,ht⟩ := (fixed_change_iff A'.E.torus d M.d).mp ((hr hx ha hd hu).mp h)
    obtain ⟨hy,hy'⟩ := (P.aligns_iff_full Q hQ hx ha (y := Q.fullMark t * x)).mpr
      ⟨t,(mul_inv_cancel_right _ _).symm⟩
    exact ⟨_,hy,hy',(vertex_comparison Q M (full_change Q hd (hQ.twist t))).mp
      (congrArg Inv.inv ht.symm)⟩
  · rintro ⟨x,hx,ha,he⟩
    obtain ⟨d,u,hd,hu⟩ := P.representatives Q hQ hp hc.1 hx ha
    apply (hr hx ha hd hu).mpr
    exact congrArg (pull A'.E.torus.j) (inv_inj.mp ((vertex_comparison Q M hd).mpr he)).symm

end MatrixPairing
end Langlands.Stabilization.TwistedElliptic
