import Langlands.Stabilization.TwistedElliptic.SplitClassQuotient
import Langlands.GroupScheme.FiniteOrderFixedComponentReduction
import Langlands.GroupScheme.Torus.BaseChange

/-! # Transport through a quotient by a fixed subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F]

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

section

variable {T Q B V : GroupScheme (Spec (CommRingCat.of F))}

/-- A quotient of tori by the full fixed subgroup of an endomorphism. -/
structure FixedProjection (w : T ⟶ T) (q : T ⟶ Q) : Prop where
  source : IsTorus T
  target : IsTorus Q
  quotient : RelativeRoot.IsFppfQuotient (endomorphismFixedSubgroup w) q

namespace FixedProjection

variable {w : T ⟶ T} {q : T ⟶ Q} {u : B ⟶ B} {v : B ⟶ V}
  (P : FixedProjection w q) (S : FixedProjection u v)

include P

theorem geometric : FixedProjection ((bc).map w) ((bc).map q) := by
  refine ⟨P.source.baseChange (K := AlgebraicClosure F),
    P.target.baseChange (K := AlgebraicClosure F), ?_⟩
  rw [← FiniteOrderFixedComponent.endomorphismFixedSubgroup_baseChange]
  exact P.quotient.baseChange _

theorem kernel {X : Over (Spec (CommRingCat.of F))} (x : X ⟶ T.X) :
    x ≫ q.hom.hom = 1 ↔ x ≫ w.hom.hom = x := by
  rw [← mem_range_kernelι_iff, P.quotient.2.2.2, mem_endomorphismFixedSubgroup]

theorem fixed (x : Geom T) : onPoints q x = 1 ↔ onPoints w x = x := P.kernel x

theorem surjective : Function.Surjective (onPoints q) := by
  have := P.quotient.2.1
  have := P.quotient.2.2.1
  intro y
  obtain ⟨x, hx⟩ := exists_lift_of_surjective (K := AlgebraicClosure F) q.hom.hom.left y.left
  let x' : ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))).left ⟶ T.X.left := x
  have hx' : x' ≫ q.hom.hom.left = y.left := hx
  refine ⟨Over.homMk x' ?_, Over.OverMorphism.ext hx'⟩
  rw [← Over.w q.hom.hom, reassoc_of% hx']
  exact Over.w y

include S

/-- Intertwining the endomorphisms gives a morphism on the quotients. -/
theorem factor (f : T ⟶ B) (h : w ≫ f = f ≫ u) : ∃ g : Q ⟶ V, q ≫ g = f ≫ v := by
  apply TorusQuotient.descend P.source P.target P.quotient
  intro X x hx
  rw [mem_endomorphismFixedSubgroup] at hx
  rw [Grp.comp_hom_hom, ← Category.assoc, S.kernel, Category.assoc, ← Grp.comp_hom_hom,
    ← h, Grp.comp_hom_hom, ← Category.assoc, hx]

theorem factor_iso (e : T ≅ B) (h : w ≫ e.hom = e.hom ≫ u) :
    ∃ d : Q ≅ V, q ≫ d.hom = e.hom ≫ v := by
  obtain ⟨a, ha⟩ := P.factor S e.hom h
  have hi : u ≫ e.inv = e.inv ≫ w := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  obtain ⟨b, hb⟩ := S.factor P e.inv hi
  refine ⟨⟨a,b,FppfQuotientComparison.hom_ext P.quotient ?_,
    FppfQuotientComparison.hom_ext S.quotient ?_⟩, ha⟩
  · rw [← Category.assoc, ha, Category.assoc, hb, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [← Category.assoc, hb, Category.assoc, ha, Iso.inv_hom_id_assoc, Category.comp_id]

end FixedProjection
end

namespace FixedProjection

variable {A B C D : CommGroupScheme (Spec (CommRingCat.of F))}
  {w : A.toGrp ⟶ A.toGrp} {q : A.toGrp ⟶ C.toGrp}
  {u : B.toGrp ⟶ B.toGrp} {v : B.toGrp ⟶ D.toGrp}
  (P : FixedProjection w q) (S : FixedProjection u v)

include P S

theorem intertwines (t : overClosure A.toGrp ⟶ overClosure B.toGrp)
    (h : ∀ x, atGeom t (onPoints w x) = onPoints u (atGeom t x)) :
    (bc).map w ≫ t = t ≫ (bc).map u := by
  apply hom_ext_geom_torus P.source S.source
  intro x
  simpa only [WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom] using h x

/-- Descend an intertwining geometric isomorphism. -/
theorem iso (e : overClosure A.toGrp ≅ overClosure B.toGrp)
    (h : ∀ x, atGeom e.hom (onPoints w x) = onPoints u (atGeom e.hom x)) :
    ∃ d : overClosure C.toGrp ≅ overClosure D.toGrp,
      ∀ x, atGeom d.hom (onPoints q x) = onPoints v (atGeom e.hom x) := by
  obtain ⟨d, hd⟩ := P.geometric.factor_iso S.geometric e (P.intertwines S e.hom h)
  refine ⟨d, fun x => ?_⟩
  rw [WeylPoints.onPoints_eq_atGeom, ← WeylPoints.atGeom_comp', hd,
    WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom]

/-- Descend an intertwining family. Uniqueness gives local constancy. -/
theorem family (Z : Gal F → (overClosure A.toGrp ⟶ overClosure B.toGrp))
    (hl : IsLocallyConstant Z)
    (h : ∀ σ x, atGeom (Z σ) (onPoints w x) = onPoints u (atGeom (Z σ) x)) :
    ∃ Z' : Gal F → (overClosure C.toGrp ⟶ overClosure D.toGrp), IsLocallyConstant Z' ∧
      ∀ σ x, atGeom (Z' σ) (onPoints q x) = onPoints v (atGeom (Z σ) x) := by
  choose Z' hZ using fun σ => P.geometric.factor S.geometric (Z σ) (P.intertwines S _ (h σ))
  refine ⟨Z', ?_, fun σ x => ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [hl.eventually_eq σ] with τ ht
    apply FppfQuotientComparison.hom_ext P.geometric.quotient
    rw [hZ, hZ, ht]
  · rw [WeylPoints.onPoints_eq_atGeom, ← WeylPoints.atGeom_comp', hZ,
      WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom]

/-- A bound on the exponent of the geometric kernel survives passage to
quotients by fixed subgroups. -/
theorem bounded {f : A.toGrp ⟶ B.toGrp} {g : C.toGrp ⟶ D.toGrp}
    (hf : w ≫ f = f ≫ u) (hs : f ≫ v = q ≫ g)
    (hk : ∃ n : ℕ, 0 < n ∧ ∀ x : Geom A.toGrp, onPoints f x = 1 → x ^ n = 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ y : Geom C.toGrp, onPoints g y = 1 → y ^ n = 1 := by
  obtain ⟨n,hn,h⟩ := hk
  refine ⟨n,hn,fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective y
  rw [← StableIndexCount.onPoints_comp, ← hs, StableIndexCount.onPoints_comp, S.fixed] at hy
  have he : onPoints f (onPoints w x / x) = 1 := by
    rw [map_div, div_eq_one, ← StableIndexCount.onPoints_comp, hf,
      StableIndexCount.onPoints_comp, hy]
  rw [← map_pow, P.fixed, map_pow]
  exact div_eq_one.mp ((div_pow (onPoints w x) x n).symm.trans (h _ he))

end FixedProjection
end Langlands.Stabilization.TwistedElliptic.TorusResolution
