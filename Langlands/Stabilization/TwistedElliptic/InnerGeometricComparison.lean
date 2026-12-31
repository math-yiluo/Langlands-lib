import Langlands.Stabilization.TwistedElliptic.InnerOutsideComparison
import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Comparing the two geometric ambient groups over a common extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.GeometricTransport

open GroupScheme GaloisPointComparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

section Tower

variable {F V E A : Type u} [Field F] [Field V] [Field E]
  [Algebra F V] [Algebra F E] [Algebra V E] [IsScalarTower F V E]
  [CommRing A] [Algebra F A] [Algebra V A] [Algebra E A]
  [IsScalarTower F V A] [IsScalarTower F E A] [IsScalarTower V E A]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The comparison of iterated pullbacks with a single pullback commutes
with forgetting the extension fields on points over every test algebra. -/
theorem tower_projection (g : Lie.AffinePoints (baseChanged V E (baseChanged F V G)) A) :
    Lie.affineBaseChangeEquiv F E G A (g ≫ (towerBaseChangeIso F V E G).hom.hom.hom) =
      Lie.affineBaseChangeEquiv F V G A (Lie.affineBaseChangeEquiv V E (baseChanged F V G) A g) := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, Lie.affineBaseChangeEquiv_left,
    Lie.affineBaseChangeEquiv_left, Over.comp_left, Category.assoc, Category.assoc]
  change g.left ≫ (towerBaseChangeIso F V E G).hom.hom.hom.left ≫
    pullback.fst G.X.hom (baseMap F E) = _
  rw [towerBaseChangeIso_hom_fst]
  rfl

omit [IsScalarTower F V E] in
private theorem projection_inv (e : baseChanged V E (baseChanged F V G) ≅ baseChanged F E G)
    (he : ∀ g : Lie.AffinePoints (baseChanged V E (baseChanged F V G)) A,
      Lie.affineBaseChangeEquiv F E G A (g ≫ e.hom.hom.hom) =
      Lie.affineBaseChangeEquiv F V G A (Lie.affineBaseChangeEquiv V E (baseChanged F V G) A g))
    (g : Lie.AffinePoints (baseChanged F E G) A) :
    Lie.affineBaseChangeEquiv F V G A (Lie.affineBaseChangeEquiv V E (baseChanged F V G) A
      (g ≫ e.inv.hom.hom)) = Lie.affineBaseChangeEquiv F E G A g := by
  rw [← he, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id]
  exact congrArg (Lie.affineBaseChangeEquiv F E G A) (Category.comp_id g)

private theorem tower_projection_inv (g : Lie.AffinePoints (baseChanged F E G) A) :
    Lie.affineBaseChangeEquiv F V G A (Lie.affineBaseChangeEquiv V E (baseChanged F V G) A
      (g ≫ (towerBaseChangeIso F V E G).inv.hom.hom)) = Lie.affineBaseChangeEquiv F E G A g := by
  exact projection_inv (towerBaseChangeIso F V E G) tower_projection g

end Tower

variable {F : Type u} [Field F] {B H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

variable {E : Type u} [Field E] [Algebra F E] [Algebra (AlgebraicClosure F) E] [IsScalarTower F (AlgebraicClosure F) E]
  {A : Type u} [CommRing A] [Algebra F A] [Algebra (AlgebraicClosure F) A] [Algebra E A]
  [IsScalarTower F (AlgebraicClosure F) A] [IsScalarTower F E A] [IsScalarTower (AlgebraicClosure F) E A]

private def extendedIsoVia (e : overClosure B ≅ overClosure H)
    (a : baseChanged K E (baseChanged F K B) ≅ baseChanged F E B)
    (b : baseChanged K E (baseChanged F K H) ≅ baseChanged F E H) :
    baseChanged F E B ≅ baseChanged F E H :=
  a.symm ≪≫ (GroupScheme.baseChange (algebraBaseMap K E)).mapIso e ≪≫ b

/-- The geometric isomorphism extended to the common field, using direct
pullbacks of the two ambient groups. -/
def extendedIso (e : overClosure B ≅ overClosure H) : baseChanged F E B ≅ baseChanged F E H :=
  extendedIsoVia e (towerBaseChangeIso F K E B) (towerBaseChangeIso F K E H)

omit [IsScalarTower F (AlgebraicClosure F) E] in
private theorem extended_apply_aux (e : overClosure B ≅ overClosure H)
    (a : baseChanged K E (baseChanged F K B) ≅ baseChanged F E B)
    (b : baseChanged K E (baseChanged F K H) ≅ baseChanged F E H)
    (ha : ∀ g : Lie.AffinePoints (baseChanged F E B) A,
      Lie.affineBaseChangeEquiv F K B A (Lie.affineBaseChangeEquiv K E (baseChanged F K B) A
        (g ≫ a.inv.hom.hom)) = Lie.affineBaseChangeEquiv F E B A g)
    (hb : ∀ g : Lie.AffinePoints (baseChanged K E (baseChanged F K H)) A,
      Lie.affineBaseChangeEquiv F E H A (g ≫ b.hom.hom.hom) =
        Lie.affineBaseChangeEquiv F K H A (Lie.affineBaseChangeEquiv K E (baseChanged F K H) A g))
    (g : Lie.AffinePoints (baseChanged F E B) A) :
    Lie.affineBaseChangeEquiv F E H A
      (g ≫ (extendedIsoVia e a b).hom.hom.hom) =
        transport e A (Lie.affineBaseChangeEquiv F E B A g) := by
  simp only [extendedIsoVia, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Grp.comp_hom_hom, ← Category.assoc]
  rw [hb, Lie.affineBaseChangeEquiv_target, ← ha g]
  simp only [transport, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

private theorem projB (g : Lie.AffinePoints (baseChanged K E (baseChanged F K H)) A) :
    Lie.affineBaseChangeEquiv F E H A (g ≫ (towerBaseChangeIso F K E H).hom.hom.hom) =
      Lie.affineBaseChangeEquiv F K H A (Lie.affineBaseChangeEquiv K E (baseChanged F K H) A g) :=
  tower_projection g

private theorem projA (g : Lie.AffinePoints (baseChanged F E B) A) :
    Lie.affineBaseChangeEquiv F K B A (Lie.affineBaseChangeEquiv K E (baseChanged F K B) A
      (g ≫ (towerBaseChangeIso F K E B).inv.hom.hom)) = Lie.affineBaseChangeEquiv F E B A g :=
  projection_inv (towerBaseChangeIso F K E B) projB g

theorem extendedIso_apply (e : overClosure B ≅ overClosure H)
    (g : Lie.AffinePoints (baseChanged F E B) A) :
    Lie.affineBaseChangeEquiv F E H A (g ≫ (extendedIso (E := E) e).hom.hom.hom) =
      transport e A (Lie.affineBaseChangeEquiv F E B A g) := by
  have eqIso : extendedIso (E := E) e = extendedIsoVia e
      (towerBaseChangeIso F K E B) (towerBaseChangeIso F K E H) := rfl
  rw [eqIso]
  exact extended_apply_aux e (towerBaseChangeIso F K E B) (towerBaseChangeIso F K E H)
    projA projB g

variable (V : Type u) [Field V] [Algebra F V] [Algebra V E] [IsScalarTower F V E]
  [Algebra V A] [IsScalarTower F V A] [IsScalarTower V E A]

/-- The local geometric comparison starts at the pullback from the
intermediate field and ends with inner conjugation in the target. -/
def comparisonIso (e : overClosure B ≅ overClosure H) (z : Lie.AffinePoints H E) :
    baseChanged V E (baseChanged F V B) ≅ baseChanged F E H :=
  towerBaseChangeIso F V E B ≪≫ extendedIso e ≪≫
    (baseChanged F E H).innerIso ((baseChangeCoeffEquiv F E H).symm z)

set_option maxHeartbeats 340000

omit [Algebra (AlgebraicClosure F) E] [IsScalarTower F (AlgebraicClosure F) E]
  [Algebra (AlgebraicClosure F) A] [IsScalarTower F (AlgebraicClosure F) A]
  [IsScalarTower (AlgebraicClosure F) E A] in
private theorem inner_apply (z : Lie.AffinePoints H E)
    (x : Lie.AffinePoints (baseChanged F E H) A) :
    Lie.affineBaseChangeEquiv F E H A (x ≫ ((baseChanged F E H).innerIso
      ((baseChangeCoeffEquiv F E H).symm z)).hom.hom.hom) =
      Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z *
        Lie.affineBaseChangeEquiv F E H A x *
        (Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z)⁻¹ := by
  rw [comp_innerIso_hom, map_mul, map_mul, map_inv, constantPoint_eq_toUnit,
    Lie.affineBaseChangeEquiv_constantPoint, MulEquiv.apply_symm_apply]

omit [IsScalarTower F V E] [IsScalarTower F (AlgebraicClosure F) E]
  [Algebra (AlgebraicClosure F) E] [IsScalarTower (AlgebraicClosure F) E A] in
private theorem compare_aux (e : overClosure B ≅ overClosure H) (z : Lie.AffinePoints H E)
    (a : baseChanged V E (baseChanged F V B) ≅ baseChanged F E B)
    (b : baseChanged F E B ≅ baseChanged F E H)
    (ha : ∀ g : Lie.AffinePoints (baseChanged V E (baseChanged F V B)) A,
      Lie.affineBaseChangeEquiv F E B A (g ≫ a.hom.hom.hom) =
        Lie.affineBaseChangeEquiv F V B A (Lie.affineBaseChangeEquiv V E (baseChanged F V B) A g))
    (hb : ∀ g : Lie.AffinePoints (baseChanged F E B) A,
      Lie.affineBaseChangeEquiv F E H A (g ≫ b.hom.hom.hom) =
        transport e A (Lie.affineBaseChangeEquiv F E B A g))
    (g : Lie.AffinePoints (baseChanged V E (baseChanged F V B)) A) :
    Lie.affineBaseChangeEquiv F E H A (g ≫ (a ≪≫ b ≪≫ (baseChanged F E H).innerIso ((baseChangeCoeffEquiv F E H).symm z)).hom.hom.hom) =
      Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z *
        transport e A (Lie.affineBaseChangeEquiv F V B A
          (Lie.affineBaseChangeEquiv V E (baseChanged F V B) A g)) *
        (Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z)⁻¹ := by
  simp only [Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc]
  rw [inner_apply, hb, ha]

/-- The formula is valid on algebras with nilpotents as well as fields. -/
theorem comparisonIso_apply (e : overClosure B ≅ overClosure H) (z : Lie.AffinePoints H E)
    (g : Lie.AffinePoints (baseChanged V E (baseChanged F V B)) A) :
    Lie.affineBaseChangeEquiv F E H A (g ≫ (comparisonIso V e z).hom.hom.hom) =
      Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z *
        transport e A (Lie.affineBaseChangeEquiv F V B A
          (Lie.affineBaseChangeEquiv V E (baseChanged F V B) A g)) *
        (Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z)⁻¹ := by
  have h : comparisonIso V e z = towerBaseChangeIso F V E B ≪≫ extendedIso e ≪≫
      (baseChanged F E H).innerIso ((baseChangeCoeffEquiv F E H).symm z) := rfl
  rw [h]
  exact compare_aux V e z (towerBaseChangeIso F V E B) (extendedIso e)
    tower_projection (extendedIso_apply e) g

private def Compares (e : overClosure B ≅ overClosure H) (z : Lie.AffinePoints H E)
    (r : baseChanged V E (baseChanged F V B) ≅ baseChanged F E H) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra F A] [Algebra (AlgebraicClosure F) A] [Algebra E A]
    [IsScalarTower F (AlgebraicClosure F) A] [IsScalarTower F E A]
    [IsScalarTower (AlgebraicClosure F) E A] [Algebra V A] [IsScalarTower F V A] [IsScalarTower V E A]
    (g : Lie.AffinePoints (baseChanged V E (baseChanged F V B)) A),
    Lie.affineBaseChangeEquiv F E H A (g ≫ r.hom.hom.hom) =
      Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z *
        transport e A (Lie.affineBaseChangeEquiv F V B A
          (Lie.affineBaseChangeEquiv V E (baseChanged F V B) A g)) *
        (Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z)⁻¹

private theorem compares_iso (e : overClosure B ≅ overClosure H) (z : Lie.AffinePoints H E) :
    Compares V e z (comparisonIso V e z) := by
  intro R _ _ _ _ _ _ _ _ _ _ g
  exact comparisonIso_apply V e z g

private theorem compare_rat_aux (e : overClosure B ≅ overClosure H) (z : Lie.AffinePoints H E)
    (r : baseChanged V E (baseChanged F V B) ≅ baseChanged F E H)
    (hr : Compares V e z r)
    (g : rationalPoints (baseChanged V E (baseChanged F V B))) :
    baseChangeCoeffEquiv F E H (rationalPoints.map r.hom g) =
      z * transport e E (Lie.affineBaseChangeEquiv F V B E
        (baseChangeCoeffEquiv V E (baseChanged F V B) g)) * z⁻¹ := by
  have proj {k : Type u} [Field k] [Algebra k E]
      (G : GroupScheme (Spec (CommRingCat.of k))) (x : rationalPoints (baseChanged k E G)) :
      Lie.affineBaseChangeEquiv k E G E (rationalCoeffEquiv E _ x) = baseChangeCoeffEquiv k E G x := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, rationalCoeffEquiv_left, baseChangeCoeffEquiv_left]
  have hid : (Algebra.ofId E E).restrictScalars F = AlgHom.id F E := by ext; rfl
  rw [← proj, rationalCoeffEquiv_map, affinePointsTarget_apply, hr E,
    proj, hid, Lie.affineMap_id]

/-- Formula on rational points of the common field in coefficient notation. -/
theorem comparisonIso_rational (e : overClosure B ≅ overClosure H) (z : Lie.AffinePoints H E)
    (g : rationalPoints (baseChanged V E (baseChanged F V B))) :
    baseChangeCoeffEquiv F E H (rationalPoints.map (comparisonIso V e z).hom g) =
      z * transport e E (Lie.affineBaseChangeEquiv F V B E
        (baseChangeCoeffEquiv V E (baseChanged F V B) g)) * z⁻¹ := by
  exact compare_rat_aux V e z (comparisonIso V e z) (compares_iso V e z) g

end Langlands.Stabilization.TwistedElliptic.GeometricTransport
