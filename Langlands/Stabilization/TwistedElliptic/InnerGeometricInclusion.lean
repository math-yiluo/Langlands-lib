import Langlands.Stabilization.TwistedElliptic.InnerGeometricComparison
import Langlands.Stabilization.TwistedElliptic.InnerPointDescent
import Langlands.Stabilization.TwistedElliptic.InnerTangentTransport
import Langlands.GroupScheme.Rational.CrossTorusLieTransport

/-! # The geometric stabilizer inclusion and its differential -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.GeometricTransport

open GroupScheme GaloisPointComparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] {B H I : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

variable (V : Type u) [Field V] [Algebra F V]
  {E : Type u} [Field E] [Algebra F E] [Algebra (AlgebraicClosure F) E] [IsScalarTower F (AlgebraicClosure F) E]
  [Algebra V E] [IsScalarTower F V E]

/-- Pull the given subgroup back through the geometric ambient comparison. -/
def comparisonInclusion (e : overClosure B ≅ overClosure H) (z : Lie.AffinePoints H E)
    (i : I ⟶ H) : baseChanged F E I ⟶ baseChanged V E (baseChanged F V B) :=
  (GroupScheme.baseChange (algebraBaseMap F E)).map i ≫ (comparisonIso V e z).inv

theorem comparisonInclusion_closed (e : overClosure B ≅ overClosure H)
    (z : Lie.AffinePoints H E) {i : I ⟶ H} (hi : IsClosedSubgroup i) :
    IsClosedSubgroup (comparisonInclusion V e z i) :=
  (hi.baseChange (algebraBaseMap F E)).comp_iso (comparisonIso V e z).symm

private theorem mem_range_inv {S : Scheme.{u}} {B H I : GroupScheme S} (e : B ≅ H)
    (i : I ⟶ H) {T : Over S} (x : T ⟶ B.X) :
    x ∈ (SubgroupFunctor.range (i ≫ e.inv)).carrier T ↔
      x ≫ e.hom.hom.hom ∈ (SubgroupFunctor.range i).carrier T := by
  rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    rw [Grp.comp_hom_hom, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, hy, Category.assoc, ← Grp.comp_hom_hom,
      Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

private theorem mem_aux (e : overClosure B ≅ overClosure H)
    (z : Lie.AffinePoints H E) (i : I ⟶ H)
    (f : baseChanged V E (baseChanged F V B) ≅ baseChanged F E H)
    (hf : ∀ x : rationalPoints (baseChanged V E (baseChanged F V B)),
      baseChangeCoeffEquiv F E H (rationalPoints.map f.hom x) =
        z * transport e E (Lie.affineBaseChangeEquiv F V B E
          (baseChangeCoeffEquiv V E (baseChanged F V B) x)) * z⁻¹)
    (l : baseChanged F E I ⟶ baseChanged V E (baseChanged F V B))
    (hl : l = (GroupScheme.baseChange (algebraBaseMap F E)).map i ≫ f.inv)
    (g : Lie.AffinePoints (baseChanged F V B) E) :
    g ∈ pointImage l ↔
      z * transport e E (Lie.affineBaseChangeEquiv F V B E g) * z⁻¹ ∈
        (I.affinePointsTarget i (CommAlgCat.of F E)).range := by
  obtain ⟨x, rfl⟩ := (baseChangeCoeffEquiv V E (baseChanged F V B)).surjective g
  rw [mem_pointImage, ← hf, ← mem_pointImage_baseChange,
    mem_pointImage, rationalPoints.map_apply, hl, mem_range_inv]

theorem mem_comparisonInclusion (e : overClosure B ≅ overClosure H)
    (z : Lie.AffinePoints H E) (i : I ⟶ H) (g : Lie.AffinePoints (baseChanged F V B) E) :
    g ∈ pointImage (comparisonInclusion V e z i) ↔
      z * transport e E (Lie.affineBaseChangeEquiv F V B E g) * z⁻¹ ∈
        (I.affinePointsTarget i (CommAlgCat.of F E)).range := by
  exact mem_aux V e z i (comparisonIso V e z) (comparisonIso_rational V e z)
    (comparisonInclusion V e z i) rfl g

variable {V} {J : GroupScheme (Spec (CommRingCat.of V))}

omit [IsScalarTower F (AlgebraicClosure F) E] [IsScalarTower F V E] in
private theorem recovery_aux (e : overClosure B ≅ overClosure H) (z : Lie.AffinePoints H E)
    (i : I ⟶ H) (j : J ⟶ baseChanged F V B) (r : baseChanged V E J ≅ baseChanged F E I)
    (f : baseChanged V E (baseChanged F V B) ≅ baseChanged F E H)
    (hr : (GroupScheme.baseChange (algebraBaseMap V E)).map j =
      r.hom ≫ (GroupScheme.baseChange (algebraBaseMap F E)).map i ≫ f.inv)
    {A : Type u} [CommRing A] [Algebra F A] [Algebra V A] [Algebra K A] [Algebra E A]
    [IsScalarTower F K A] [IsScalarTower F E A] [IsScalarTower K E A]
    [IsScalarTower F V A] [IsScalarTower V E A]
    (hf : ∀ x : Lie.AffinePoints (baseChanged V E (baseChanged F V B)) A,
      Lie.affineBaseChangeEquiv F E H A (x ≫ f.hom.hom.hom) =
        Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z *
          transport e A (Lie.affineBaseChangeEquiv F V B A
            (Lie.affineBaseChangeEquiv V E (baseChanged F V B) A x)) *
          (Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z)⁻¹)
    (g : Lie.AffinePoints (baseChanged V E J) A) :
    Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z *
        transport e A (ambientPoint j A (Lie.affineBaseChangeEquiv V E J A g)) *
        (Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z)⁻¹ =
      I.affinePointsTarget i (CommAlgCat.of F A)
        (Lie.affineBaseChangeEquiv F E I A (g ≫ r.hom.hom.hom)) := by
  have hs : (GroupScheme.baseChange (algebraBaseMap V E)).map j ≫ f.hom =
      r.hom ≫ (GroupScheme.baseChange (algebraBaseMap F E)).map i := by
    rw [hr, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h := hf
    (g ≫ ((GroupScheme.baseChange (algebraBaseMap V E)).map j).hom.hom)
  rw [Lie.affineBaseChangeEquiv_target, Category.assoc, ← Grp.comp_hom_hom, hs, Grp.comp_hom_hom,
    ← Category.assoc, Lie.affineBaseChangeEquiv_target] at h
  exact h.symm

/-- After descent, the square defined by the geometric comparison and
the recovered inclusion commutes on all affine tests over the extension. -/
theorem recovery_apply (e : overClosure B ≅ overClosure H) (z : Lie.AffinePoints H E)
    (i : I ⟶ H) (j : J ⟶ baseChanged F V B) (r : baseChanged V E J ≅ baseChanged F E I)
    (hr : (GroupScheme.baseChange (algebraBaseMap V E)).map j =
      r.hom ≫ comparisonInclusion V e z i)
    {A : Type u} [CommRing A] [Algebra F A] [Algebra V A] [Algebra K A] [Algebra E A]
    [IsScalarTower F K A] [IsScalarTower F E A] [IsScalarTower K E A]
    [IsScalarTower F V A] [IsScalarTower V E A]
    (g : Lie.AffinePoints (baseChanged V E J) A) :
    Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z *
        transport e A (ambientPoint j A (Lie.affineBaseChangeEquiv V E J A g)) *
        (Lie.affineMap H ((Algebra.ofId E A).restrictScalars F) z)⁻¹ =
      I.affinePointsTarget i (CommAlgCat.of F A)
        (Lie.affineBaseChangeEquiv F E I A (g ≫ r.hom.hom.hom)) := by
  exact recovery_aux e z i j r (comparisonIso V e z) hr (comparisonIso_apply V e z) g

private local instance (priority := high) additiveKernel {k E : Type u}
    [CommRing k] [CommRing E] [Algebra k E] (J : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom J.X.hom] : AddCommMonoid (Additive (lieKernel J E)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup J)).toAddCommMonoid

/-- The isomorphism of recovered subgroups supplies one linear comparison
of Lie kernels that induces the same conjugation on ambient dual-number points. -/
theorem recovery_differential [IsAffineHom J.X.hom] [IsAffineHom I.X.hom]
    (e : overClosure B ≅ overClosure H) (z : Lie.AffinePoints H E)
    (i : I ⟶ H) (j : J ⟶ baseChanged F V B) (r : baseChanged V E J ≅ baseChanged F E I)
    (hr : (GroupScheme.baseChange (algebraBaseMap V E)).map j =
      r.hom ≫ comparisonInclusion V e z i) :
    ∃ (l : Additive (lieKernel J E) ≃ₗ[E] Additive (lieKernel I E))
      (w : Lie.AffinePoints H (DualNumber E)), ∀ X : Additive (lieKernel J E),
      w * transport e (DualNumber E) (ambientPoint j (DualNumber E) X.toMul.val) * w⁻¹ =
        I.affinePointsTarget i (CommAlgCat.of F (DualNumber E)) (l X).toMul.val := by
  have : IsAffineHom (baseChanged V E J).X.hom := inferInstanceAs
    (IsAffineHom (Limits.pullback.snd J.X.hom (algebraBaseMap V E)))
  have : IsAffineHom (baseChanged F E I).X.hom := inferInstanceAs
    (IsAffineHom (Limits.pullback.snd I.X.hom (algebraBaseMap F E)))
  let u := Lie.kernelBaseChangeLinearEquiv V E J E
  let v := Lie.kernelBaseChangeLinearEquiv F E I E
  let t := Lie.targetEquiv r E
  refine ⟨(u.symm.trans t).trans v,
    Lie.affineMap H ((Algebra.ofId E (DualNumber E)).restrictScalars F) z, ?_⟩
  intro X
  obtain ⟨Y, rfl⟩ := u.surjective X
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact recovery_apply e z i j r hr Y.toMul.val

end Langlands.Stabilization.TwistedElliptic.GeometricTransport
