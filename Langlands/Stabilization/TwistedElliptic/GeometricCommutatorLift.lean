import Langlands.Stabilization.TwistedElliptic.GeometricComparison
import Langlands.GroupScheme.SimplyConnected.CommutatorCoverImage
import Langlands.GroupScheme.SimplyConnected.CoverComparison
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.AlgClosedFiniteKernelHomIsogeny
import Langlands.GroupScheme.Torus.Products

/-! # Regular lifts of commutators on geometric adelic points -/

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.GeometricEvaluation

open GroupScheme Adelic TorusResolution GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {F : Type u} [Field F] {G H C D : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "bF" => toAlgebraicClosure F

namespace Represents

private def binaryMap (m : H.X ⊗ H.X ⟶ C.X) (a b : (overClosure G).X ⟶ (overClosure H).X) :
    (overClosure G).X ⟶ (overClosure C).X :=
  (baseChangePointsEquiv bF C _).symm
    (lift (baseChangePointsEquiv bF H _ a) (baseChangePointsEquiv bF H _ b) ≫ m)

private theorem eval_binaryMap (R : Type u) [CommRing R] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R] (m : H.X ⊗ H.X ⟶ C.X)
    (a b : (overClosure G).X ⟶ (overClosure H).X) (z : Lie.AffinePoints G R) :
    eval R (binaryMap m a b) z = lift (eval R a z) (eval R b z) ≫ m := by
  let p := (Lie.affineBaseChangeEquiv F K G R).symm z
  let i := (Lie.affineBaseTestIso F K R).inv
  change i ≫ baseChangePointsEquiv bF C _ (p ≫ binaryMap m a b) =
    lift (i ≫ baseChangePointsEquiv bF H _ (p ≫ a)) (i ≫ baseChangePointsEquiv bF H _ (p ≫ b)) ≫ m
  simp only [baseChangePointsEquiv_naturality, binaryMap, MulEquiv.apply_symm_apply,
    comp_lift_assoc]

private def constMap (G : GroupScheme (Spec (CommRingCat.of F))) (x : Geom H) :
    (overClosure G).X ⟶ (overClosure H).X :=
  (baseChangePointsEquiv bF H _).symm
    ((Over.homMk (overClosure G).X.hom (by rfl) :
      (Over.map bF).obj (overClosure G).X ⟶ Over.mk bF) ≫ x)

private theorem eval_constMap (R : Type u) [CommRing R] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R] (x : Geom H) (z : Lie.AffinePoints G R) :
    (eval R (constMap G x) z).left = Spec.map (CommRingCat.ofHom (algebraMap K R)) ≫ x.left := by
  let p := (Lie.affineBaseChangeEquiv F K G R).symm z
  change ((Lie.affineBaseTestIso F K R).inv ≫ baseChangePointsEquiv bF H _
    (p ≫ constMap G x)).left = _
  rw [baseChangePointsEquiv_naturality, constMap, MulEquiv.apply_symm_apply]
  simp only [Over.comp_left, Over.homMk_left]
  change 𝟙 _ ≫ p.left ≫ (overClosure G).X.hom ≫ x.left = _
  rw [Category.id_comp, ← Category.assoc, Over.w]
  rfl

variable [NumberField F]

theorem const (G : GroupScheme (Spec (CommRingCat.of F))) (x : Geom H) :
    Represents (fun _ : Geom G => x) (fun _ => diagonal H x) := by
  refine ⟨constMap G x, fun z => ?_, fun z => ?_⟩
  · apply Over.OverMorphism.ext
    rw [eval_constMap]
    change Spec.map (𝟙 (CommRingCat.of K)) ≫ _ = _
    rw [Spec.map_id, Category.id_comp]
  · apply Over.OverMorphism.ext
    rw [eval_constMap]
    rfl

theorem binary (m : H.X ⊗ H.X ⟶ C.X) {g g' : Geom G → Geom H}
    {w w' : WidePoints G → WidePoints H} (h : Represents g w) (h' : Represents g' w') :
    Represents (G := G) (H := C) (fun z => lift (g z) (g' z) ≫ m)
      (fun z => lift (w z) (w' z) ≫ m) := by
  obtain ⟨a, ha, ka⟩ := h
  obtain ⟨b, hb, kb⟩ := h'
  exact ⟨binaryMap m a b, fun x => by rw [eval_binaryMap, ha, hb],
    fun x => by rw [eval_binaryMap, ka, kb]⟩

end Represents

/-- A lift of the commutator morphism normalized along the first factor. -/
structure CommutatorLift (p : C ⟶ G) where
  m : G.X ⊗ G.X ⟶ C.X
  proj : ∀ {U : Over (Spec (CommRingCat.of F))} (x y : U ⟶ G.X),
    (lift x y ≫ m) ≫ p.hom.hom = x * y * x⁻¹ * y⁻¹
  unit : ∀ {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ G.X), lift x 1 ≫ m = 1

namespace CommutatorLift

variable {d : D ⟶ G} {π : C ⟶ D}

/-- Lift the universal commutator, then divide by the restriction to the unit section. -/
theorem exists_of_cover (h : IsSimplyConnectedDerivedCover d π) :
    Nonempty (CommutatorLift (π ≫ d)) := by
  obtain ⟨m, hm⟩ := h.exists_comp_eq_commutator (fst G.X G.X) (snd G.X G.X)
  refine ⟨m * (lift (fst G.X G.X) 1 ≫ m)⁻¹, ?_, ?_⟩
  · intro U x y
    simp only [MonObj.comp_mul, GrpObj.comp_inv, comp_lift_assoc, lift_fst, MonObj.comp_one,
      MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hm, lift_snd]
    group
  · intro U x
    simp only [MonObj.comp_mul, GrpObj.comp_inv, comp_lift_assoc, lift_fst, MonObj.comp_one,
      mul_inv_cancel]

theorem finite_cover (h : IsSimplyConnectedDerivedCover d π) :
    IsFinite (kernel ((GroupScheme.baseChange bF).map (π ≫ d))).X.hom := by
  have := h.isSimplyConnectedCover.isCentralIsogeny.kernel_isFinite
  have : IsFinite (kernel (π ≫ d)).X.hom := by
    let e := (Grp.forget _).mapIso h.kernelIso
    have he : e.hom.left ≫ (kernel π).X.hom = (kernel (π ≫ d)).X.hom := e.hom.w
    rw [← he]
    infer_instance
  exact HomIsogeny.finite_kernel_baseChange bF (π ≫ d)

theorem compare_cover {D' C' : GroupScheme (Spec (CommRingCat.of F))} {d' : D' ⟶ G} {π' : C' ⟶ D'}
    (h : IsSimplyConnectedDerivedCover d π) (h' : IsSimplyConnectedDerivedCover d' π') :
    ∃ e : C ≅ C', e.hom ≫ π' ≫ d' = π ≫ d := by
  let i := h.isDerivedSubgroup.isRepresentedBy.isoOfIsRepresentedBy h'.isDerivedSubgroup.isRepresentedBy
  have hi : i.hom ≫ d' = d := h.isDerivedSubgroup.isRepresentedBy.isoOfIsRepresentedBy_hom_comp _
  refine ⟨h.isSimplyConnectedCover.isoOver h'.isSimplyConnectedCover i, ?_⟩
  rw [IsSimplyConnectedCover.isoOver_hom_comp_assoc, hi]

variable [NumberField F] {p : C ⟶ G} (m : CommutatorLift p)

def geom (x y : Geom G) : Geom C := lift x y ≫ m.m

def wide (x : Geom G) (y : WidePoints G) : WidePoints C := lift (diagonal G x) y ≫ m.m

theorem rep (x : Geom G) : Represents (m.geom x) (m.wide x) :=
  have hi : Represents (G := G) (H := G) (fun z => z) (fun z => z) :=
    ⟨𝟙 _, eval_id K, eval_id (GeomAdeles F)⟩
  Represents.binary m.m (.const G x) hi

theorem action_wide (σ : Gal F) (x : Geom G) (y : WidePoints G) :
    action C σ (m.wide x y) = m.wide (σ • x) (action G σ y) := by
  change _ ≫ lift (diagonal G x) y ≫ m.m = _
  rw [comp_lift_assoc]
  change lift (action G σ (diagonal G x)) (action G σ y) ≫ m.m = _
  rw [action_diagonal]
  rfl

end CommutatorLift
end Langlands.Stabilization.TwistedElliptic.GeometricEvaluation
