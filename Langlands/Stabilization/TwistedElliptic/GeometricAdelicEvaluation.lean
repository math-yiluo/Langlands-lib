import Langlands.Stabilization.TwistedElliptic.InducedBijective
import Langlands.GroupScheme.Descent.GaloisConjugateDifferential
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof

/-! # Evaluating geometric morphisms on the geometric adele test -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic GaloisH1 TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
set_option maxRecDepth 768

namespace GeometricEvaluation

variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- Evaluation after scalar extension along a tower of algebras. -/
def evaluate {k L : Type u} [Field k] [Field L] [Algebra k L] (R : Type u) [CommRing R]
    [Algebra k R] [Algebra L R] [IsScalarTower k L R]
    {B C : GroupScheme (Spec (CommRingCat.of k))}
    (f : ((GroupScheme.baseChange (algebraBaseMap k L)).obj B).X ⟶
      ((GroupScheme.baseChange (algebraBaseMap k L)).obj C).X) :
    Lie.AffinePoints B R → Lie.AffinePoints C R :=
  fun x => Lie.affineBaseChangeEquiv k L C R ((Lie.affineBaseChangeEquiv k L B R).symm x ≫ f)

/-- Evaluation for the extension to the algebraic closure. -/
abbrev eval (R : Type u) [CommRing R] [Algebra F R] [Algebra K R] [IsScalarTower F K R]
    (f : (overClosure G).X ⟶ (overClosure H).X) : Lie.AffinePoints G R → Lie.AffinePoints H R :=
  evaluate (L := K) (B := G) (C := H) R f

section Coefficients

variable (R : Type u) [CommRing R] [Algebra F R] [Algebra (AlgebraicClosure F) R]
  [IsScalarTower F (AlgebraicClosure F) R]

@[simp] theorem eval_comp (f : (overClosure G).X ⟶ (overClosure H).X)
    (g : (overClosure H).X ⟶ (overClosure J).X) (x : Lie.AffinePoints G R) :
    eval R (f ≫ g) x = eval R g (eval R f x) := by
  simp only [eval, evaluate, MulEquiv.symm_apply_apply, Category.assoc]

@[simp] theorem eval_id (x : Lie.AffinePoints G R) : eval R (𝟙 (overClosure G).X) x = x := by
  simp [eval, evaluate]

@[simp] theorem eval_one (x : Lie.AffinePoints G R) :
    eval R (1 : (overClosure G).X ⟶ (overClosure H).X) x = 1 := by
  simp [eval, evaluate, MonObj.comp_one]

@[simp] theorem eval_mul (f g : (overClosure G).X ⟶ (overClosure H).X) (x : Lie.AffinePoints G R) :
    eval R (f * g) x = eval R f x * eval R g x := by
  simp [eval, evaluate, MonObj.comp_mul]

@[simp] theorem eval_inv (f : (overClosure G).X ⟶ (overClosure H).X) (x : Lie.AffinePoints G R) :
    eval R f⁻¹ x = (eval R f x)⁻¹ := by
  simp [eval, evaluate, GrpObj.comp_inv]

@[simp] theorem eval_div (f g : (overClosure G).X ⟶ (overClosure H).X) (x : Lie.AffinePoints G R) :
    eval R (f / g) x = eval R f x / eval R g x := by
  simp [div_eq_mul_inv]

@[simp] theorem eval_baseChange (f : G ⟶ H) (x : Lie.AffinePoints G R) :
    eval R ((GroupScheme.baseChange (toAlgebraicClosure F)).map f).hom.hom x = x ≫ f.hom.hom := by
  obtain ⟨y, rfl⟩ := (Lie.affineBaseChangeEquiv F K G R).surjective x
  simp only [eval, evaluate, MulEquiv.symm_apply_apply]
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, Over.comp_left, Over.comp_left,
    Lie.affineBaseChangeEquiv_left, Category.assoc, Category.assoc]
  change y.left ≫ (Limits.pullback.map _ _ _ _ f.hom.hom.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
    Limits.pullback.fst _ _) = _
  simp

end Coefficients

/-- Evaluating on the field is the comparison on geometric points. -/
theorem eval_geom (f : (overClosure G).X ⟶ (overClosure H).X) (x : Geom G) :
    eval K f x = geomEquiv H ((geomEquiv G).symm x ≫ f) := by
  let i : (algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K K)) ≅
      Over.mk (𝟙 (Spec (CommRingCat.of K))) :=
    Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ 𝟙 _ = Spec.map (𝟙 (CommRingCat.of K)); simp)
  have hc (B : GroupScheme (Spec (CommRingCat.of F))) (p : rationalPoints (overClosure B)) :
      Lie.affineBaseChangeEquiv F K B K (i.hom ≫ p) = geomEquiv B p := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, Over.comp_left]
    change (𝟙 _ ≫ p.left) ≫ _ = (GaloisPointComparison.baseChangeCoeffEquiv F K B p).left
    rw [Category.id_comp, GaloisPointComparison.baseChangeCoeffEquiv_left]
  obtain ⟨y, rfl⟩ := (geomEquiv G).surjective x
  rw [MulEquiv.symm_apply_apply]
  unfold eval evaluate
  rw [← hc G, MulEquiv.symm_apply_apply, Category.assoc, hc]

@[simp] theorem eval_atGeom (f : overClosure G ⟶ overClosure H) (x : Geom G) :
    eval K f.hom.hom x = atGeom f x := eval_geom f.hom.hom x

/-- Equality of geometric morphisms from their evaluations over the algebraic closure. -/
theorem ext [Smooth (overClosure G).X.hom] [IsSeparated (overClosure H).X.hom]
    {f g : (overClosure G).X ⟶ (overClosure H).X}
    (h : ∀ x : Geom G, eval K f x = eval K g x) : f = g := by
  apply Endoscopy.TransferFactor.hom_ext_of_rationalPoints_sepClosed
  intro x
  have hx := h (geomEquiv G x)
  rw [eval_geom, eval_geom, MulEquiv.symm_apply_apply] at hx
  exact (geomEquiv H).injective hx

/-- Galois conjugation of a homomorphism between pullbacks. -/
def conjugate (σ : Gal F) (f : overClosure G ⟶ overClosure H) :
    overClosure G ⟶ overClosure H :=
  descentConjugate (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) f

private theorem conjugate_test {k L R : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing R] [Algebra L R] {B C : GroupScheme (Spec (CommRingCat.of k))}
    (σ : L ≃ₐ[k] L)
    (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj B ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj C)
    (y : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap k L)).obj B) R) :
    Lie.galoisTestPoint k L σ R C
        (y ≫ (descentConjugate (algebraBaseMap k L) (galoisBaseMap k L σ)
          (galoisBaseMap_over k L σ) f).hom.hom) =
      Lie.galoisTestPoint k L σ R B y ≫ f.hom.hom :=
  galoisTestPoint_comp_of_descentPoint k L σ f _
    (descentPoint_comp_descentConjugate (algebraBaseMap k L) (galoisBaseMap k L σ)
      (galoisBaseMap_over k L σ) f) R y

private theorem twist_affineMap {k L R : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing R] [Algebra k R] [Algebra L R] [IsScalarTower k L R]
    (σ : L ≃ₐ[k] L) (s : R →ₐ[L] Lie.GaloisTestAlgebra σ R)
    (B : GroupScheme (Spec (CommRingCat.of k))) (y : Lie.AffinePoints B R) :
    Lie.galoisTestPoint k L σ R B ((Lie.affineBaseChangeEquiv k L B R).symm
      (Lie.affineMap B (s.restrictScalars k) y)) =
      Lie.affineMap ((GroupScheme.baseChange (algebraBaseMap k L)).obj B) s
        ((Lie.affineBaseChangeEquiv k L B R).symm y) := by
  apply (Lie.affineBaseChangeEquiv k L B (Lie.GaloisTestAlgebra σ R)).injective
  rw [Lie.affineBaseChangeEquiv_galoisTestPoint, Lie.affineBaseChangeEquiv_naturality,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

private theorem semilinear_eval {k L R : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing R] [Algebra k R] [Algebra L R] [IsScalarTower k L R]
    {B C : GroupScheme (Spec (CommRingCat.of k))} (σ : L ≃ₐ[k] L)
    (s : R →ₐ[L] Lie.GaloisTestAlgebra σ R)
    (f f' : (GroupScheme.baseChange (algebraBaseMap k L)).obj B ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj C)
    (h : ∀ (y : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap k L)).obj B) R),
      Lie.galoisTestPoint k L σ R C (y ≫ f'.hom.hom) =
        Lie.galoisTestPoint k L σ R B y ≫ f.hom.hom) (x : Lie.AffinePoints B R) :
    evaluate R f'.hom.hom (Lie.affineMap B (s.restrictScalars k) x) =
      Lie.affineMap C (s.restrictScalars k) (evaluate R f.hom.hom x) := by
  unfold evaluate
  apply (Lie.affineBaseChangeEquiv k L C R).symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply galoisTestPoint_injective k L σ C R
  rw [h, twist_affineMap, twist_affineMap, MulEquiv.symm_apply_apply]
  exact Category.assoc _ _ _

private theorem evaluate_conjugate {k L R : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing R] [Algebra k R] [Algebra L R] [IsScalarTower k L R]
    {B C : GroupScheme (Spec (CommRingCat.of k))} (σ : L ≃ₐ[k] L)
    (s : R →ₐ[L] Lie.GaloisTestAlgebra σ R)
    (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj B ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj C) (x : Lie.AffinePoints B R) :
    evaluate R (descentConjugate (algebraBaseMap k L) (galoisBaseMap k L σ)
        (galoisBaseMap_over k L σ) f).hom.hom (Lie.affineMap B (s.restrictScalars k) x) =
      Lie.affineMap C (s.restrictScalars k) (evaluate R f.hom.hom x) :=
  semilinear_eval σ s f _ (conjugate_test σ f) x

/-- Evaluation of a conjugated homomorphism commutes with the corresponding semilinear change
of coefficients. -/
theorem eval_conjugate {R : Type u} [CommRing R] [Algebra F R] [Algebra K R] [IsScalarTower F K R]
    (σ : Gal F) (s : R →ₐ[K] Lie.GaloisTestAlgebra σ R) (f : overClosure G ⟶ overClosure H)
    (x : Lie.AffinePoints G R) :
    eval R (conjugate σ f).hom.hom (Lie.affineMap G (s.restrictScalars F) x) =
      Lie.affineMap H (s.restrictScalars F) (eval R f.hom.hom x) :=
  evaluate_conjugate (k := F) (L := K) (R := R) (B := G) (C := H) σ s f x

/-- On geometric points, conjugating the morphism and acting on its input acts on its output. -/
@[simp] theorem eval_conjugate_geom (σ : Gal F) (f : overClosure G ⟶ overClosure H) (x : Geom G) :
    eval K (conjugate σ f).hom.hom (σ • x) = σ • eval K f.hom.hom x := by
  let s : K →ₐ[K] Lie.GaloisTestAlgebra σ K :=
    { toRingHom := σ.toRingHom
      commutes' := fun a => by change σ a = (algebraMap K K) (σ a); simp }
  exact eval_conjugate σ s f x

variable [NumberField F]

/-- Conjugation of a geometric morphism is compatible with the adelic Galois action. -/
@[simp] theorem eval_conjugate_wide (σ : Gal F) (f : overClosure G ⟶ overClosure H)
    (x : WidePoints G) :
    eval (GeomAdeles F) (conjugate σ f).hom.hom (action G σ x) =
      action H σ (eval (GeomAdeles F) f.hom.hom x) := by
  let s : GeomAdeles F →ₐ[K] Lie.GaloisTestAlgebra σ (GeomAdeles F) :=
    { toRingHom := (Adelic.sigma σ).toRingHom
      commutes' := by
        intro a
        change Adelic.sigma σ ((Algebra.TensorProduct.includeLeft : K →ₐ[F] GeomAdeles F) a) =
          (Algebra.TensorProduct.includeLeft : K →ₐ[F] GeomAdeles F) (σ a)
        simp [Adelic.sigma, Algebra.TensorProduct.includeLeft_apply] }
  exact eval_conjugate σ s f x

/-- The point operation on the geometric adele test agrees with `atWide` on a homomorphism. -/
theorem eval_atWide (f : overClosure G ⟶ overClosure H) (x : WidePoints G) :
    eval (GeomAdeles F) f.hom.hom x = atWide f x := rfl

end GeometricEvaluation
end Langlands.Stabilization.TwistedElliptic
