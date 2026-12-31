import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitarySplitting

/-! # Galois action in the two coordinates of a unitary splitting -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.SU3Root GroupScheme.HermitianMatrix
open Langlands.Shimura.AlgebraInvolution.SchemeModel

universe u

namespace PairExpansionUnitary

set_option backward.isDefEq.respectTransparency false

attribute [local instance] sectionsSAlgebra sectionsScalarTower
  Algebra.TensorProduct.rightAlgebra

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  (j : E →ₐ[F] AlgebraicClosure F) (H : Form (fieldInvolution F E) (Fin 4))

local notation "K" => AlgebraicClosure F
local notation "C" => CommRingCat.of K
local notation "β" => scalarBaseMap F K
local notation "G" => GroupModel.groupScheme F E H
local notation "V" => SpecialLinear.groupScheme (Fin 4) C
local notation "R[" T "]" => restrictedSections F K T
local notation "A[" T "]" => SpecialLinear.WeilRoot.tensorAlgebra F E (Functor.obj (Over.map β) T)
local notation "T₀" => Over.mk (𝟙 (Spec C))
local notation "U" => Functor.obj (Over.map β) T₀
local notation "M" => Matrix (Fin 4) (Fin 4) K

section Coefficients

variable (T : Over (Spec (CommRingCat.of (AlgebraicClosure F))))

private def coeff : A[T] ≃+* (R[T] × R[T]) := by
  let i := (IsScalarTower.toAlgHom F K R[T]).comp j
  letI : Algebra E R[T] := i.toRingHom.toAlgebra
  letI : IsScalarTower F E R[T] := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  exact (QuasiSplitUnitary.tensorSplit R[T] (conjugation F E) (conjugation_ne_one F E)).toRingEquiv

private theorem coeff_tmul (e : E) (r : R[T]) :
    coeff j T (e ⊗ₜ[F] r) =
      (r * algebraMap K R[T] (j e), r * algebraMap K R[T] (j (conjugation F E e))) := by
  let i := (IsScalarTower.toAlgHom F K R[T]).comp j
  let : Algebra E R[T] := i.toRingHom.toAlgebra
  let : IsScalarTower F E R[T] := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  exact QuasiSplitUnitary.tensorSplit_tmul R[T] (conjugation F E) (conjugation_ne_one F E) e r

private theorem coeff_bar (x : A[T]) :
    coeff j T ((SU3Root.SchemeModel.coefficientInvolution F E ((Over.map β).obj T)).bar x) =
      (coeff j T x).swap := by
  let i := (IsScalarTower.toAlgHom F K R[T]).comp j
  let : Algebra E R[T] := i.toRingHom.toAlgebra
  let : IsScalarTower F E R[T] := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  exact QuasiSplitUnitary.tensorSplit_scalarConjugation R[T] (conjugation F E)
    (conjugation_ne_one F E) x

private def split : (T ⟶ (overClosure G).X) ≃* Matrix.SpecialLinearGroup (Fin 4) Γ(T.left, ⊤) :=
  let e := coeff j T
  (baseChangePointsEquiv β G T).trans <|
    (GroupModel.pointsEquiv F E H ((Over.map β).obj T)).trans <|
    splitEquiv (HermitianMatrix.SchemeModel.tensorForm F E H ((Over.map β).obj T))
      ((RingHom.fst _ _).comp e.toRingHom) ((RingHom.snd _ _).comp e.toRingHom)
      (fun x => (congrArg Prod.fst (coeff_bar j T x)).symm)
      (fun _ _ h₁ h₂ => e.injective (Prod.ext h₁ h₂))
      (fun r s => ⟨e.symm (r,s), congrArg Prod.fst (e.apply_symm_apply (r,s)),
        congrArg Prod.snd (e.apply_symm_apply (r,s))⟩)

private theorem split_apply (x : T ⟶ (overClosure G).X) (a b : Fin 4) :
    (split j H T x).val a b = (coeff j T
      (((GroupModel.pointsEquiv F E H ((Over.map β).obj T)
        (baseChangePointsEquiv β G T x)).val : Matrix (Fin 4) (Fin 4) _) a b)).1 := rfl

private theorem coeff_natural {T T' : Over (Spec C)} (a : T' ⟶ T) (x : A[T]) :
    (coeff j T' (SpecialLinear.WeilRoot.tensorMap F E ((Over.map β).map a) x)).1 =
      a.left.appTop (coeff j T x).1 := by
  induction x using TensorProduct.inductionOn with
  | tmul e r =>
    change (coeff j T' (e ⊗ₜ[F] (a.left.appTop r : R[T']))).1 = _
    rw [coeff_tmul, coeff_tmul]
    change _ * _ = a.left.appTop (r * algebraMap K R[T] (j e))
    rw [map_mul]
    exact congrArg (a.left.appTop r * ·) (((algΓ C).map a).unop.hom.commutes (j e)).symm
  | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]

private theorem split_natural {T T' : Over (Spec C)} (a : T' ⟶ T) (x : T ⟶ (overClosure G).X) :
    split j H T' (a ≫ x) = Matrix.SpecialLinearGroup.map a.left.appTop.hom (split j H T x) := by
  apply Subtype.ext
  ext r s
  change (split j H T' (a ≫ x)).val r s = a.left.appTop ((split j H T x).val r s)
  rw [split_apply, split_apply, baseChangePointsEquiv_naturality,
    GroupModel.pointsEquiv_naturality, Matrix.map_apply]
  exact coeff_natural j a _

private def splitting : overClosure G ≅ V :=
  isoOfPointModels (fun T => Matrix.SpecialLinearGroup (Fin 4) Γ(T.left, ⊤))
    (fun a => Matrix.SpecialLinearGroup.map a.left.appTop.hom)
    (split j H) (SpecialLinear.pointsEquiv (Fin 4) C)
    (split_natural j H) (fun {_ _} a y => SpecialLinear.pointsEquiv_naturality a y)

private theorem splitting_apply (x : rationalPoints (overClosure G)) :
    SpecialLinear.pointsEquiv (Fin 4) C T₀ (rationalPoints.map (splitting j H).hom x) =
      split j H T₀ x :=
  isoOfPointModels_hom _ _ _ _ (split_natural j H)
    (fun {_ _} a y => SpecialLinear.pointsEquiv_naturality a y) T₀ x

end Coefficients

section Coordinates

set_option maxRecDepth 3000

private def evalSL (D : CommRingCat.{u}) :
    Matrix.SpecialLinearGroup (Fin 4) Γ(Spec D, ⊤) ≃* Matrix.SpecialLinearGroup (Fin 4) D where
  toFun := Matrix.SpecialLinearGroup.map (Scheme.ΓSpecIso D).hom.hom
  invFun := Matrix.SpecialLinearGroup.map (Scheme.ΓSpecIso D).inv.hom
  left_inv x := by
    apply Subtype.ext
    ext a b
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso D).hom_inv_id (x.val a b)
  right_inv x := by
    apply Subtype.ext
    ext a b
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso D).inv_hom_id (x.val a b)
  map_mul' := map_mul _

private def geomSplit : Geom G ≃* Matrix.SpecialLinearGroup (Fin 4) K :=
  ((geomEquiv G).symm.trans (split j H T₀)).trans (evalSL C)

private def coord : Geom G →* M :=
  Matrix.SpecialLinearGroup.coeMonoidHom.comp (geomSplit j H).toMonoidHom

private theorem coord_apply (t : Geom G) : coord j H t =
    (SpecialLinear.pointsEquiv (Fin 4) C T₀
      (rationalPoints.map (splitting j H).hom ((geomEquiv G).symm t))).val.map
        (Scheme.ΓSpecIso C).hom := by
  rw [splitting_apply]
  rfl

local notation "𝓗" => HermitianMatrix.SchemeModel.tensorForm F E H U

private def testPoint (t : Geom G) : U ⟶ (G).X :=
  baseChangePointsEquiv β G T₀ ((geomEquiv G).symm t)

private theorem testPoint_left (t : Geom G) : (testPoint H t).left = t.left := by
  rw [testPoint, baseChangePointsEquiv_left]
  exact (GaloisPointComparison.baseChangeCoeffEquiv_left F K G ((geomEquiv G).symm t)).symm.trans
    (congrArg (fun x : Geom G => x.left) ((geomEquiv G).apply_symm_apply t))

private def testMap (σ : Gal F) : U ⟶ U :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change _ ≫ (𝟙 _ ≫ β) = 𝟙 _ ≫ β
    rw [Category.id_comp]
    exact Over.w ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op))

private theorem testPoint_smul (σ : Gal F) (t : Geom G) :
    testPoint H (σ • t) = testMap σ ≫ testPoint H t := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, testPoint_left, testPoint_left]
  rfl

private def model (t : Geom G) : specialUnitarySubgroup 𝓗 :=
  GroupModel.pointsEquiv F E H U (testPoint H t)

private def first : A[T₀] →+* K :=
  (Scheme.ΓSpecIso C).hom.hom.comp ((RingHom.fst _ _).comp (coeff j T₀).toRingHom)

private def second : A[T₀] →+* K :=
  (Scheme.ΓSpecIso C).hom.hom.comp ((RingHom.snd _ _).comp (coeff j T₀).toRingHom)

private theorem first_bar (x : A[T₀]) :
    second j x = first j ((SU3Root.SchemeModel.coefficientInvolution F E U).bar x) :=
  congrArg (Scheme.ΓSpecIso C).hom (congrArg Prod.fst (coeff_bar j T₀ x)).symm

private theorem coord_model (t : Geom G) :
    coord j H t = (splitSL 𝓗 (first j) (model H t)).val := rfl

private theorem eval_scalar (x : K) :
    (Scheme.ΓSpecIso C).hom (algebraMap K R[T₀] x) = x := by
  change (Scheme.ΓSpecIso C).hom (Scheme.Hom.appTop (𝟙 (Spec C)) ((Scheme.ΓSpecIso C).inv x)) = _
  simp

private theorem first_tmul (e : E) (r : R[T₀]) :
    first j (e ⊗ₜ[F] r) = (Scheme.ΓSpecIso C).hom r * j e := by
  change (Scheme.ΓSpecIso C).hom (coeff j T₀ (e ⊗ₜ[F] r)).1 = _
  rw [coeff_tmul]
  exact (map_mul (Scheme.ΓSpecIso C).hom.hom r _).trans (congrArg (_ * ·) (eval_scalar (j e)))

private theorem second_tmul (e : E) (r : R[T₀]) :
    second j (e ⊗ₜ[F] r) = (Scheme.ΓSpecIso C).hom r * j (conjugation F E e) := by
  change (Scheme.ΓSpecIso C).hom (coeff j T₀ (e ⊗ₜ[F] r)).2 = _
  rw [coeff_tmul]
  exact (map_mul (Scheme.ΓSpecIso C).hom.hom r _).trans (congrArg (_ * ·) (eval_scalar _))

private theorem eval_testMap (σ : Gal F) (r : R[T₀]) :
    (Scheme.ΓSpecIso C).hom ((testMap σ).left.appTop r) = σ ((Scheme.ΓSpecIso C).hom r) := by
  change (Scheme.ΓSpecIso C).hom ((Spec.map (CommRingCat.ofHom σ.toRingHom)).appTop r) = _
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
  rfl

private theorem coeff_smul (σ : Gal F) (p : A[T₀] →+* K)
    (hp : ∀ (e : E) (r : R[T₀]), p (e ⊗ₜ[F] r) = (Scheme.ΓSpecIso C).hom r * σ (j e))
    (x : A[T₀]) : p (SpecialLinear.WeilRoot.tensorMap F E (testMap σ) x) = σ (first j x) := by
  induction x using TensorProduct.inductionOn with
  | tmul e r =>
    change p (e ⊗ₜ[F] ((testMap σ).left.appTop r : R[T₀])) = _
    rw [hp, eval_testMap, first_tmul, map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem model_smul (σ : Gal F) (p : A[T₀] →+* K)
    (hp : ∀ (e : E) (r : R[T₀]), p (e ⊗ₜ[F] r) = (Scheme.ΓSpecIso C).hom r * σ (j e))
    (t : Geom G) : (splitSL 𝓗 p (model H (σ • t))).val = (coord j H t).map σ := by
  rw [coord_model]
  change ((model H (σ • t)).val : Matrix (Fin 4) (Fin 4) A[T₀]).map p =
    (((model H t).val : Matrix (Fin 4) (Fin 4) A[T₀]).map (first j)).map σ
  unfold model
  rw [testPoint_smul, GroupModel.pointsEquiv_naturality]
  ext a b
  exact coeff_smul j σ p hp _

private theorem split_pair {A R : Type u} [CommRing A] [CommRing R]
    {c : RingInvolution A} (J : Form c (Fin 4))
    (p q : A →+* R) (hpq : ∀ x, q x = p (c.bar x))
    (B : Matrix (Fin 4) (Fin 4) R) (hB : (J.gram : Matrix (Fin 4) (Fin 4) A).map p * B = 1)
    (x : specialUnitarySubgroup J) :
    (splitSL J p x).val * B * (splitSL J q x).valᵀ = B := by
  have hInv : ((J.gram⁻¹ : GeneralLinearGroup (Fin 4) A) : Matrix (Fin 4) (Fin 4) A).map p = B := by
    rw [← Matrix.mul_one (((J.gram⁻¹ : GeneralLinearGroup (Fin 4) A) :
      Matrix (Fin 4) (Fin 4) A).map p), ← hB, ← Matrix.mul_assoc, gram_inv_map_mul,
      Matrix.one_mul]
  rw [← splitSL_conj J p q hpq x, Matrix.mul_assoc _ _ B, hB, Matrix.mul_one,
    Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul,
    mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one, Matrix.mul_one, hInv]

private theorem gram_first :
    ((𝓗).gram : Matrix (Fin 4) (Fin 4) A[T₀]).map (first j) =
      (H.gram : Matrix (Fin 4) (Fin 4) E).map j := by
  rw [HermitianMatrix.SchemeModel.tensorForm_gram]
  ext a b
  change first j ((H.gram.val a b) ⊗ₜ[F] (1 : R[T₀])) = j (H.gram.val a b)
  rw [first_tmul, map_one, one_mul]

private theorem coord_galois (σ : Gal F) (hσ : ∀ x, σ (j x) = j (conjugation F E x))
    (t : Geom G) :
    let B := ((H.gram⁻¹ : GeneralLinearGroup (Fin 4) E) : Matrix (Fin 4) (Fin 4) E).map j
    coord j H (σ • t) * B * ((coord j H t).map σ)ᵀ = B := by
  intro B
  rw [← model_smul j H σ (second j) (by intro e r; rw [second_tmul, hσ]) t, coord_model]
  apply split_pair _ _ _ (first_bar j)
  rw [gram_first]
  exact gram_map_mul_inv H j.toRingHom

end Coordinates

end PairExpansionUnitary

open PairExpansionUnitary in
theorem pairExpansionUnitarySplitting : PairExpansionUnitarySplittingStatement.{u} := by
  intro F E _ _ _ _ _ j H g c b
  refine ⟨GroupModel.isConnectedReductive F E H 0, splitting j H, coord j H,
    coord_apply j H, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ h => (geomSplit j H).injective (Subtype.ext h)
  · exact fun t => (geomSplit j H t).property
  · intro X hX
    obtain ⟨t, ht⟩ := (geomSplit j H).surjective ⟨X, hX⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  · intro σ
    refine ⟨?_, coord_galois j H σ⟩
    intro hσ t
    rw [coord_model]
    exact model_smul j H σ (first j) (by intro e r; rw [first_tmul, hσ]) t

end Langlands.Stabilization.TwistedElliptic
