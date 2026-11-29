import Langlands.TraceFormula.DivisionAutomorphicGlobalization
import Langlands.Algebra.CentralSimpleScalarExtension
import Mathlib.Algebra.Polynomial.Laurent

/-! # Scalar subgroups of the coefficient points of division units -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Topology
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme

namespace Langlands.TraceFormula

variable (K A : Type) [Field K] [DivisionRing A] [Algebra K A] [FiniteDimensional K A]

local notation "b" => Module.finBasis K A
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme b

set_option maxHeartbeats 1800000

section Algebraic

variable (R : CommAlgCat (CommRingCat.of K))

@[simp] theorem affinePointsEquiv_algebraUnitsScalar (t : Rˣ) :
    FiniteAlgebraUnits.affinePointsEquiv b R (algebraUnitsScalar K A R t) =
      Units.map (algebraMap R (R ⊗[K] A)) t :=
  (FiniteAlgebraUnits.affinePointsEquiv b R).apply_symm_apply _

/-- Scalar units commute with all coefficient points. -/
theorem algebraUnitsScalar_commute (t : Rˣ) (x : (Gₐ).affinePoints R) :
    Commute (algebraUnitsScalar K A R t) x := by
  change algebraUnitsScalar K A R t * x = x * algebraUnitsScalar K A R t
  let E := FiniteAlgebraUnits.affinePointsEquiv b R
  apply E.injective
  rw [map_mul, map_mul, show E (algebraUnitsScalar K A R t) =
    Units.map (algebraMap R (R ⊗[K] A)) t from E.apply_symm_apply _]
  apply Units.ext
  exact Algebra.commutes (↑t : R) (FiniteAlgebraUnits.affinePointsEquiv b R x : R ⊗[K] A)

/-- Scalar inclusion is natural in the coefficient algebra. -/
theorem algebraUnitsScalar_map {S : CommAlgCat (CommRingCat.of K)} (f : R ⟶ S) (t : Rˣ) :
    (Gₐ).affinePointMap f (algebraUnitsScalar K A R t) =
      algebraUnitsScalar K A S (Units.map f.hom.toRingHom.toMonoidHom t) := by
  apply (FiniteAlgebraUnits.affinePointsEquiv b S).injective
  change FiniteAlgebraUnits.affinePointsEquiv b S
    ((algSpec (CommRingCat.of K)).map f.op ≫ _) = _
  rw [FiniteAlgebraUnits.affinePointsEquiv_naturality,
    affinePointsEquiv_algebraUnitsScalar K A R t,
    affinePointsEquiv_algebraUnitsScalar K A S (Units.map f.hom.toRingHom.toMonoidHom t)]
  apply Units.ext
  change (Algebra.TensorProduct.map f.hom (AlgHom.id K A)) ((t : R) ⊗ₜ[K] 1) =
    f.hom (t : R) ⊗ₜ[K] 1
  simpa only [AlgHom.id_apply] using
    Algebra.TensorProduct.map_tmul f.hom (AlgHom.id K A) (t : R) (1 : A)

private def scalarFunctional : A →ₗ[K] K :=
  (Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : A) ≠ 0)).choose

private theorem scalarFunctional_one : scalarFunctional K A 1 = 1 :=
  (Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : A) ≠ 0)).choose_spec

/-- A linear retraction of the coefficient scalar inclusion. -/
private def scalarCoordinate : (R ⊗[K] A) →ₗ[R] R :=
  (TensorProduct.AlgebraTensorModule.rid K R R).toLinearMap.comp
    ((scalarFunctional K A).baseChange R)

@[simp] private theorem scalarCoordinate_tmul (r : R) (a : A) :
    scalarCoordinate K A R (r ⊗ₜ[K] a) = algebraMap K R (scalarFunctional K A a) * r := by
  rw [scalarCoordinate, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]

@[simp] private theorem scalarCoordinate_algebraMap (r : R) :
    scalarCoordinate K A R (algebraMap R (R ⊗[K] A) r) = r := by
  change scalarCoordinate K A R (r ⊗ₜ[K] (1 : A)) = r
  rw [scalarCoordinate_tmul, scalarFunctional_one, map_one, one_mul]

/-- Commutation with the images of the original division units forces an actual
scalar coefficient point, over any commutative coefficient algebra. -/
theorem mem_scalar_range_of_commutes_units [Algebra.IsCentral K A]
    (x : (Gₐ).affinePoints R)
    (hx : ∀ a : Aˣ, Commute (Units.map (Algebra.TensorProduct.includeRight :
      A →ₐ[K] R ⊗[K] A).toMonoidHom a) (FiniteAlgebraUnits.affinePointsEquiv b R x)) :
    x ∈ (algebraUnitsScalar K A R).range := by
  let x' := FiniteAlgebraUnits.affinePointsEquiv b R x
  have hc (a : A) : Commute ((1 : R) ⊗ₜ[K] a) (x' : R ⊗[K] A) := by
    by_cases ha : a = 0
    · simp [ha]
    · exact congrArg Units.val (hx (Units.mk0 a ha)).eq
  have hs (z : R ⊗[K] A) (hz : ∀ a : A, Commute ((1 : R) ⊗ₜ[K] a) z) :
      z = algebraMap R (R ⊗[K] A) (scalarCoordinate K A R z) := by
    let F : Module.End K A := (scalarFunctional K A).smulRight (1 : A)
    obtain ⟨t, ht⟩ := Langlands.CentralSimple.mulLeftRight_surjective K A F
    have hmul (a c : A) (w : R ⊗[K] A) :
        ((AlgHom.mulLeftRight K A (a ⊗ₜ[K] MulOpposite.op c)).baseChange R) w =
          (1 ⊗ₜ[K] a) * w * (1 ⊗ₜ[K] c) := by
      induction w using TensorProduct.inductionOn with
      | tmul r d => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
      | add w w' hw hw' => simp [hw, hw', mul_add, add_mul]
    have he (s : A ⊗[K] Aᵐᵒᵖ) : ((AlgHom.mulLeftRight K A s).baseChange R) z =
        ((AlgHom.mulLeftRight K A s).baseChange R) 1 * z := by
      induction s using TensorProduct.inductionOn with
      | tmul a c =>
        rw [show c = MulOpposite.op c.unop from (MulOpposite.op_unop c).symm,
          hmul, hmul, mul_one, mul_assoc,
          ← (hz c.unop).eq, ← mul_assoc]
      | add s s' ih ih' => simp [ih, ih', add_mul]
    have hF (w : R ⊗[K] A) : F.baseChange R w =
        algebraMap R (R ⊗[K] A) (scalarCoordinate K A R w) := by
      induction w using TensorProduct.inductionOn with
      | tmul r a =>
        rw [LinearMap.baseChange_tmul, scalarCoordinate_tmul, Algebra.TensorProduct.algebraMap_apply]
        change r ⊗ₜ[K] (scalarFunctional K A a • (1 : A)) = _
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
      | add w w' hw hw' => rw [map_add, map_add, map_add, hw, hw']
    have hF1 : F.baseChange R (1 : R ⊗[K] A) = 1 := by
      rw [hF, ← map_one (algebraMap R (R ⊗[K] A)), scalarCoordinate_algebraMap]
    simpa only [ht, hF1, one_mul, hF z] using (he t).symm
  have h₁ := hs (x' : R ⊗[K] A) hc
  let c := scalarCoordinate K A R (x' : R ⊗[K] A)
  let d := scalarCoordinate K A R ↑(x'⁻¹)
  have hcd : c * d = 1 := by
    have h : algebraMap R (R ⊗[K] A) c * (↑(x'⁻¹) : R ⊗[K] A) = 1 := by
      rw [← h₁, Units.mul_inv]
    have he := congrArg (scalarCoordinate K A R) h
    rw [← Algebra.smul_def, map_smul, smul_eq_mul,
      ← map_one (algebraMap R (R ⊗[K] A)), scalarCoordinate_algebraMap] at he
    exact he
  refine ⟨⟨c, d, hcd, by rwa [mul_comm]⟩, (FiniteAlgebraUnits.affinePointsEquiv b R).injective ?_⟩
  rw [affinePointsEquiv_algebraUnitsScalar]
  exact Units.ext h₁.symm

/-- The centre of the coefficient-point group consists exactly of the actual scalar units. -/
theorem algebraUnitsScalar_range [Algebra.IsCentral K A] :
    (algebraUnitsScalar K A R).range = Subgroup.center ((Gₐ).affinePoints R) := by
  ext x
  rw [Subgroup.mem_center_iff]
  constructor
  · rintro ⟨t, rfl⟩ y
    exact (algebraUnitsScalar_commute K A R t y).eq.symm
  · intro hx
    apply mem_scalar_range_of_commutes_units
    intro a
    let E := FiniteAlgebraUnits.affinePointsEquiv b R
    let u := Units.map (Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A).toMonoidHom a
    have hu := congrArg E (hx (E.symm u))
    rw [map_mul, map_mul, E.apply_symm_apply] at hu
    exact hu

section Topology

variable [TopologicalSpace R]

private def laurentUnit : (LaurentPolynomial K)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

/-- Every coordinate function on scalar points is the evaluation of a Laurent
polynomial at the scalar unit. -/
theorem continuous_algebraUnitsScalar [IsTopologicalRing R] :
    Continuous[inferInstance, (Gₐ).affinePointsTopologicalSpace R] (algebraUnitsScalar K A R) := by
  let L := CommAlgCat.of K (LaurentPolynomial K)
  let U := algebraUnitsScalar K A L (laurentUnit K)
  let ev (t : Rˣ) : LaurentPolynomial K →ₐ[K] R :=
    { toRingHom := LaurentPolynomial.eval₂ (algebraMap K R) t
      commutes' := LaurentPolynomial.eval₂_C _ _ }
  have he (t : Rˣ) : Units.map (ev t).toMonoidHom (laurentUnit K) = t := by
    apply Units.ext
    change LaurentPolynomial.eval₂ (algebraMap K R) t (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have hs (t : Rˣ) :
      (Gₐ).affinePointMap (CommAlgCat.ofHom (ev t)) U = algebraUnitsScalar K A R t := by
    rw [algebraUnitsScalar_map]
    exact congrArg (algebraUnitsScalar K A R) (he t)
  apply ((Gₐ).continuous_affinePoints_iff R _).mpr
  intro a
  let q := (Gₐ).affinePointEvaluation L U a
  have hq (t : Rˣ) : (Gₐ).affinePointEvaluation R (algebraUnitsScalar K A R t) a =
      LaurentPolynomial.eval₂ (algebraMap K R) t q := by
    rw [← hs t, (Gₐ).affinePointEvaluation_map]
    rfl
  simp_rw [hq]
  induction q using LaurentPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | C_mul_T n c =>
    simp only [LaurentPolynomial.eval₂_C_mul_T]
    exact continuous_const.mul (Units.continuous_val.comp (continuous_zpow n))

private theorem continuous_tensorCoordinate (i : Fin (Module.finrank K A)) :
    Continuous[(Gₐ).affinePointsTopologicalSpace R, inferInstance]
      (fun x => ((b).baseChange R).repr (FiniteAlgebraUnits.affinePointsEquiv b R x).val i) := by
  let D := FiniteAlgebraUnits.candidateRing b
  let E := FiniteAlgebraUnits.affinePointsEquiv b R
  let q : Γ((Gₐ).X.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of D)).inv
      (algebraMap (FiniteAlgebraUnits.coordinateRing K _) D (MvPolynomial.X i))
  convert (Gₐ).continuous_affinePointEvaluation R q using 1
  funext x
  obtain ⟨u, rfl⟩ := E.symm.surjective x
  let f := CommAlgCat.ofHom (FiniteAlgebraUnits.unitCoefficientMap b u)
  have hf : E.symm u = (algSpec (CommRingCat.of K)).map f.op := by
    apply E.injective
    rw [E.apply_symm_apply]
    have h := Corepresented.affinePointsEquiv_map (FiniteAlgebraUnits.functor K A)
      (FiniteAlgebraUnits.corepresentableBy b) R f
    exact (h.trans (FiniteAlgebraUnits.algebraicPoint_unitCoefficientMap b u)).symm
  change ((b).baseChange R).repr (E (E.symm u)).val i =
    (Gₐ).affinePointEvaluation R (E.symm u) q
  rw [E.apply_symm_apply, hf]
  change ((b).baseChange R).repr u.val i =
    (((Spec.map (CommRingCat.ofHom f.hom.toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom) q)
  rw [Scheme.ΓSpecIso_naturality]
  change ((b).baseChange R).repr u.val i =
    FiniteAlgebraUnits.unitCoefficientMap b u ((Scheme.ΓSpecIso (CommRingCat.of D)).hom q)
  simp [q, D, FiniteAlgebraUnits.coefficientMap]

variable [IsTopologicalRing R]

private theorem continuous_scalarCoordinate :
    Continuous[(Gₐ).affinePointsTopologicalSpace R, inferInstance]
      (fun x => scalarCoordinate K A R (FiniteAlgebraUnits.affinePointsEquiv b R x).val) := by
  let : TopologicalSpace ((Gₐ).affinePoints R) := (Gₐ).affinePointsTopologicalSpace R
  have he (z : R ⊗[K] A) : scalarCoordinate K A R z =
      ∑ i, ((b).baseChange R).repr z i * algebraMap K R (scalarFunctional K A (b i)) := by
    conv_lhs => rw [← ((b).baseChange R).sum_repr z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Module.Basis.baseChange_apply, scalarCoordinate_tmul, mul_one]
    rfl
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_tensorCoordinate K A R i).mul continuous_const

/-- The actual scalar inclusion induces the coefficient units topology. -/
theorem isEmbedding_algebraUnitsScalar :
    @IsEmbedding Rˣ ((Gₐ).affinePoints R) inferInstance
      ((Gₐ).affinePointsTopologicalSpace R) (algebraUnitsScalar K A R) := by
  let : TopologicalSpace ((Gₐ).affinePoints R) := (Gₐ).affinePointsTopologicalSpace R
  let E := FiniteAlgebraUnits.affinePointsEquiv b R
  let d (x : (Gₐ).affinePoints R) := scalarCoordinate K A R (E x).val
  let D (x : (Gₐ).affinePoints R) : R × Rᵐᵒᵖ := (d x, MulOpposite.op (d x⁻¹))
  have hd : Continuous[(Gₐ).affinePointsTopologicalSpace R, inferInstance] d :=
    continuous_scalarCoordinate K A R
  have hD : Continuous[(Gₐ).affinePointsTopologicalSpace R, inferInstance] D :=
    hd.prodMk ((MulOpposite.opHomeomorph.continuous.comp hd).comp
      ((Gₐ).affinePointsContinuousInv R).continuous_inv)
  have he (t : Rˣ) : d (algebraUnitsScalar K A R t) = t := by
    have ht : E (algebraUnitsScalar K A R t) = Units.map (algebraMap R (R ⊗[K] A)) t :=
      E.apply_symm_apply _
    change scalarCoordinate K A R (E (algebraUnitsScalar K A R t)).val = _
    rw [ht]
    exact scalarCoordinate_algebraMap K A R _
  have hcomp : D ∘ algebraUnitsScalar K A R = Units.embedProduct R := by
    funext t
    change (d (algebraUnitsScalar K A R t),
      MulOpposite.op (d ((algebraUnitsScalar K A R t)⁻¹))) = _
    rw [← map_inv, he, he]
    rfl
  exact .of_comp (continuous_algebraUnitsScalar K A R) hD
    (hcomp ▸ Units.isEmbedding_embedProduct)

/-- The actual centre of the point group of a central division algebra is a
closed embedded copy of the coefficient units. -/
theorem isClosedEmbedding_algebraUnitsScalar [T2Space R] [Algebra.IsCentral K A] :
    @IsClosedEmbedding Rˣ ((Gₐ).affinePoints R) inferInstance
      ((Gₐ).affinePointsTopologicalSpace R) (algebraUnitsScalar K A R) := by
  let : TopologicalSpace ((Gₐ).affinePoints R) := (Gₐ).affinePointsTopologicalSpace R
  let : IsTopologicalGroup ((Gₐ).affinePoints R) := (Gₐ).affinePointsIsTopologicalGroup R
  let : T2Space ((Gₐ).affinePoints R) := (Gₐ).affinePointsT2Space R
  refine ⟨isEmbedding_algebraUnitsScalar K A R, ?_⟩
  have hc : Set.range (algebraUnitsScalar K A R) =
      ⋂ y : (Gₐ).affinePoints R, {x | y * x = x * y} := by
    change ((algebraUnitsScalar K A R).range : Set ((Gₐ).affinePoints R)) = _
    rw [algebraUnitsScalar_range]
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_center_iff]
  rw [hc]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)

end Topology
end Algebraic

end Langlands.TraceFormula
