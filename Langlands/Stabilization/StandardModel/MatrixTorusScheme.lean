import Langlands.Stabilization.StandardModel.MatrixClosureScheme
import Langlands.GroupScheme.Reductive.GeneralLinearDiagonal
import Langlands.GroupScheme.Torus.MultiplicativeTypeSubgroups
import Langlands.GroupScheme.Torus.SmoothConnectedKernelCocharacters
import Langlands.GroupScheme.Torus.UnipotentQuotientClosed
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Absolute.ParabolicTransport
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.TorusSplitUnipotenceProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Mathlib.Analysis.Complex.Convex

/-! # Matrix tori and split tori in `GL_n` over `ℂ` -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.StandardModel.MatrixClosure

open Endoscopy.Parameter

set_option autoImplicit false

variable {n : ℕ}

/-- The invertible diagonal matrix with diagonal entries `d`. -/
def diagUnit (d : Fin n → ℂˣ) : ComplexGL n :=
  Units.map (Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom (MulEquiv.piUnits.symm d)

@[simp] theorem diagUnit_val (d : Fin n → ℂˣ) :
    ((diagUnit d : ComplexGL n) : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal fun i => (d i : ℂ) :=
  rfl

theorem diagUnit_inv_val (d : Fin n → ℂˣ) :
    (((diagUnit d)⁻¹ : ComplexGL n) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal fun i => (((d i)⁻¹ : ℂˣ) : ℂ) :=
  rfl

theorem continuous_diagUnit : Continuous (diagUnit : (Fin n → ℂˣ) → ComplexGL n) := by
  rw [Units.continuous_iff]
  constructor
  · change Continuous fun d : Fin n → ℂˣ => Matrix.diagonal fun i => (d i : ℂ)
    exact Continuous.matrix_diagonal (continuous_pi fun i =>
      Units.continuous_val.comp (continuous_apply i))
  · change Continuous fun d : Fin n → ℂˣ => Matrix.diagonal fun i => (((d i)⁻¹ : ℂˣ) : ℂ)
    exact Continuous.matrix_diagonal (continuous_pi fun i =>
      Units.continuous_coe_inv.comp (continuous_apply i))

/-- A matrix torus is connected in the classical topology. -/
theorem isConnected_of_isMatrixTorus {S : Subgroup (ComplexGL n)} (hS : IsMatrixTorus S) :
    IsConnected (S : Set (ComplexGL n)) := by
  obtain ⟨r, p, a, h⟩ := hS
  have hrange : (S : Set (ComplexGL n)) = Set.range fun t : Fin r → ℂˣ =>
      p⁻¹ * diagUnit (fun i => ∏ k, t k ^ a i k) * p := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_range, h g]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have h' : p * g * p⁻¹ = diagUnit (fun i => ∏ k, t k ^ a i k) := Units.ext ht
      rw [← h']
      group
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      have h' : p * (p⁻¹ * diagUnit (fun i => ∏ k, t k ^ a i k) * p) * p⁻¹ =
          diagUnit (fun i => ∏ k, t k ^ a i k) := by group
      rw [h', diagUnit_val]
  rw [hrange]
  apply isConnected_range
  refine (continuous_const.mul (continuous_diagUnit.comp ?_)).mul continuous_const
  exact continuous_pi fun i => continuous_finsetProd _ fun k _ =>
    (continuous_apply k).zpow (a i k)

/-- The polynomial in the matrix entries computing the `(a, b)` entry of `p * g * p⁻¹`. -/
def conjEntryPoly (p : ComplexGL n) (a b : Fin n) : MvPolynomial (Fin n × Fin n) ℂ :=
  ∑ i, ∑ j, MvPolynomial.C (p.val a i * (p⁻¹ : ComplexGL n).val j b) * MvPolynomial.X (i, j)

theorem eval_conjEntryPoly (p g : ComplexGL n) (a b : Fin n) :
    MvPolynomial.eval (fun ij => g.val ij.1 ij.2) (conjEntryPoly p a b) =
      (p * g * p⁻¹).val a b := by
  simp only [conjEntryPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- If `p * y * p⁻¹` is diagonal for every `y ∈ Γ`, the same holds on the Zariski closure
of `Γ`. -/
theorem isDiagonalGL_conj_of_mem_closure {Γ : Subgroup (ComplexGL n)} (p : ComplexGL n)
    (hΓ : ∀ y ∈ Γ, GeneralLinear.IsDiagonalGL (p * y * p⁻¹)) {g : ComplexGL n}
    (hg : g ∈ closure Γ) : GeneralLinear.IsDiagonalGL (p * g * p⁻¹) := by
  intro a b hab
  have h := eval_eq_zero_of_mem_closure hg (conjEntryPoly p a b) fun y hy => by
    rw [eval_conjEntryPoly]
    exact hΓ y hy a b hab
  rwa [eval_conjEntryPoly] at h

/-- A `ℂ`-point of `GL_n` with diagonal matrix lies in the diagonal torus. -/
theorem mem_range_diagonalTorus {x : base ⟶ (glScheme n).X}
    (hx : GeneralLinear.IsDiagonalGL (ratMat n x)) :
    x ∈ (SubgroupFunctor.range
      (GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of ℂ))).carrier base := by
  have hx' : GeneralLinear.IsDiagonalGL
      (GeneralLinear.pointsEquiv (Fin n) (CommRingCat.of ℂ) base x) := by
    intro a b hab
    have h := hx a b hab
    have e : x ≫ (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).hom.hom = x :=
      Category.comp_id x
    rw [MatrixRepresentation.rationalMatrix_apply, e, Matrix.GeneralLinearGroup.map_apply] at h
    have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom h
    rw [map_zero] at h2
    simpa using h2
  rw [SubgroupFunctor.mem_range]
  exact ⟨GeneralLinear.diagonalLocusLift x hx' ≫ GeneralLinear.locusToDiagonalTorus _ _, by
    rw [Category.assoc, GeneralLinear.locusToDiagonalTorus_comp,
      GeneralLinear.diagonalLocusLift_comp]⟩

/-- The diagonal torus conjugated by the `ℂ`-point `c`. -/
def conjDiagonal (c : base ⟶ (glScheme n).X) :=
  GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of ℂ) ≫ ((glScheme n).innerIso c).hom

theorem isClosedSubgroup_conjDiagonal (c : base ⟶ (glScheme n).X) :
    IsClosedSubgroup (conjDiagonal c) :=
  (GeneralLinear.isClosedSubgroup_diagonalTorus _ _).comp_iso _

theorem constantPoint_base (c : base ⟶ (glScheme n).X) :
    (glScheme n).constantPoint c base = c := by
  rw [GroupScheme.constantPoint]
  convert Category.id_comp c
  ext
  simp

/-- A `ℂ`-point `x` with `c⁻¹ * x * c` diagonal lies in the conjugated diagonal torus. -/
theorem mem_range_conjDiagonal (c : base ⟶ (glScheme n).X) {x : base ⟶ (glScheme n).X}
    (hx : GeneralLinear.IsDiagonalGL (ratMat n (c⁻¹ * x * c))) :
    x ∈ (SubgroupFunctor.range (conjDiagonal c)).carrier base := by
  have h := mem_range_diagonalTorus hx
  rw [SubgroupFunctor.mem_range] at h ⊢
  obtain ⟨y, hy⟩ := h
  refine ⟨y, ?_⟩
  change y ≫ (GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of ℂ)).hom.hom ≫
    ((glScheme n).innerIso c).hom.hom.hom = x
  rw [← Category.assoc, hy, GroupScheme.comp_innerIso_hom, constantPoint_base]
  group

/-- The closure group scheme of a matrix torus is a split torus. -/
theorem isSplitTorus_scheme {S : Subgroup (ComplexGL n)} (hS : IsMatrixTorus S) :
    IsSplitTorus (scheme S) := by
  have hconn := connectedSpace_scheme (isConnected_of_isMatrixTorus hS)
  obtain ⟨r, p, a, h⟩ := hS
  let c : base ⟶ (glScheme n).X := (ratMatEquiv n).symm p⁻¹
  have hc : ratMat n c = p⁻¹ := (ratMatEquiv n).apply_symm_apply p⁻¹
  have hdiag : ∀ y ∈ S, GeneralLinear.IsDiagonalGL (p * y * p⁻¹) := by
    intro y hy i j hij
    obtain ⟨t, ht⟩ := (h y).1 hy
    change (p * y * p⁻¹).val i j = 0
    rw [ht, Matrix.diagonal_apply_ne _ hij]
  have hle : SubgroupFunctor.range (incl S) ≤ SubgroupFunctor.range (conjDiagonal c) := by
    refine SubgroupFunctor.range_le_of_algClosed_points (isClosedSubgroup_conjDiagonal c) ?_
    intro x hx
    rw [mem_range_incl_iff] at hx
    refine mem_range_conjDiagonal c ?_
    rw [map_mul, map_mul, map_inv, hc, inv_inv]
    exact isDiagonalGL_conj_of_mem_closure p hdiag hx
  have := (isClosedSubgroup_incl S).mono_overHom
  have := (isClosedSubgroup_conjDiagonal c).mono_overHom
  obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_range_le hle
  have hfc : IsClosedSubgroup f := by
    have h1 : IsClosedImmersion (conjDiagonal c).hom.hom.left := isClosedSubgroup_conjDiagonal c
    have h2 : IsClosedImmersion (f.hom.hom.left ≫ (conjDiagonal c).hom.hom.left) := by
      have h3 : IsClosedImmersion (incl S).hom.hom.left := isClosedSubgroup_incl S
      rw [← hf] at h3
      exact h3
    exact IsClosedImmersion.of_comp_isClosedImmersion _ (conjDiagonal c).hom.hom.left
  obtain ⟨Λ, _, _, ⟨e⟩⟩ :=
    exists_diagonalizableIso_of_isClosedSubgroup_splitTorus (isSplitTorus_splitTorus _) f hfc
  have : Smooth (Diagonalizable.groupScheme (CommRingCat.of ℂ) Λ).X.hom :=
    RelativeRoot.smooth_hom_of_iso e.symm inferInstance
  have : ConnectedSpace (Diagonalizable.groupScheme (CommRingCat.of ℂ) Λ).X.left :=
    RelativeRoot.connectedSpace_left_of_iso e.symm hconn
  have := Diagonalizable.free_of_smooth_connected ℂ Λ
  have : Module.Finite ℤ Λ := Module.Finite.iff_addGroup_fg.2 inferInstance
  exact IsSplitTorus.of_iso (e ≪≫ Diagonalizable.splitIso _
    (Module.Free.chooseBasis ℤ Λ).equivFun.toAddEquiv) (isSplitTorus_splitTorus _)

/-- The matrices of the `ℂ`-points of the image of a homomorphism into `GL_n`. -/
def pointsSubgroup {H : GroupScheme (Spec (CommRingCat.of ℂ))} (ρ : H ⟶ glScheme n) :
    Subgroup (ComplexGL n) :=
  ((SubgroupFunctor.range ρ).carrier base).map (ratMat n)

theorem mem_pointsSubgroup {H : GroupScheme (Spec (CommRingCat.of ℂ))} (ρ : H ⟶ glScheme n)
    {g : ComplexGL n} :
    g ∈ pointsSubgroup ρ ↔ ∃ y : base ⟶ H.X, ratMat n (y ≫ ρ.hom.hom) = g := by
  constructor
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y ≫ ρ.hom.hom, ⟨y, rfl⟩, rfl⟩

/-- A subgroup parametrized by `I → ℂˣ` through characters, after conjugation by `p`, is a
matrix torus. -/
theorem isMatrixTorus_of_param {I : Type} [Fintype I] {U : Subgroup (ComplexGL n)}
    (p : ComplexGL n) (w : Fin n → I → ℤ)
    (h : ∀ g : ComplexGL n, g ∈ U ↔ ∃ s : I → ℂˣ,
      (p * g * p⁻¹).val = Matrix.diagonal fun i => ((∏ a, s a ^ w i a : ℂˣ) : ℂ)) :
    IsMatrixTorus U := by
  let eq := Fintype.equivFin I
  refine ⟨Fintype.card I, p, fun i k => w i (eq.symm k), fun g => (h g).trans ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs⟩
    refine ⟨s ∘ eq.symm, hs.trans (congrArg Matrix.diagonal (funext fun i =>
      congrArg Units.val ?_))⟩
    exact (Equiv.prod_comp eq.symm fun a => s a ^ w i a).symm
  · rintro ⟨t, ht⟩
    refine ⟨t ∘ eq, ht.trans (congrArg Matrix.diagonal (funext fun i =>
      congrArg Units.val ?_))⟩
    rw [← Equiv.prod_comp eq.symm fun a => (t ∘ eq) a ^ w i a]
    simp

/-- The `ℂ`-points of the image of a split torus in `GL_n` form a matrix torus. -/
theorem isMatrixTorus_pointsSubgroup_splitTorus {I : Type} [Finite I]
    (ρ : splitTorus (Spec (CommRingCat.of ℂ)) I ⟶ glScheme n) :
    IsMatrixTorus (pointsSubgroup ρ) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let σ : MatrixRepresentation (splitTorus (Spec (CommRingCat.of ℂ)) I) (Fin n) :=
    (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).restrict ρ
  obtain ⟨B, w, hw⟩ := GeneralLinear.CocharacterDiagonal.exists_diagonalizingMatrix I σ
  let τ : (I → ℂˣ) → (base ⟶ (glScheme n).X) := fun s =>
    FlagCore.baseAffineTestIso.hom ≫ (splitTorus.algebraPointsEquiv I ℂ).symm s ≫ ρ.hom.hom
  let D : (I → ℂˣ) → ComplexGL n := fun s =>
    GeneralLinear.CocharacterDiagonal.diagonalMatrix
      (fun j => splitTorus.exponentValue I s (Multiplicative.ofAdd (w j)))
  have hD : ∀ s, ((D s : ComplexGL n) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal fun i => ((∏ a, s a ^ w i a : ℂˣ) : ℂ) := fun s => rfl
  have hτ : ∀ s, ratMat n (τ s) = B * D s * B⁻¹ := by
    intro s
    have h1 : ratMat n (τ s) = GeneralLinear.CocharacterDiagonal.matrixAt I σ s := by
      rw [FlagCore.rationalMatrix_baseAffineTestIso, GeneralLinear.CocharacterDiagonal.matrixAt,
        MatrixRepresentation.affineMatrix_restrict]
    have hB : Matrix.GeneralLinearGroup.map (algebraMap ℂ ℂ) B = B := by
      apply Units.ext
      ext i j
      rfl
    have h2 := hw ℂ s
    rw [hB, ← h1] at h2
    have h3 : B⁻¹ * ratMat n (τ s) * B = D s := h2
    rw [← h3]
    group
  refine isMatrixTorus_of_param B⁻¹ w fun g => ?_
  rw [mem_pointsSubgroup]
  constructor
  · rintro ⟨y, rfl⟩
    let z : (algSpec (CommRingCat.of ℂ)).obj (op (CommAlgCat.of (CommRingCat.of ℂ) ℂ)) ⟶
        (splitTorus (Spec (CommRingCat.of ℂ)) I).X := FlagCore.baseAffineTestIso.inv ≫ y
    let s := splitTorus.algebraPointsEquiv I ℂ z
    have hy : τ s = y ≫ ρ.hom.hom := by
      simp only [τ, s, z, MulEquiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id_assoc]
    refine ⟨s, ?_⟩
    rw [← hy, hτ, inv_inv, ← hD s]
    congr 1
    group
  · rintro ⟨s, hs⟩
    refine ⟨FlagCore.baseAffineTestIso.hom ≫ (splitTorus.algebraPointsEquiv I ℂ).symm s, ?_⟩
    have h1 : B⁻¹ * g * B⁻¹⁻¹ = D s := Units.ext (hs.trans (hD s).symm)
    rw [Category.assoc]
    change ratMat n (τ s) = g
    rw [hτ, ← h1]
    group

/-- The `ℂ`-points of the image of a torus in `GL_n` form a matrix torus. -/
theorem isMatrixTorus_pointsSubgroup {H : GroupScheme (Spec (CommRingCat.of ℂ))}
    (hH : IsTorus H) (ρ : H ⟶ glScheme n) : IsMatrixTorus (pointsSubgroup ρ) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := IsTorus.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting hH
  have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, e.hom_inv_id]
    rfl
  have : pointsSubgroup ρ = pointsSubgroup (e.inv ≫ ρ) := by
    ext g
    rw [mem_pointsSubgroup, mem_pointsSubgroup]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y ≫ e.hom.hom.hom, ?_⟩
      rw [Grp.comp_hom_hom, Category.assoc, reassoc_of% he]
    · rintro ⟨y, rfl⟩
      exact ⟨y ≫ e.inv.hom.hom, by rw [Grp.comp_hom_hom, Category.assoc]⟩
  rw [this]
  exact isMatrixTorus_pointsSubgroup_splitTorus _

end Langlands.Stabilization.StandardModel.MatrixClosure
