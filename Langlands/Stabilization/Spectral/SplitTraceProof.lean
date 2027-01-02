import Langlands.Stabilization.Spectral.SplitTrace
import Langlands.GroupScheme.Lie.FiniteAction
import Langlands.Global.InfiniteAdelicAdjointDerivative
import Langlands.Global.InfiniteAdelicLeviWeightBasis
import Langlands.Global.InfiniteAdelicTangentKernelBijective
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.GroupScheme.MatrixRepresentation.TorusCharacterDiagonalization
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.MultiplicativePointTopology
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Lie.AdjointDominance
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.Automorphic.GroupSchemeAdaptedCasimirWithForm

/-! # Orthogonality and positivity on the split centre -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Manifold ContDiff Matrix NNReal
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme.MatrixRepresentation
open Langlands.Geometry.Manifold.MatrixCoefficientLie
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.Spectral

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
local notation "R" => CommRingCat.of F
set_option quotPrecheck false in
local notation "C" => CommAlgCat.{0} (CommRingCat.of F)

private theorem differentWeights [Infinite F] {j : T.toGrp ⟶ G}
    (hT : IsSplitTorus T.toGrp) (hj : IsCentral j)
    {ρ : MatrixRepresentation G (Fin n)} {χ : Fin n → rationalCharacters T.toGrp}
    (hd : HasTorusCharacterDiagonal ρ j χ) (A : C) (g : G.affinePoints A)
    {i k : Fin n} (h : χ i ≠ χ k) : (ρ.affineMatrix A g).val i k = 0 := by
  let S := CommAlgCat.of R F
  let z (x : affinePoints T.toGrp S) (a : Fin n) :=
    (Gm.affineUnitsEquiv R S (x ≫ (χ a).toMul.hom.hom)).val
  obtain ⟨x, hx⟩ : ∃ x, z x i ≠ z x k := by
    by_contra! hh
    apply h
    apply Additive.toMul.injective
    apply Grp.hom_ext
    apply hT.hom_ext_kpoints
    intro y
    apply (cancel_epi (ringTestSelfIso F).hom).mp
    rw [← Category.assoc, ← Category.assoc]
    exact (Gm.affineUnitsEquiv R S).injective (Units.ext (hh ((ringTestSelfIso F).hom ≫ y)))
  let f : S ⟶ A := CommAlgCat.ofHom (Algebra.ofId F A)
  let t := affinePointMap T.toGrp f x
  have hc : (t ≫ j.hom.hom) * g = g * (t ≫ j.hom.hom) := by
    simpa only [Category.id_comp] using (hj _ t _ (𝟙 _) g).eq
  have he := congrArg (fun a => (ρ.affineMatrix A a).val i k) hc
  simp only [map_mul, Units.val_mul, hd A t, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  have ht (a : Fin n) : (Gm.affineUnitsEquiv R A (t ≫ (χ a).toMul.hom.hom)).val =
      algebraMap F A (z x a) := by
    unfold t
    rw [affinePointMap_apply, Category.assoc, ← affinePointMap_apply (Gm (Spec R)).toGrp,
      Gm.affineUnitsEquiv_naturality]
    rfl
  rw [ht, ht, mul_comm _ (algebraMap F A (z x k))] at he
  have hz := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx)).map (algebraMap F A)
  apply hz.mul_left_cancel
  rw [map_sub, sub_mul, he, sub_self, mul_zero]

private theorem blockRepresentation [IsAffine G.X.left] {W : Type} [DecidableEq W]
    (ρ : MatrixRepresentation G (Fin n)) (χ : Fin n → W)
    (hb : ∀ (A : C) (g : G.affinePoints A) {i k : Fin n},
      χ i ≠ χ k → (ρ.affineMatrix A g).val i k = 0) (a : W) :
    ∃ σ : MatrixRepresentation G (Fin n),
      ∀ (A : C) (g : G.affinePoints A) (i k : Fin n),
        (σ.affineMatrix A g).val i k =
          if χ i = a then (ρ.affineMatrix A g).val i k else (1 : Matrix (Fin n) (Fin n) A) i k := by
  let β (A : C) (g : G.affinePoints A) : Matrix (Fin n) (Fin n) A :=
    Matrix.of fun i k => if χ i = a then (ρ.affineMatrix A g).val i k else
      (1 : Matrix (Fin n) (Fin n) A) i k
  have ho (A : C) : β A 1 = 1 := by
    ext i k
    simp [β]
  have hm (A : C) (g h : G.affinePoints A) : β A (g * h) = β A g * β A h := by
    ext i k
    by_cases hi : χ i = a
    · simp only [β, Matrix.of_apply, hi, ↓reduceIte, map_mul, Units.val_mul, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : χ j = a
      · simp [hj]
      · rw [hb A g (show χ i ≠ χ j by rw [hi]; exact Ne.symm hj), zero_mul, zero_mul]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [β, hi]
      · intro j _ hj
        simp [β, hi, Matrix.one_apply, Ne.symm hj]
      · simp
  let α (A : C) := MonoidHom.toHomUnits
    (show G.affinePoints A →* Matrix (Fin n) (Fin n) A from ⟨⟨β A, ho A⟩, hm A⟩)
  have hα {A B : C} (f : A ⟶ B) (g : G.affinePoints A) :
      α B (G.affinePointMap f g) = Matrix.GeneralLinearGroup.map f.hom.toRingHom (α A g) := by
    apply Units.ext
    ext i k
    change β B (G.affinePointMap f g) i k = f.hom (β A g i k)
    simp only [β, Matrix.of_apply, affinePointMap_apply, ρ.affineMatrix_naturality]
    split
    · rfl
    · simp [Matrix.one_apply]
  refine ⟨AffineCoordinates.matrixRepresentationOfAffinePoints G α hα, ?_⟩
  intro A g i k
  rw [AffineCoordinates.matrixRepresentationOfAffinePoints_affineMatrix]
  rfl

variable [NumberField F] [IsAffine G.X.left] [IsAffineHom G.X.hom]
  {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
local notation "AF" => NumberField.InfiniteAdeleRing F
local notation "I" => 𝓘(ℝ, smoothModel F d)

private theorem determinantTrace (ρ : MatrixRepresentation G (Fin n))
    (Y : smoothModel F d) (hY : ∀ χ, infiniteCharacterLogDifferential F G hs χ Y = 0) :
    letI := realAlgebra F
    Algebra.trace ℝ AF (Matrix.trace (adelicTangentMatrix F hs ρ Y)) = 0 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let A := CommAlgCat.of R (DualNumber AF)
  let x := tangentPoint F hs Y
  let χ := characterRestrict ρ (GeneralLinear.determinantCharacter (Fin n) R)
  have hd : characterUnits F G χ.toMul A x = Matrix.GeneralLinearGroup.det (ρ.affineMatrix A x) := by
    let e := GeneralLinear.affinePointsEquiv (Fin n) R A
    let δ := GeneralLinear.determinantCharacter (Fin n) R
    have h := GeneralLinear.characterOnAffineMatrices_apply δ.toMul A (e (x ≫ ρ.hom.hom))
    rw [MulEquiv.symm_apply_apply] at h
    unfold χ characterRestrict
    change Gm.affineUnitsEquiv R A (x ≫ (ρ ≫ δ.toMul).hom.hom) = _
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact h.symm.trans (GeneralLinear.characterOnAffineMatrices_determinantCharacter A _)
  have hfst : (ρ.affineMatrix A x).val.map (TrivSqZeroExt.fst : DualNumber AF → AF) = 1 := by
    let f := CommAlgCat.ofHom (TrivSqZeroExt.fstHom F AF AF)
    have hnat := ρ.affineMatrix_naturality f x
    have hred : (algSpec R).map f.op ≫ x = (1 : InfiniteAdelicGroupPoints F G) :=
      reduction_tangentPoint F hs Y
    rw [hred, map_one] at hnat
    exact (congrArg Units.val hnat).symm
  have htr : regularDerivative F hs Y (characterRegularFunction F G χ) =
      Matrix.trace (adelicTangentMatrix F hs ρ Y) := by
    have he := affinePointEvaluation_tangentPoint_snd F hs Y (characterRegularFunction F G χ)
    rw [← characterUnits_val_eq_evaluation, hd, Matrix.GeneralLinearGroup.val_det_apply,
      Langlands.Algebra.DualNumberDeterminant.det_eq_of_map_fst_eq_one _ hfst,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at he
    exact he.symm
  have hz := hY χ
  change mfderiv I 𝓘(ℝ) (fun a => characterLog F G (ofInfinite F G a) χ) 1 Y = 0 at hz
  have he := mfderiv_archimedeanLogRegular_one F hs _
    (identityValue_characterRegularFunction F χ) Y
  rw [htr] at he
  rw [algebraTrace_infiniteAdeleRing, ← he]
  exact (congrArg (fun φ : InfiniteAdelicGroupPoints F G → ℝ =>
    (mfderiv I 𝓘(ℝ) φ 1 Y : ℝ)) (funext (characterLog_apply_ofInfinite F G χ))).symm.trans hz

private theorem blockTrace {W : Type} [DecidableEq W]
    (ρ : MatrixRepresentation G (Fin n)) (χ : Fin n → W)
    (hb : ∀ (A : C) (g : G.affinePoints A) {i k : Fin n},
      χ i ≠ χ k → (ρ.affineMatrix A g).val i k = 0)
    (Y : smoothModel F d) (hY : ∀ ψ, infiniteCharacterLogDifferential F G hs ψ Y = 0)
    (a : W) :
    letI := realAlgebra F
    Algebra.trace ℝ AF (∑ i, if χ i = a then adelicTangentMatrix F hs ρ Y i i else 0) = 0 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  obtain ⟨σ, hσ⟩ := blockRepresentation ρ χ hb a
  have he : (∑ i, if χ i = a then adelicTangentMatrix F hs ρ Y i i else 0) =
      Matrix.trace (adelicTangentMatrix F hs σ Y) := by
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    let A := CommAlgCat.of R (DualNumber AF)
    let x := tangentPoint F hs Y
    change (if χ i = a then ((ρ.affineMatrix A x).val i i).snd else 0) =
      ((σ.affineMatrix A x).val i i).snd
    rw [hσ]
    split
    · rfl
    · rw [Matrix.one_apply_eq]
      rfl
  rw [he]
  exact determinantTrace hs σ Y hY

private theorem orthogonal {W : Type} [DecidableEq W]
    (ρ : MatrixRepresentation G (Fin n)) (χ : Fin n → W)
    (hb : ∀ (A : C) (g : G.affinePoints A) {i k : Fin n},
      χ i ≠ χ k → (ρ.affineMatrix A g).val i k = 0)
    (X Y : smoothModel F d) (hY : ∀ ψ, infiniteCharacterLogDifferential F G hs ψ Y = 0)
    (r : W → ℝ)
    (hX : adelicTangentMatrix F hs ρ X = Matrix.diagonal fun i => realAdele F (r (χ i))) :
    weightedTangentPairing hs ρ X Y = 0 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := realAlgebra F
  let Z := adelicTangentMatrix F hs ρ Y
  have he : Matrix.trace (adelicTangentMatrix F hs ρ X * Z) =
      ∑ a ∈ Finset.univ.image χ, r a • (∑ i, if χ i = a then Z i i else 0) := by
    rw [hX, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ.image χ)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_image_of_mem χ
      (Finset.mem_univ i), ↓reduceIte]
    rw [Algebra.smul_def, realAlgebra_algebraMap]
  change Algebra.trace ℝ AF (Matrix.trace (adelicTangentMatrix F hs ρ X * Z)) = 0
  rw [he, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul, blockTrace hs ρ χ hb Y hY a, smul_zero]

private theorem pairing_conjugate (ρ : MatrixRepresentation G (Fin n))
    (q : rationalPoints (GeneralLinear.groupScheme (Fin n) R)) (X Y : smoothModel F d) :
    weightedTangentPairing hs (ρ.conjugate q) X Y = weightedTangentPairing hs ρ X Y := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  unfold weightedTangentPairing
  rw [algebraTrace_infiniteAdeleRing, algebraTrace_infiniteAdeleRing]
  apply Finset.sum_congr rfl
  intro v _
  apply congrArg ((v.mult : ℝ) * ·)
  apply congrArg RCLike.re
  let p := Pi.evalRingHom (fun w : NumberField.InfinitePlace F => w.Completion) v
  change p (Matrix.trace (adelicTangentMatrix F hs (ρ.conjugate q) X *
    adelicTangentMatrix F hs (ρ.conjugate q) Y)) =
    p (Matrix.trace (adelicTangentMatrix F hs ρ X * adelicTangentMatrix F hs ρ Y))
  rw [AddMonoidHom.map_trace, Matrix.map_mul, ← matrixDifferential_placeMatrix F hs _ v X,
    ← matrixDifferential_placeMatrix F hs _ v Y, AddMonoidHom.map_trace, Matrix.map_mul,
    ← matrixDifferential_placeMatrix F hs ρ v X, ← matrixDifferential_placeMatrix F hs ρ v Y]
  have hf (i j : Fin n) : ContMDiff I 𝓘(ℝ, v.Completion) ∞
      (fun g => placeMatrix F G ρ v g i j) := by
    simp_rw [placeMatrix_apply]
    exact contMDiff_placePointValue F G hs v _
  let A := CommAlgCat.of R v.Completion
  let P := (standard (Fin n) R).affineMatrix A
    ((GeneralLinear.groupScheme (Fin n) R).constantPoint q ((algSpec R).obj (op A)))
  apply trace_matrixDifferential_conj hf P
  intro g
  exact congrArg Units.val (ρ.conjugate_affineMatrix q A (atPlace F G v g))

open NumberField IsDedekindDomain

private theorem realScalar (x : ℝ≥0ˣ) :
    (PositiveRealIdeles.full F x).val.1 = realAdele F ((x : ℝ≥0) : ℝ) := by
  funext v
  let := InfinitePlaceGroupPoints.completionRCLike F v
  let L := (PositiveRealIdeles.realEmbedding F v).toAddMonoidHom.toRealLinearMap
    (PositiveRealIdeles.continuous_realEmbedding F v)
  have h := map_smul L ((x : ℝ≥0) : ℝ) (1 : ℝ)
  rw [smul_eq_mul, mul_one, show L 1 = 1 from map_one (PositiveRealIdeles.realEmbedding F v),
    Algebra.smul_def, mul_one] at h
  exact h

omit [IsAffineHom G.X.hom] in
private theorem realDiagonal {j : T.toGrp ⟶ G}
    {ρ : MatrixRepresentation G (Fin n)} {χ : Fin n → rationalCharacters T.toGrp}
    (hd : HasTorusCharacterDiagonal ρ j χ) (g : InfiniteAdelicGroupPoints F G)
    (hg : ofInfinite F G g ∈ PositiveRealTorus.imageSubgroup F T G j) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    ∃ r : rationalCharacters T.toGrp → ℝ,
      realization F ρ g = Matrix.diagonal fun i => realAdele F (r (χ i)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  obtain ⟨x, hx, h⟩ := hg
  let A := CommAlgCat.of R (AdeleRing (𝓞 F) F)
  let B := CommAlgCat.of R AF
  let p : A ⟶ B := CommAlgCat.ofHom (AlgHom.fst F AF (FiniteAdeleRing (𝓞 F) F))
  have hp : G.affinePointMap p (x ≫ j.hom.hom) = g := by
    change infinite F G (PositiveRealTorus.pointMap F T.toGrp G _ j x) = g
    rw [h, infinite_ofInfinite]
  choose r hr using (PositiveRealTorus.mem_intrinsicSubgroup_iff F T x).mp hx
  refine ⟨fun a => ((r (rationalCharacters.equivCharacterLattice T a) : ℝ≥0) : ℝ), ?_⟩
  change (ρ.affineMatrix B g).val = _
  rw [← hp, affinePointMap_apply, ρ.affineMatrix_naturality]
  ext i k
  change p.hom ((ρ.affineMatrix A (x ≫ j.hom.hom)).val i k) = _
  rw [hd, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split
  · let a := rationalCharacters.equivCharacterLattice T (χ i)
    change (Lie.characterValue a x).val.1 = realAdele F ((r a : ℝ≥0) : ℝ)
    rw [← hr]
    exact realScalar _
  · exact map_zero p.hom

set_option quotPrecheck false in
local notation "Arch" => (v : NumberField.InfinitePlace F) → v.Completion

private theorem scalarDerivative (r : ℝ → ℝ) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    ∃ a : ℝ, deriv (F := Arch) (fun t => realAdele F (r t)) 0 = realAdele F a := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let f : ℝ → (Arch) := fun t => realAdele F (r t)
  let V : Submodule ℝ (Arch) := LinearMap.range (Algebra.linearMap ℝ (Arch))
  have hV : deriv f 0 ∈ V := by
    by_cases h : DifferentiableAt ℝ f 0
    · apply V.closed_of_finiteDimensional.mem_of_tendsto h.hasDerivAt.tendsto_slope_zero
      exact Filter.Eventually.of_forall fun t =>
        V.smul_mem _ (V.sub_mem ⟨r (0 + t), rfl⟩ ⟨r 0, rfl⟩)
    · rw [deriv_zero_of_not_differentiableAt h]
      exact V.zero_mem
  obtain ⟨a, ha⟩ := hV
  exact ⟨a, ha.symm⟩

private theorem tangentDiagonal {j : T.toGrp ⟶ G}
    {ρ : MatrixRepresentation G (Fin n)} {χ : Fin n → rationalCharacters T.toGrp}
    (hd : HasTorusCharacterDiagonal ρ j χ) (c : ℝ → InfiniteAdelicGroupPoints F G) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    ContMDiff 𝓘(ℝ) I ∞ c → c 0 = 1 →
    (∀ t, ofInfinite F G (c t) ∈ PositiveRealTorus.imageSubgroup F T G j) →
    ∃ a : rationalCharacters T.toGrp → ℝ,
      adelicTangentMatrix F hs ρ (mfderiv 𝓘(ℝ) I c 0 (1 : ℝ)) =
        Matrix.diagonal fun i => realAdele F (a (χ i)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  intro hc h0 hpos
  choose r hr using fun t => realDiagonal hd (c t) (hpos t)
  choose a ha using fun w => scalarDerivative (F := F) (fun t => r t w)
  refine ⟨a, ?_⟩
  let X : smoothModel F d := mfderiv 𝓘(ℝ) I c 0 (1 : ℝ)
  refine Matrix.ext fun i k => ?_
  have hm := congrArg (fun M => M i k) (matrixDifferential_realization F hs ρ X)
  rw [matrixDifferential_apply] at hm
  have hcomp := mvfderiv_comp_apply_of_eq (0 : ℝ)
    ((contMDiff_realization_entry F hs ρ i k).mdifferentiableAt (x := 1) (by simp))
    (hc.mdifferentiableAt (by simp)) h0 (1 : ℝ)
  rw [mvfderiv_eq_fderiv] at hcomp
  refine hm.symm.trans (hcomp.symm.trans ?_)
  change deriv (fun t => realization F ρ (c t) i k) 0 = _
  simp only [hr, Matrix.diagonal_apply]
  by_cases hik : i = k
  · subst k
    simp only [↓reduceIte]
    exact ha (χ i)
  · simp [hik]

private theorem positiveDiagonal (ρ : MatrixRepresentation G (Fin n))
    (hρ : IsClosedSubgroup ρ) (X : smoothModel F d)
    (r : Fin n → ℝ)
    (hX : adelicTangentMatrix F hs ρ X = Matrix.diagonal fun i => realAdele F (r i))
    (hne : X ≠ 0) : 0 < weightedTangentPairing hs ρ X X := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := realAlgebra F
  let := realAlgebra_finiteDimensional F
  have hr : ∃ i, r i ≠ 0 := by
    by_contra! hz
    have hm : adelicTangentMatrix F hs ρ X = 0 := by
      rw [hX]
      simp only [hz, ← realAlgebra_algebraMap, map_zero, Matrix.diagonal_zero]
    let e := tangentKernelAdeleEquiv F hs (tangentKernel_bijective F hs)
    apply hne
    apply e.injective
    rw [map_zero]
    apply Lie.kernelDifferential_injective (A := AF) ρ hρ.mono_overHom
    rw [map_zero]
    exact hm
  obtain ⟨i, hi⟩ := hr
  have hpos : 0 < ∑ k, r k * r k :=
    Finset.sum_pos' (fun k _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have he : Matrix.trace (adelicTangentMatrix F hs ρ X * adelicTangentMatrix F hs ρ X) =
      algebraMap ℝ AF (∑ k, r k * r k) := by
    rw [hX, Matrix.trace, map_sum]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
      map_mul, realAlgebra_algebraMap]
  unfold weightedTangentPairing
  rw [he, Algebra.trace_algebraMap, nsmul_eq_mul]
  exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos) hpos

/-- The split central velocity pairs trivially with norm-one directions,
and pairs positively with itself whenever it is nonzero. -/
theorem splitTrace : SplitTraceStatement := by
  classical
  intro F _ _ G _ _ T j hT hj d n hs ρ hρ
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  intro _ c hc h0 hpos X
  obtain ⟨q, χ, hd⟩ := ρ.exists_hasTorusCharacterDiagonal j hT
  obtain ⟨r, hr⟩ := tangentDiagonal hs hd c hc h0 hpos
  constructor
  · intro Y hY
    rw [← pairing_conjugate hs ρ q]
    exact orthogonal hs (ρ.conjugate q) χ (fun A g => differentWeights hT hj hd A g)
      X Y hY r hr
  · intro hne
    rw [← pairing_conjugate hs ρ q]
    have hq : IsClosedSubgroup (ρ.conjugate q) :=
      hρ.comp (IsClosedSubgroup.of_iso
        ((GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).innerIso q))
    exact positiveDiagonal hs (ρ.conjugate q) hq X (fun i => r (χ i)) hr hne

end Langlands.Stabilization.Spectral
