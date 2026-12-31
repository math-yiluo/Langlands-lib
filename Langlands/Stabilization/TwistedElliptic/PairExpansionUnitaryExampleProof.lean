import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryArithmeticProof
import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitarySplittingProof
import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryProof
import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryExample
import Langlands.Stabilization.TwistedElliptic.RationalExpansionProof
import Langlands.Stabilization.TwistedElliptic.EllipticIndexProof
import Langlands.Stabilization.TwistedElliptic.SpecialPairsProof
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormUpper
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormDuality
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormAlternating
import Langlands.Stabilization.TwistedElliptic.StableGroupGalois
import Langlands.Stabilization.TwistedElliptic.SplitCentreProof

/-! # A unitary elliptic point over the rationals without a special prenorm -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Matrix hiding J
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.GaloisPointComparison Endoscopy Endoscopy.SimultaneousTransfer
open Centralizer InnerFormCochain
open SpecialPrenormRealization (model model_reductive coord coord_det coord_injective
  coord_surjective map_composite exists_duality upper_borel)

namespace PairExpansionUnitaryExample

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local notation "K" => AlgebraicClosure ℚ
local notation "Mat" => Matrix (Fin 4) (Fin 4) K
local notation "S" => Spec (CommRingCat.of K)
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure ℚ)

variable {G H : GroupScheme (Spec (CommRingCat.of ℚ))}

private def P : Mat := diagonal ![1, 1, 1, -1]

private def J : Mat := !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]

private def R (a : K) : Mat :=
  !![0, 0, 0, -a; 0, 0, a, 0; 0, -a, 0, 0; -a, 0, 0, 0]

private theorem det_R (a : K) (ha : a ^ 4 = -1) : (R a).det = 1 := by
  have h : (R a).det = -(a ^ 4) := by
    simp [R, det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
    ring
  rw [h, ha, neg_neg]

private theorem J_mul_neg : J * -J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem R_mul_J (a : K) : R a * J = a • P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, J, R, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The two unitary actions differ by conjugation by the determinant-one lift of `P J⁻¹`. -/
private theorem intertwine (a : K) (X Y Z V A : Mat) (hz : Z * Y = 1) (hv : R a * V = 1)
    (hx : X * P * A = P) (hy : Y * J * A = J) : X = R a * Y * V := by
  have hA : J * A = Z * J := by
    simpa only [← mul_assoc, hz, one_mul] using congrArg (fun W : Mat => Z * W) hy
  have h : X * R a * Z * J = R a * J := by
    calc
      _ = X * ((R a * J) * A) := by simp only [mul_assoc, hA]
      _ = _ := by rw [R_mul_J, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc, hx]
  have he : X * R a * Z = R a := by
    have he := congrArg (fun W : Mat => W * -J) h
    simpa only [mul_assoc, J_mul_neg, mul_one] using he
  have he' := congrArg (fun W : Mat => W * Y) he
  simp only [mul_assoc, hz, mul_one] at he'
  rw [← he', mul_assoc, hv, mul_one]

/-- An equivariant automorphism of the geometric model descends to an
actual automorphism of the rational group. -/
private theorem descend_twist (hG : IsConnectedReductive G) (f : overClosure G ≅ overClosure G)
    (hf : ∀ (σ : Gal ℚ) (x : rationalPoints (overClosure G)),
      rationalConjugate ℚ K G σ (rationalPoints.mapEquiv f x) =
        rationalPoints.mapEquiv f (rationalConjugate ℚ K G σ x)) :
    ∃ θ : G ≅ G, f = (bc).mapIso θ := by
  have := hG.isAffineHom
  have h := connectedReductiveFieldExtensionStatement ℚ K G hG
  have he (σ : Gal ℚ) : descentConjugate (algebraBaseMap ℚ K) (galoisBaseMap ℚ K σ)
      (galoisBaseMap_over ℚ K σ) f.hom = f.hom := by
    have h' := PinnedTwist.inner_on_schemes (H := G) h σ f 1 (by
      intro x
      rw [one_mul, inv_one, mul_one]
      exact hf σ x)
    rwa [innerIso_one_hom, Category.comp_id] at h'
  have hc (σ : Gal ℚ) := (descentConjugate_eq_iff _ _ _ f.hom).mp (he σ)
  exact ⟨Descent.GaloisHom.iso f.hom hc,
    Iso.ext (Descent.GaloisHom.baseChange_iso_hom f.hom hc).symm⟩

/-- Invariance of geometric points of a Borel suffices for quasi-splitness. -/
private theorem quasiSplit_of_points (hG : IsConnectedReductive G) {B : GroupScheme S}
    {b : B ⟶ overClosure G} (hb : IsBorelSubgroup b)
    (h : ∀ (σ : Gal ℚ) (x : rationalPoints (overClosure G)),
      x ∈ (SubgroupFunctor.range b).carrier (Over.mk (𝟙 _)) →
      rationalConjugate ℚ K G σ x ∈ (SubgroupFunctor.range b).carrier (Over.mk (𝟙 _))) :
    IsQuasiSplit G := by
  have := hG.isAffineHom
  have := hb.smooth
  have : IsReduced B.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ B.X.hom
  apply isQuasiSplit_of_borel_overlap_range_eq hG hb
  exact Descent.GaloisInvariantClosedSubgroup.overlap_range_eq hb.isClosedSubgroup
    (Descent.GaloisInvariantClosedSubgroup.range_radicalGaloisHom_eq_of_points hb.isClosedSubgroup h)

/-- Transport a preserved Borel pair from a geometric matrix model. -/
private theorem quasiSemisimple_one (θ : G ≅ G) {V B : GroupScheme S} {T : CommGroupScheme S}
    (e : overClosure G ≅ V) (φ : V ≅ V) (he : (bc).mapIso θ ≪≫ e = e ≪≫ φ)
    (b : B ⟶ V) (t : T.toGrp ⟶ V) (hp : IsBorelPair b t)
    (hb : SubgroupFunctor.range (b ≫ φ.hom) = SubgroupFunctor.range b)
    (ht : SubgroupFunctor.range (t ≫ φ.hom) = SubgroupFunctor.range t) :
    IsQuasiSemisimple θ 1 := by
  have hθ : (adjointAt θ 1).hom = θ.hom := by
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id]
  have hi : e.inv ≫ (bc).map (adjointAt θ 1).hom = φ.hom ≫ e.inv := by
    rw [hθ]
    have h : (bc).map θ.hom ≫ e.hom = e.hom ≫ φ.hom := congrArg Iso.hom he
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨hB, hT, i, hi'⟩ := hp
  refine ⟨B, T, b ≫ e.inv, t ≫ e.inv, ⟨hB.comp_iso e.symm, hT.comp_iso e.symm,
    i, by rw [← Category.assoc, hi']⟩, ?_, ?_⟩
  · rw [Category.assoc, hi, ← Category.assoc]
    exact RationalQuasiSemisimple.range_comp_congr _ hb
  · rw [Category.assoc, hi, ← Category.assoc]
    exact RationalQuasiSemisimple.range_comp_congr _ ht

/-- Under the orthogonal inverse-transpose action the full centralizer at
the identity is exactly the determinant-one isometry subgroup in the chart. -/
private theorem full_one (hG : IsConnectedReductive G) (θ : G ≅ G)
    (ρ : Geom G →* Matrix (Fin 4) (Fin 4) K) (hinj : Function.Injective ρ)
    (hθ : ∀ t, ρ (geomAut θ t) * P * (ρ t)ᵀ = P)
    (t : Geom G) : t ∈ geomFull hG θ 1 ↔ ρ t * P * (ρ t)ᵀ = P := by
  have h1 : geometricPoint (1 : rationalPoints G) = 1 := by simp only [geometricPoint, map_one]
  rw [StableIndexCount.mem_geomFull_iff, endpoint, h1, mul_one,
    ← InnerFormTransport.geomAut_apply, inv_mul_eq_one]
  refine ⟨fun h => by simpa only [← h] using hθ t, fun h => hinj ?_⟩
  have hP : P * P = 1 := by
    rw [P, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    fin_cases j <;> simp
  have hi : (ρ t)ᵀ * (ρ t⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]
  have he := congrArg (fun W : Matrix (Fin 4) (Fin 4) K => W * (ρ t⁻¹)ᵀ)
    (h.trans (hθ t).symm)
  simp only [mul_assoc, hi, mul_one] at he
  simpa only [mul_assoc, hP, mul_one] using congrArg (fun W => W * P) he

private theorem involution_square {V : GroupScheme S} (hV : IsConnectedReductive V)
    (φ : V ≅ V) (hφ : ∀ x, rationalPoints.map φ.hom (rationalPoints.map φ.hom x) = x) :
    (fun e : V ≅ V => e ≪≫ φ)^[2] (Iso.refl _) = V.innerIso 1 := by
  have := hV.isAffineHom
  have := hV.smooth
  have : IsReduced V.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ V.X.hom
  apply Iso.ext
  change ((Iso.refl _ ≪≫ φ) ≪≫ φ).hom = _
  rw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp, innerIso_one_hom]
  apply Grp.hom_ext
  refine hom_ext_of_denseRationalPoints (hasDenseRationalPoints_of_smooth_of_isSepClosed K V.X) ?_
  intro x
  rw [Grp.comp_hom_hom, Grp.id_hom_hom, ← Category.assoc, Category.comp_id]
  exact hφ x

private theorem quasiSemisimple_duality {G : GroupScheme (Spec (CommRingCat.of ℚ))}
    (θ : G ≅ G) {V : GroupScheme S} (hV : IsConnectedReductive V)
    (e : overClosure G ≅ V) (φ : V ≅ V)
    (he : (GroupScheme.baseChange (toAlgebraicClosure ℚ)).mapIso θ ≪≫ e = e ≪≫ φ)
    (hφ : ∀ x, rationalPoints.map φ.hom (rationalPoints.map φ.hom x) = x) :
    IsQuasiSemisimple θ 1 := by
  obtain ⟨B, T, i, j, hpair, f, g, hf, hg⟩ := twistedStableBorelPair K V hV φ 2 (by decide)
    1 (involution_square hV φ hφ) (by
      intro n ρ
      rw [map_one, Matrix.GeneralLinearGroup.coe_one, Matrix.toLin'_one]
      exact Module.End.isSemisimple_id) (map_one _)
  exact quasiSemisimple_one θ e φ he i j hpair
    (by rw [hf, SubgroupFunctor.range_iso_comp])
    (by rw [hg, SubgroupFunctor.range_iso_comp])

local notation "V" => model K

private def pointChart (e : overClosure G ≅ V) : Geom G ≃* rationalPoints V :=
  (geomEquiv G).symm.trans (rationalPoints.mapEquiv e)

private theorem pointChart_iso (e : overClosure G ≅ overClosure H) (f : overClosure H ≅ V)
    (t : Geom G) : pointChart f (geomIso e t) = pointChart (e ≪≫ f) t := by
  simp only [pointChart, geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact (map_composite e f _).symm

private theorem pointChart_smul (e : overClosure G ≅ V) (σ : Gal ℚ) (t : Geom G) :
    pointChart e (σ • t) = rationalPoints.map e.hom
      (rationalConjugate ℚ K G σ ((geomEquiv G).symm t)) := by
  rw [pointChart, MulEquiv.trans_apply, geomEquiv_symm_smul]
  rfl

private theorem det_P_ne : P.det ≠ 0 := by
  simp [P, Matrix.det_diagonal, Fin.prod_univ_succ]

private theorem map_product (σ : Gal ℚ) (X Y : Mat) :
    (X * Y).map σ = X.map σ * Y.map σ :=
  σ.toRingHom.mapMatrix.map_mul X Y

private theorem dual_unique {X Y Z A : Mat} (ha : A.det ≠ 0) (hx : X.det = 1)
    (h : Y * A * Xᵀ = A) (h' : Z * A * Xᵀ = A) : Y = Z := by
  have hu : IsUnit (A * Xᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_mul, det_transpose, hx, mul_one]
    exact isUnit_iff_ne_zero.mpr ha
  exact hu.mul_right_cancel (by rw [← mul_assoc, ← mul_assoc, h, h'])

private theorem dual_reverse {A X Y : Mat} (ht : Aᵀ = A ∨ Aᵀ = -A)
    (h : Y * A * Xᵀ = A) : X * A * Yᵀ = A := by
  have h' := congrArg Matrix.transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, ← mul_assoc] at h'
  rcases ht with ht | ht
  · rwa [ht] at h'
  · rwa [ht, mul_neg, neg_mul, neg_inj] at h'

private theorem dual_map (σ : Gal ℚ) {A X Y : Mat} (ha : A.map σ = A)
    (h : Y * A * Xᵀ = A) : (Y.map σ) * A * (X.map σ)ᵀ = A := by
  have he := congrArg (fun Z : Mat => Z.map σ) h
  rw [map_product, map_product, ha] at he
  exact he

private theorem map_det_one (σ : Gal ℚ) (x : rationalPoints V) :
    ((coord x).map σ).det = 1 := by
  exact (σ.map_det (coord x)).symm.trans (by rw [coord_det, map_one])

private theorem upper_conjugate (X : Mat) (h : ∀ i j, j < i → X i j = 0) :
    ∀ i j, j < i → (J * Xᵀ * -J) i j = 0 := by
  intro i j hij
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) |
    (simp [J]; apply h; decide)

private theorem upper_image (σ : Gal ℚ) (x y : rationalPoints V)
    (hy : coord y * J * ((coord x).map σ)ᵀ = J)
    (hx : ∀ i j, j < i → coord x⁻¹ i j = 0) :
    ∀ i j, j < i → coord y i j = 0 := by
  have hi : ((coord x).map σ)ᵀ * ((coord x⁻¹).map σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul]
    have he : (coord x⁻¹).map σ * (coord x).map σ = 1 := by
      change σ.toRingHom.mapMatrix (coord x⁻¹) * σ.toRingHom.mapMatrix (coord x) = 1
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    rw [he, transpose_one]
  have he := congrArg (fun W : Mat => W * ((coord x⁻¹).map σ)ᵀ * -J) hy
  rw [mul_assoc (coord y * J), hi, mul_one, mul_assoc (coord y), J_mul_neg, mul_one] at he
  rw [he]
  exact upper_conjugate _ fun i j hij => by rw [Matrix.map_apply, hx i j hij, map_zero]

/-- In splitting coordinates the action is entrywise on the kernel of restriction
and includes the duality of the form on the other coset. -/
private def Acts (ε : Gal ℚ → Prop) (A : Mat) (e : overClosure G ≅ V) : Prop :=
  ∀ (τ : Gal ℚ) (x : rationalPoints (overClosure G)),
    let X := (coord (rationalPoints.map e.hom x)).map τ
    let Y := coord (rationalPoints.map e.hom (rationalConjugate ℚ K G τ x))
    (¬ ε τ → Y = X) ∧ (ε τ → Y * A * Xᵀ = A)

open GroupScheme.SU3Root GroupScheme.HermitianMatrix in
private theorem split_form (E : Type) [Field E] [Algebra ℚ E]
    [Algebra.IsQuadraticExtension ℚ E] [Algebra.IsSeparable ℚ E]
    (j : E →ₐ[ℚ] K) (B : Form (fieldInvolution ℚ E) (Fin 4))
    (ε : Gal ℚ → Prop) (hε : ∀ τ : Gal ℚ, (¬ ε τ → ∀ x, τ (j x) = j x) ∧
      (ε τ → ∀ x, τ (j x) = j (conjugation ℚ E x)))
    (A : Mat) (c : K) (hc : c ≠ 0)
    (hB : ((B.gram⁻¹ : GeneralLinearGroup (Fin 4) E) : Matrix (Fin 4) (Fin 4) E).map j = c • A) :
    ∃ (U : GroupScheme (Spec (CommRingCat.of ℚ))) (_ : IsConnectedReductive U)
      (e : overClosure U ≅ V), Acts ε A e := by
  obtain ⟨hU, e, ρ, hρ, _, _, _, h⟩ := pairExpansionUnitarySplitting ℚ E j B
  refine ⟨_, hU, e, ?_⟩
  intro τ x
  obtain ⟨t, rfl⟩ := (geomEquiv _).symm.surjective x
  have he (s) : ρ s = coord (pointChart e s) := hρ s
  constructor
  · intro ht
    have hm := (h τ).1 ((hε τ).1 ht) t
    rw [he, he, pointChart_smul] at hm
    exact hm
  · intro ht
    have hm := (h τ).2 ((hε τ).2 ht) t
    rw [hB, Matrix.mul_smul, Matrix.smul_mul, he, he, pointChart_smul] at hm
    exact smul_right_injective _ hc hm

private theorem quasiSplit_alternating (ε : Gal ℚ → Prop) (hH : IsConnectedReductive H)
    (e : overClosure H ≅ V) (he : Acts ε J e) : IsQuasiSplit H := by
  obtain ⟨B, b, hb, hm⟩ := upper_borel K
  apply quasiSplit_of_points hH (hb.comp_iso e.symm)
  intro τ x hx
  rw [MaximalTorusParameterExistence.mem_range_comp_iso_iff b e.symm] at hx ⊢
  change rationalPoints.map e.hom x ∈ (SubgroupFunctor.range b).carrier (Over.mk (𝟙 _)) at hx
  apply (hm _).mpr
  by_cases h : ε τ
  · exact upper_image _ _ _ ((he τ x).2 h) ((hm _).mp (Subgroup.inv_mem _ hx))
  · intro i j hij
    change coord (rationalPoints.map e.hom (rationalConjugate ℚ K H τ x)) i j = 0
    rw [(he τ x).1 h, Matrix.map_apply, (hm _).mp hx i j hij, map_zero]

private theorem rational_duality (ε : Gal ℚ → Prop) (hG : IsConnectedReductive G)
    (e : overClosure G ≅ V) (he : Acts ε P e)
    (φ : V ≅ V) (hφ : ∀ x, coord (rationalPoints.map φ.hom x) * P * (coord x)ᵀ = P) :
    ∃ θ : G ≅ G, (bc).mapIso θ ≪≫ e = e ≪≫ φ := by
  let d := (e ≪≫ φ) ≪≫ e.symm
  have hd (x : rationalPoints (overClosure G)) :
      rationalPoints.map e.hom (rationalPoints.mapEquiv d x) =
        rationalPoints.map φ.hom (rationalPoints.map e.hom x) := by
    change rationalPoints.map e.hom (rationalPoints.map d.hom x) = _
    rw [← map_composite, show d ≪≫ e = e ≪≫ φ by simp [d], map_composite]
  obtain ⟨θ, hθ⟩ := descend_twist hG d (by
    intro τ x
    have hs : P.map τ = P := by
      rw [P, Matrix.diagonal_map (map_zero τ)]
      congr 1
      funext i
      fin_cases i <;> simp
    apply (rationalPoints.mapEquiv e).injective
    apply coord_injective
    change coord (rationalPoints.map e.hom _) = coord (rationalPoints.map e.hom _)
    rw [hd]
    refine dual_unique det_P_ne (coord_det _) ?_ (hφ _)
    by_cases h : ε τ
    · have hc (y : rationalPoints (overClosure G)) :
          coord (rationalPoints.map e.hom (rationalConjugate ℚ K G τ y)) =
            (coord (rationalPoints.map φ.hom (rationalPoints.map e.hom y))).map τ :=
        dual_unique det_P_ne (map_det_one τ _) ((he τ y).2 h) (dual_map τ hs (hφ _))
      rw [hc, hd, hc]
      exact dual_map τ hs (hφ _)
    · rw [(he τ _).1 h, hd, (he τ _).1 h]
      exact dual_map τ hs (hφ _))
  exact ⟨θ, by rw [← hθ]; simp [d]⟩

/-- Construct the pinned chart while retaining the input cochain in source coordinates. -/
private theorem pinned (hH : IsQuasiSplit H) (θ : G ≅ G)
    (e : overClosure G ≅ overClosure H) (u : Gal ℚ → Geom H) (hu_cont : IsLocallyConstant u)
    (hu : ∀ σ g, geomIso e (σ • g) = u σ * (σ • geomIso e g) * (u σ)⁻¹) :
    ∃ (L : QuasiSplitChart ℚ) (D : TwistedInnerForm θ L),
      ∀ σ, (geomIso D.groupIso).symm (D.u σ) = (geomIso e).symm (u σ) := by
  have hR := hH.isConnectedReductive
  have : IsAffineHom H.X.hom := hR.isAffineHom
  obtain ⟨ψ, r, d, i, hi, hc⟩ := exists_pinnedTwist hH θ e u hu
  have hc' := geomIso_compatible e r hc
  have hΘ : ∀ (σ : Gal ℚ) g, σ • geomAut θ g = geomAut θ (σ • g) :=
    InnerFormTransport.smul_geomAut θ
  have hP : ∀ (σ : Gal ℚ) b, σ • geomAut ψ b = geomAut ψ (σ • b) :=
    InnerFormTransport.smul_geomAut ψ
  have hzc := zeta_commute (geomIso e) (geomAut θ) (geomAut ψ) u r hu hΘ hP hc'
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : Smooth H.X.hom := hR.smooth
  have hz_cont : IsLocallyConstant (zeta (geomAut ψ) u r) := by
    have h1 : IsLocallyConstant (fun σ : Gal ℚ => u σ * (σ • r)) :=
      hu_cont.comp₂ (isLocallyConstant_smul r) (· * ·)
    have h2 := hu_cont.comp (fun x => (geomAut ψ x)⁻¹)
    exact (h1.comp₂ h2 (· * ·)).comp₂ (IsLocallyConstant.const r⁻¹) (· * ·)
  let L : QuasiSplitChart ℚ := ⟨H, hH, ψ, d, i, hi⟩
  let D : TwistedInnerForm θ L := {
    groupIso := e
    origin := r
    compatible := hc
    u := u
    z := zeta (geomAut ψ) u r
    u_cont := hu_cont
    z_cont := hz_cont
    z_central := fun σ => isCentralPoint_of_commute hR (hzc σ)
    defect_central := fun σ τ => isCentralPoint_of_commute hR
      (defect_commute (geomIso e) u hu σ τ)
    defect_eq := fun σ τ =>
      zeta_defect (geomIso e) (geomAut θ) (geomAut ψ) u r hu hΘ hP hc' σ τ
    group_descent := hu
    space_descent := fun σ p =>
      zeta_descent (geomIso e) (geomAut θ) (geomAut ψ) u r hu hΘ hP hc' σ p }
  exact ⟨L, D, fun _ => rfl⟩

/-- The determinant-one lift acts by conjugation precisely on the nontrivial
coset of the quadratic restriction. Its two possible values give a locally
constant cochain on the full absolute Galois group. -/
private theorem inner_chart (hH : IsQuasiSplit H) (θ : G ≅ G)
    (e : overClosure G ≅ overClosure H) (ε : Gal ℚ → Prop) (hε : IsLocallyConstant ε)
    (σ : Gal ℚ) (hs : ε σ) (a : K) (ha : a ^ 4 = -1)
    (ρ : Geom G →* Mat) (hinj : Function.Injective ρ)
    (hsur : ∀ X : Mat, X.det = 1 → ∃ t, ρ t = X)
    (h0 : ∀ τ : Gal ℚ, ¬ ε τ → ∀ t, ρ (τ • t) = ρ ((geomIso e).symm (τ • geomIso e t)))
    (hP : ∀ τ : Gal ℚ, ε τ → ∀ t, ρ (τ • t) * P * ((ρ t).map τ)ᵀ = P)
    (hJ : ∀ τ : Gal ℚ, ε τ → ∀ t,
      ρ ((geomIso e).symm (τ • geomIso e t)) * J * ((ρ t).map τ)ᵀ = J) :
    ∃ (L : QuasiSplitChart ℚ) (D : TwistedInnerForm θ L),
      ρ ((geomIso D.groupIso).symm (D.u σ)) = R a := by
  classical
  obtain ⟨r, hr⟩ := hsur _ (det_R a ha)
  let u : Gal ℚ → Geom H := fun τ => if ε τ then geomIso e r else 1
  have hu_cont : IsLocallyConstant u := hε.comp (fun b : Prop => if b then geomIso e r else 1)
  have hu (τ : Gal ℚ) (t : Geom G) :
      geomIso e (τ • t) = u τ * (τ • geomIso e t) * (u τ)⁻¹ := by
    by_cases h : ε τ
    · rw [show u τ = geomIso e r from ite_eq_left h]
      apply (geomIso e).symm.injective
      rw [map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
      let y := (geomIso e).symm (τ • geomIso e t)
      apply hinj
      rw [map_mul, map_mul, hr]
      exact intertwine a _ (ρ y) (ρ y⁻¹) (ρ r⁻¹) _
        (by rw [← map_mul, inv_mul_cancel, map_one])
        (by rw [← hr, ← map_mul, mul_inv_cancel, map_one]) (hP τ h t) (hJ τ h t)
    · rw [show u τ = 1 from ite_eq_right h, one_mul, inv_one, mul_one,
        hinj (h0 τ h t), MulEquiv.apply_symm_apply]
  obtain ⟨L, D, he⟩ := pinned hH θ e u hu_cont hu
  refine ⟨L, D, ?_⟩
  rw [he, show u σ = geomIso e r from ite_eq_left hs, MulEquiv.symm_apply_apply, hr]

open CategoryTheory.Limits GroupScheme.TorusExistence Global Geometric.Descent

private theorem gm_fourth_root
    (x : Geom (Gm (Spec (CommRingCat.of ℚ))).toGrp) : ∃ y, y ^ 4 = x := by
  let e : Geom (Gm (Spec (CommRingCat.of ℚ))).toGrp ≃* (AlgebraicClosure ℚ)ˣ :=
    Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (AlgebraicClosure ℚ))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e x).val (show 0 < 4 by decide)
  have hn : z ≠ 0 := fun h => (e x).ne_zero (by rw [← hz, h]; simp)
  refine ⟨e.symm (Units.mk0 z hn), e.injective ?_⟩
  rw [map_pow, MulEquiv.apply_symm_apply]
  exact Units.ext hz

/-- A bound on the exponent of the geometric centre kills all central
cocharacters. -/
private theorem trivial_of_exponent [IsSeparated G.X.hom]
    (he : ∀ z : Geom G, (∀ t : Geom G, z * t = t * z) → z ^ 4 = 1) :
    HasTrivialSplitCenter G := by
  intro ν hν
  apply Grp.hom_ext
  apply SplitExistence.ext_of_extPoints (AlgebraicClosure ℚ)
  intro x
  rw [Grp.zero_hom, Mon.zero_hom, ← Hom.one_def, MonObj.comp_one]
  change GaloisH1.onPoints ν x = 1
  obtain ⟨y, rfl⟩ := gm_fourth_root x
  rw [map_pow]
  exact he _ (fun t => (commute_of_mem_center (hν _ y) t).eq)

private theorem trivial_positive (hG : IsConnectedReductive G) (θ : G ≅ G)
    (he : ∀ z : Geom G, (∀ t ∈ geomStable hG θ 1, z * t = t * z) → z ^ 4 = 1) :
    Subsingleton (positiveTwistedCentre θ) := by
  have := hG.isAffineHom
  have hz : HasTrivialSplitCenter G := trivial_of_exponent fun z h => he z fun t _ => h t
  have := hz.characters hG
  have : Subsingleton (AdelicGroupPoints.RealCharacterDual ℚ G) := by
    change Subsingleton (rationalCharacters G →+ ℝ)
    exact ⟨fun a b => AddMonoidHom.ext fun χ => by rw [Subsingleton.elim χ 0, map_zero, map_zero]⟩
  refine ⟨fun a b => Subtype.ext ?_⟩
  have hab : (⟨a.val, a.property.1⟩ : positiveCentre G) = ⟨b.val, b.property.1⟩ :=
    (splitCentreStatement hG θ).2.1.1 (Subsingleton.elim _ _)
  exact congrArg (fun z : positiveCentre G => z.val) hab

end PairExpansionUnitaryExample

section

local notation "K" => AlgebraicClosure ℚ
local notation "Mat" => Matrix (Fin 4) (Fin 4) K

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open PairExpansionUnitaryExample in
/-- The rational unitary example with its splitting isomorphism, geometric
matrix coordinates, duality formula and trivial positive twisted centre. -/
theorem pairExpansionUnitaryChart :
    ∃ (G : GroupScheme (Spec (CommRingCat.of ℚ))) (hG : IsConnectedReductive G)
      (θ : G ≅ G) (L : QuasiSplitChart ℚ) (D : TwistedInnerForm θ L)
      (e : overClosure G ≅ model K) (ρ : Geom G →* Mat),
      let B : Mat := diagonal ![1, 1, 1, -1]
      IsQuasiSemisimple θ 1 ∧ SplitRegular θ ∧ IsElliptic hG θ 1 ∧
      Subsingleton (positiveTwistedCentre θ) ∧ (∀ q, ¬ D.SpecialPrenorm 1 q) ∧
      (∀ t, ρ t = coord (rationalPoints.map e.hom ((geomEquiv G).symm t))) ∧
      Function.Injective ρ ∧ (∀ t, (ρ t).det = 1) ∧ (∀ X : Mat, X.det = 1 → ∃ t, ρ t = X) ∧
      (∀ t, ρ (geomAut θ t) * B * (ρ t)ᵀ = B) ∧
      (∀ t, t ∈ geomFull hG θ 1 ↔ ρ t * B * (ρ t)ᵀ = B) := by
  obtain ⟨E, hE, hA, hQ, hS, j, B, B', i, σ, a, ε, hB, hB', hi, hσ, ha, hbar, hε, hs, hact⟩ :=
    pairExpansionUnitaryArithmetic
  have hne : i ≠ 0 := by
    intro h
    simp [h] at hi
  obtain ⟨G, hG, e, he⟩ := split_form E j B ε hact P 1 one_ne_zero (by rw [one_smul]; exact hB)
  obtain ⟨H, hH, f, hf⟩ := split_form E j B' ε hact J i hne hB'
  obtain ⟨φ, hφ⟩ := exists_duality P det_P_ne
  obtain ⟨θ, ht⟩ := rational_duality ε hG e he φ hφ
  have hθ := quasiSemisimple_duality θ (model_reductive (AlgebraicClosure ℚ)) e φ ht (by
    intro x
    apply coord_injective
    exact dual_unique det_P_ne (coord_det _) (hφ _) (dual_reverse (Or.inl (by simp [P])) (hφ x)))
  have hsplit := quasiSplit_alternating ε hH f hf
  let ρ : Geom G →* Mat := coord.comp (pointChart e).toMonoidHom
  have hinj : Function.Injective ρ := coord_injective.comp (pointChart e).injective
  have hsur (X : Mat) (hX : X.det = 1) : ∃ t, ρ t = X := by
    obtain ⟨x, hx⟩ := coord_surjective X hX
    obtain ⟨t, rfl⟩ := (pointChart e).surjective x
    exact ⟨t, hx⟩
  let d := e ≪≫ f.symm
  have hd (t : Geom G) : pointChart f (geomIso d t) = pointChart e t := by
    rw [pointChart_iso, show d ≪≫ f = e by simp [d]]
  have hP (τ : Gal ℚ) (h : ε τ) (t : Geom G) : ρ (τ • t) * P * ((ρ t).map τ)ᵀ = P := by
    change coord (pointChart e (τ • t)) * P * _ = _
    rw [pointChart_smul]
    exact (he τ _).2 h
  obtain ⟨L, D, hD⟩ := inner_chart hsplit θ d ε hε σ hs a ha ρ hinj hsur (by
    intro τ h t
    change coord (pointChart e (τ • t)) = coord (pointChart e _)
    rw [← hd ((geomIso d).symm _), MulEquiv.apply_symm_apply, pointChart_smul, pointChart_smul]
    refine ((he τ _).1 h).trans (Eq.trans ?_ ((hf τ _).1 h).symm)
    change (coord (pointChart e t)).map τ = (coord (pointChart f (geomIso d t))).map τ
    rw [hd]) hP (by
    intro τ h t
    change coord (pointChart e ((geomIso d).symm (τ • geomIso d t))) * J *
      ((coord (pointChart e t)).map τ)ᵀ = _
    rw [← hd, MulEquiv.apply_symm_apply, ← hd t, pointChart_smul]
    exact (hf τ _).2 h)
  have hdual : ∀ t, ρ (geomAut θ t) * P * (ρ t)ᵀ = P := by
    intro t
    change coord (pointChart e (geomIso _ t)) * P * _ = _
    rw [pointChart_iso, ht]
    have hc : pointChart (e ≪≫ φ) t = rationalPoints.map φ.hom (pointChart e t) :=
      map_composite e φ _
    rw [hc]
    exact hφ _
  have hfix := full_one hG θ ρ hinj hdual
  have hcomm := SpecialPrenormObstruction.unitary_commutant hG θ 1 ρ a ha hinj
    (fun _ => coord_det _) hsur hfix
  obtain ⟨hell, hreg, hno, -⟩ := pairExpansionUnitary hG D σ ρ a
    hθ hσ ha hbar hinj (fun _ => coord_det _) hsur (hP σ hs) hD hfix
  exact ⟨G, hG, θ, L, D, e, ρ, hθ, hreg, hell, trivial_positive hG θ hcomm, hno,
    fun _ => rfl, hinj, fun _ => coord_det _, hsur, hdual, hfix⟩

end

/-- The two rational unitary forms give an elliptic obstruction, and hence
contradict the expansion under the stated global comparison hypotheses. -/
theorem pairExpansionUnitaryExample : PairExpansionUnitaryExampleStatement := by
  obtain ⟨G, hG, θ, L, D, _, _, hθ, hreg, hell, _, hno, -⟩ := pairExpansionUnitaryChart
  have hex : ¬ PairExpansion.EllipticPrenorms.{0} := by
    intro hall
    obtain ⟨q, h⟩ := hall hG D hθ hreg ⟨1, hell⟩
    exact hno q h
  refine ⟨⟨G, hG, θ, L, D, hθ, hreg, hell, hno⟩, hex, ?_⟩
  intro hm hs hp hv hc ha
  exact hex (PairExpansion.ellipticPrenorms_of_pairExpansion rationalExpansion hm
    ellipticIndex hs hp specialPairs hv hc ha)

end Langlands.Stabilization.TwistedElliptic
