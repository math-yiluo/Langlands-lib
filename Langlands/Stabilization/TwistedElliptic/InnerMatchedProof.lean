import Langlands.Stabilization.TwistedElliptic.InnerMatched
import Langlands.Stabilization.TwistedElliptic.InnerMatrixDescent
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.GroupScheme.IntegralLinearEmbedding.ClosedEmbedding
import Langlands.GroupScheme.MatrixRepresentationTensor
import Langlands.GroupScheme.MatrixRepresentation.Reindex
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.Endoscopy.Weighted.DiagramQuotientDescentProof

/-! # Closed representations matched across the inner isomorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Kronecker Matrix Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.Weighted GaloisPointComparison

universe u

namespace InnerMatched

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F]
  {B H : GroupScheme (Spec (CommRingCat.of F))} {n m : ℕ}

local notation "K" => AlgebraicClosure F
local notation "𝔸" => CommAlgCat.of F (AlgebraicClosure F)

private theorem copies_closed (hH : IsConnectedReductive H) (τ : MatrixRepresentation H (Fin n))
    (hτ : IsClosedSubgroup τ) [NeZero m] (e : Fin n × Fin m ≃ Fin (n*m)) :
    IsClosedSubgroup ((τ.tensor (MatrixRepresentation.trivial H (Fin m))).reindex e) := by
  let rep := τ.tensor (MatrixRepresentation.trivial H (Fin m))
  have : Mono τ.hom.hom := hτ.mono_overHom
  have : Mono (rep.reindex e).hom.hom := by
    constructor
    intro T a b h
    have he : (rep.reindex e).pointMatrix T a = (rep.reindex e).pointMatrix T b := by
      rw [MatrixRepresentation.pointMatrix_apply, MatrixRepresentation.pointMatrix_apply, h]
    rw [MatrixRepresentation.reindex_pointMatrix, MatrixRepresentation.reindex_pointMatrix] at he
    have he' : τ.pointMatrix T a = τ.pointMatrix T b := by
      apply Units.ext
      ext i j
      have hij := congrArg (fun z => z.val (e (i,0)) (e (j,0))) he
      simp only [MatrixRepresentation.reindexGL_val, Matrix.submatrix_apply, e.symm_apply_apply,
        rep, MatrixRepresentation.tensor_pointMatrix_entry, MatrixRepresentation.trivial_pointMatrix,
        Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply_eq, mul_one] at hij
      exact hij
    exact (cancel_mono τ.hom.hom).mp ((GeneralLinear.pointsEquiv _ _ T).injective he')
  have := hH.smooth
  have := hH.isAffineHom
  have := hH.connectedSpace
  have := GeneralLinear.smoothStatement (Fin (n*m)) (CommRingCat.of F)
  exact HomImage.isClosedSubgroup_of_mono (rep.reindex e)

private theorem ext_comp {J : GroupScheme (Spec (CommRingCat.of F))}
    (f : overClosure B ⟶ overClosure H) (g : overClosure H ⟶ overClosure J) (x : Geom B) :
    diagramExtensionPoints (f ≫ g) x = diagramExtensionPoints g (diagramExtensionPoints f x) := by
  change geomEquiv J (((geomEquiv B).symm x) ≫ (f.hom.hom ≫ g.hom.hom)) =
    geomEquiv J (((geomEquiv H).symm (geomEquiv H (((geomEquiv B).symm x) ≫ f.hom.hom))) ≫ g.hom.hom)
  rw [MulEquiv.symm_apply_apply, Category.assoc]

private theorem ext_map (f : B ⟶ H) (x : Geom B) :
    diagramExtensionPoints ((GroupScheme.baseChange (toAlgebraicClosure F)).map f) x =
      B.affinePointsTarget f 𝔸 x := by
  change baseChangeCoeffEquiv F K H (rationalPoints.map
    ((GroupScheme.baseChange (baseMap F K)).map f) ((baseChangeCoeffEquiv F K B).symm x)) = _
  rw [baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply]

private theorem closed_iso (e : overClosure B ≅ overClosure H) : IsClosedSubgroup e.hom := by
  change IsClosedImmersion e.hom.hom.hom.left
  have := isIso_left_of_iso e
  infer_instance

private theorem closed_descent (hB : IsConnectedReductive B)
    (f : B ⟶ GeneralLinear.groupScheme (Fin n) (CommRingCat.of F))
    (hf : IsClosedSubgroup ((GroupScheme.baseChange (toAlgebraicClosure F)).map f)) :
    IsClosedSubgroup f := by
  have := hB.isAffineHom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine (GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
    isAffine_of_isAffineHom (GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom
  exact IsClosedSubgroup.of_baseChange_of_isAffine _ hf

private theorem galois_matrix (τ : MatrixRepresentation H (Fin n)) (σ : Gal F) (x : Geom H) :
    (τ.affineMatrix 𝔸 (σ • x)).val = (τ.affineMatrix 𝔸 x).val.map σ :=
  congrArg Units.val (τ.affineMatrix_naturality (CommAlgCat.ofHom σ.toAlgHom) x)

private theorem ext_iso (e : overClosure B ≅ overClosure H) (x : Geom B) :
    diagramExtensionPoints e.hom x = geomIso e x := rfl

private theorem point_formula (e : overClosure B ≅ overClosure H)
    (τ : MatrixRepresentation H (Fin n)) (T : GL (Fin n) K) (x : Geom B) :
    let J := GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
    let E := GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) 𝔸
    let α := (overClosure J).innerIso ((geomEquiv J).symm (E.symm T))
    let j := (GroupScheme.baseChange (toAlgebraicClosure F)).map τ
    E (diagramExtensionPoints (e.hom ≫ j ≫ α.hom) x) =
      T * τ.affineMatrix 𝔸 (geomIso e x) * T⁻¹ := by
  dsimp only
  rw [ext_comp, ext_comp, ext_map, ext_iso, ext_iso,
      InnerFormTransport.geomIso_innerIso, map_mul, map_mul, map_inv,
      MulEquiv.apply_symm_apply]
  rfl

private theorem equivariance {f : overClosure B ⟶
    overClosure (GeneralLinear.groupScheme (Fin n) (CommRingCat.of F))}
    (σ : Gal F) (x : Geom B)
    (hf : let E := GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) 𝔸
          (E (diagramExtensionPoints f x)).val.map σ =
            (E (diagramExtensionPoints f (σ • x))).val) :
    diagramExtensionPoints f (σ • x) = σ • diagramExtensionPoints f x := by
  apply (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) 𝔸).injective
  apply Units.ext
  have h := galois_matrix (MatrixRepresentation.standard (Fin n) (CommRingCat.of F)) σ
    (diagramExtensionPoints f x)
  rw [MatrixRepresentation.standard_affineMatrix, MatrixRepresentation.standard_affineMatrix] at h
  exact hf.symm.trans h.symm

variable [NumberField F]

private theorem descend_hom (hB : IsConnectedReductive B) [IsAffineHom H.X.hom]
    (f : overClosure B ⟶ overClosure H)
    (he : ∀ (σ : Gal F) (x : Geom B),
      diagramExtensionPoints f (σ • x) = σ • diagramExtensionPoints f x) :
    ∃ ρ : B ⟶ H, (GroupScheme.baseChange (toAlgebraicClosure F)).map ρ = f := by
  have := hB.smooth
  have := hB.isAffineHom
  exact DiagramQuotientDescentProof.exists_hom_of_equivariant (F := F) («K» := K)
    (G := B) (H := H) f he

private theorem descend (hB : IsConnectedReductive B)
    (e : overClosure B ≅ overClosure H) (τ : MatrixRepresentation H (Fin n))
    (hτ : IsClosedSubgroup τ) (T : GL (Fin n) K)
    (hT : ∀ (σ : Gal F) (x : Geom B),
      (T * τ.affineMatrix 𝔸 (geomIso e x) * T⁻¹).val.map σ =
      (T * τ.affineMatrix 𝔸 (geomIso e (σ • x)) * T⁻¹).val) :
    ∃ ρ : MatrixRepresentation B (Fin n), IsClosedSubgroup ρ ∧
      ∀ x : Geom B, ρ.affineMatrix 𝔸 x = T * τ.affineMatrix 𝔸 (geomIso e x) * T⁻¹ := by
  let J := GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
  let E := GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) 𝔸
  let α := (overClosure J).innerIso ((geomEquiv J).symm (E.symm T))
  let j := (GroupScheme.baseChange (toAlgebraicClosure F)).map τ
  let f : overClosure B ⟶ overClosure J := e.hom ≫ j ≫ α.hom
  have hf (x : Geom B) : E (diagramExtensionPoints f x) =
      T * τ.affineMatrix 𝔸 (geomIso e x) * T⁻¹ := point_formula e τ T x
  have he (σ : Gal F) (x : Geom B) : diagramExtensionPoints f (σ • x) =
      σ • diagramExtensionPoints f x := by
    apply equivariance (f := f)
    change (E (diagramExtensionPoints f x)).val.map σ =
      (E (diagramExtensionPoints f (σ • x))).val
    rw [hf, hf, hT]
  obtain ⟨ρ, hρ'⟩ := descend_hom hB f he
  refine ⟨ρ, closed_descent hB ρ ?_, fun x => ?_⟩
  · rw [hρ']
    exact (closed_iso e).comp ((hτ.baseChange _).comp (closed_iso α))
  · change E (B.affinePointsTarget ρ 𝔸 x) = _
    rw [← ext_map, hρ', hf]

private theorem conjugate_copies {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
    {P : Enlargement M R} (Y : P.Inner D) (τ : MatrixRepresentation P.H (Fin n)) :
    ∃ (m : ℕ) (_ : NeZero m) (T : GL (Fin n × Fin m) K),
      ∀ (σ : Gal F) (x : Geom Y.B),
        (T.val * ((τ.affineMatrix 𝔸 (geomIso Y.e x)).val ⊗ₖ (1 : Matrix (Fin m) (Fin m) K)) *
          (T⁻¹).val).map σ = T.val *
          ((τ.affineMatrix 𝔸 (geomIso Y.e (σ • x))).val ⊗ₖ (1 : Matrix (Fin m) (Fin m) K)) *
          (T⁻¹).val := by
  let c : Gal F → Geom P.H := fun σ => GaloisH1.onPoints P.j (D.u σ)
  let r := fun x : Geom Y.B => (τ.affineMatrix 𝔸 (geomIso Y.e x)).val
  let u := fun σ : Gal F => (τ.affineMatrix 𝔸 (c σ))⁻¹
  have hu : IsLocallyConstant u :=
    D.u_cont.comp (fun z => (τ.affineMatrix 𝔸 (GaloisH1.onPoints P.j z))⁻¹)
  refine InnerMatrixDescent.exists_equivariant_copies (F := F) r u (hu.eventually_eq 1) ?_
  intro σ x
  have h : geomIso Y.e (σ • x) = c σ * (σ • geomIso Y.e x) * (c σ)⁻¹ := Y.descent σ x
  dsimp only [r, u]
  rw [h, ← galois_matrix, map_mul, map_mul, map_inv, inv_inv]
  simp only [Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]
  rw [mul_assoc, Units.inv_mul, mul_one]

omit [NumberField F] in
private theorem reindex_conjugation (e : Fin n × Fin m ≃ Fin (n*m))
    (τ : MatrixRepresentation H (Fin n)) (T : GL (Fin n × Fin m) K) (x : Geom H) :
    let τ' := (τ.tensor (MatrixRepresentation.trivial H (Fin m))).reindex e
    let T' := Chevalley.reindexGL e T
    (T' * τ'.affineMatrix 𝔸 x * T'⁻¹).val =
      (T.val * ((τ.affineMatrix 𝔸 x).val ⊗ₖ (1 : Matrix (Fin m) (Fin m) K)) * (T⁻¹).val).submatrix
        e.symm e.symm := by
  dsimp only
  rw [MatrixRepresentation.reindex_affineMatrix, ← map_inv, ← map_mul, ← map_mul,
    MatrixRepresentation.tensor_affineMatrix, MatrixRepresentation.trivial_affineMatrix]
  rfl

end InnerMatched

open InnerMatched in
set_option maxHeartbeats 1400000 in
theorem innerMatched : InnerMatchedStatement.{u} := by
  intro F _ _ G θ L D q M R P Y
  have := P.reductive.smooth
  obtain ⟨n, τ, hτ⟩ := IntegralLinearEmbedding.exists_isClosedSubgroup_of_pid F P.H
    inferInstance P.reductive.isAffineHom inferInstance
  obtain ⟨m, hm, T, hT⟩ := conjugate_copies Y τ
  let e : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
  let τ' := (τ.tensor (MatrixRepresentation.trivial P.H (Fin m))).reindex e
  let T' := Chevalley.reindexGL e T
  have hτ' : IsClosedSubgroup τ' := copies_closed P.reductive τ hτ e
  have hT' (σ : Gal F) (x : Geom Y.B) :
      (T' * τ'.affineMatrix (CommAlgCat.of F (AlgebraicClosure F)) (geomIso Y.e x) * T'⁻¹).val.map σ =
      (T' * τ'.affineMatrix (CommAlgCat.of F (AlgebraicClosure F)) (geomIso Y.e (σ • x)) * T'⁻¹).val := by
    rw [reindex_conjugation, reindex_conjugation, ← hT σ x]
    rfl
  obtain ⟨ρ, hρ, he⟩ := descend Y.reductive Y.e τ' hτ' T' hT'
  refine ⟨n*m, ρ, τ', hρ, hτ', T'⁻¹, fun x => ?_⟩
  rw [he, inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]

end Langlands.Stabilization.TwistedElliptic
