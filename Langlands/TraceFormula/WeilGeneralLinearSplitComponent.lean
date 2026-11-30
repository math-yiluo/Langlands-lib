import Langlands.TraceFormula.AdelicGroupAutomorphism
import Langlands.TraceFormula.GeneralLinearWeilAdelicLocalizationProof
import Langlands.GroupScheme.AffineWeilUnitGalois
import Langlands.GroupScheme.Rational.AffineWeilSplitRankProof
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndex
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.GroupScheme.Torus.ExponentCharacters
import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterDiagonal
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.GroupScheme.Reductive.AffineWeilConnectedReductive
import Langlands.Global.AdelicRestrictionSplitCentreCanonical

/-!
# A Galois-fixed split component of `Res_{L/K} GL_n`

See `WeilGeneralLinearSplitComponent.md`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula.WeilGeneralLinearSplitComponent

open Langlands.GroupScheme Langlands.GroupScheme.SplitComponent
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.TraceFormula.GeneralLinearWeilAdelicLocalization (affinePointsEquiv_baseChange)

local instance isAffineGL (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance smoothGL (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
/-- The `GL_n` group scheme over `K`, for the bound variables `K` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
/-- The Weil restriction `Res_{L/K} GL_n`, for the bound variables `K`, `L` and `n`. -/
local notation "Wₙ" => weilGroup K L GLₙ

/-! ### Split components, exponent characters and scalar points -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Postcomposing a split component with an isomorphism gives a split component. -/
theorem isSplitComponent_comp_iso {k : Type u} [Field k]
    {G G' : GroupScheme (Spec (CommRingCat.of k))}
    {A : CommGroupScheme (Spec (CommRingCat.of k))} {i : A.toGrp ⟶ G}
    (hi : IsSplitComponent i) (e : G ≅ G') : IsSplitComponent (i ≫ e.hom) := by
  refine ⟨⟨(IsSplitSubtorus.comp_iso_iff i e).mpr hi.1.1, hi.1.2.comp_iso e⟩, ?_⟩
  intro A' i' hi' f hf
  apply hi.2 A' (i' ≫ e.inv)
    ⟨(IsSplitSubtorus.comp_iso_iff i' e.symm).mpr hi'.1, hi'.2.comp_iso e.symm⟩ f
  rw [← Category.assoc, hf, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- On an affine test, an exponent character of a split torus takes the corresponding
monomial value in the unit coordinates. -/
theorem gm_affinePointsEquiv_exponentCharacter {R : CommRingCat.{u}} (I : Type u) [Fintype I]
    (m : I → ℤ) (A : CommAlgCat.{u} R)
    (y : (algSpec R).obj (op A) ⟶ (splitTorus (Spec R) I).X) :
    Gm.affinePointsEquiv ((algSpec R).obj (op A)).hom
        (y ≫ (CommGroupScheme.groupHom (splitTorus.exponentCharacter (Spec R) I m)).hom.hom) =
      ∏ j, splitTorus.affinePointsEquiv I ((algSpec R).obj (op A)).hom y j ^ m j := by
  have h := splitTorus.pointsEquiv_exponentCharacter (Spec R) I m
    (U := Over.mk ((algSpec R).obj (op A)).hom) y
  unfold Gm.affinePointsEquiv
  rw [MulEquiv.trans_apply, h, map_prod]
  simp only [map_zpow]
  rfl

/-- On an affine test, the scalar torus of `GL_n` sends a unit to its scalar matrix. -/
theorem affinePointsEquiv_scalarTorus {R : CommRingCat.{u}} (n : ℕ) (A : CommAlgCat.{u} R)
    (x : (algSpec R).obj (op A) ⟶ (Gm (Spec R)).X) :
    GeneralLinear.affinePointsEquiv (Fin n) R A
        (x ≫ (GeneralLinear.scalarTorus (Fin n) R).hom.hom) =
      Matrix.GeneralLinearGroup.scalar (Fin n)
        (Gm.affinePointsEquiv ((algSpec R).obj (op A)).hom x) := by
  rw [GeneralLinear.scalarTorus_eq_diagonalCocharacter,
    GeneralLinear.CocharacterDiagonal.affinePointsEquiv_diagonalCocharacter]
  apply Units.ext
  apply Matrix.ext
  intro a b
  rw [GeneralLinear.coe_diagonalUnits, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  simp

/-! ### Central split tori of the restriction are fixed by the Galois action -/

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

omit [FiniteDimensional K L] in
/-- The Galois action on `Res_{L/K} GL_n` fixes every point extended from `GL_n`. -/
theorem unitGaloisPointHom_unitPointHom (n : ℕ) (σ : L ≃ₐ[K] L)
    (C : CommAlgCat.{u} (CommRingCat.of K)) (p : (GLₙ).affinePoints C) :
    AffineWeil.unitGaloisPointHom K L GLₙ σ C (AffineWeil.unitPointHom K L GLₙ C p) =
      AffineWeil.unitPointHom K L GLₙ C p := by
  change affinePointsBaseChangeMulEquiv K L (L ⊗[K] C) GLₙ
      (TensorGaloisPoint.conjugate K L C GLₙ σ
        ((affinePointsBaseChangeMulEquiv K L (L ⊗[K] C) GLₙ).symm
          (affinePointsBaseChangeMulEquiv K L (L ⊗[K] C) GLₙ
            ((GLₙ).affinePointMap (CommAlgCat.ofHom Algebra.TensorProduct.includeRight) p)))) =
    affinePointsBaseChangeMulEquiv K L (L ⊗[K] C) GLₙ
      ((GLₙ).affinePointMap (CommAlgCat.ofHom Algebra.TensorProduct.includeRight) p)
  rw [MulEquiv.symm_apply_apply]
  exact congrArg (affinePointsBaseChangeMulEquiv K L (L ⊗[K] C) GLₙ)
    (TensorGaloisPoint.conjugate_extend K L C GLₙ σ p)

variable [Algebra.IsSeparable K L]

set_option maxHeartbeats 1600000 in
/-- A central natural homomorphism from a split lattice torus over `K` into the points of
`Res_{L/K} GL_n` takes every value in the image of `GL_n`: its values are scalar matrices
with entries extended from the test algebra. -/
theorem central_app_eq_unitPointHom (n : ℕ) (hn : 0 < n) (I : Type u) [Fintype I]
    (α : latticeFunctor (CommRingCat.of K) (FreeAbelianGroup I) ⟶
      AffineWeil.pointFunctor K L (AffineWeil.unitBaseChange K L GLₙ))
    (hα : IsCentralNat α) (C : CommAlgCat.{u} (CommRingCat.of K))
    (χ : (latticeFunctor (CommRingCat.of K) (FreeAbelianGroup I)).obj C) :
    ∃ p : (GLₙ).affinePoints C, α.app C χ = AffineWeil.unitPointHom K L GLₙ C p := by
  classical
  let G := AffineWeil.unitBaseChange K L GLₙ
  let pL := latticeCorep (CommRingCat.of L) (FreeAbelianGroup I)
  let β := AffineWeil.counitTrans K G α
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have hβ : IsCentralNat β := AffineWeil.isCentralNat_counitTrans K G hα
  let f := homOfNat G pL β
  have hf : IsCentral f := isCentral_homOfNat G pL hβ
  let bc := GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)
  let j : (Gm (Spec (CommRingCat.of L))).toGrp ⟶ G :=
    GeneralLinear.scalarTorus (Fin n) (CommRingCat.of L) ≫ bc.inv
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hj : IsSplitComponent j :=
    isSplitComponent_comp_iso (GeneralLinear.scalarTorus_isSplitComponent L) bc.symm
  let eL := torusIso (CommRingCat.of L) I
  obtain ⟨d, hd⟩ := hj.exists_comp_eq_of_isCentral (finiteType_coordinateAlgebra G)
    (eL.inv ≫ f) (isSplitTorus_splitTorus I) (hf.comp _)
  let m := splitTorus.characterLatticeEquiv L I (Additive.ofMul d)
  have hdm : d = CommGroupScheme.groupHom
      (splitTorus.exponentCharacter (Spec (CommRingCat.of L)) I m) := by
    have h1 : (splitTorus.characterLatticeEquiv L I).symm m = Additive.ofMul d :=
      (splitTorus.characterLatticeEquiv L I).symm_apply_apply _
    rw [splitTorus.characterLatticeEquiv_symm_eq] at h1
    change d = CommGroupScheme.groupHom (∑ k, m k • splitTorus.proj _ I k)
    rw [h1]
    rfl
  let c₀ : Cˣ := ∏ k, (freeCharEquiv (CommRingCat.of K) I C χ k) ^ m k
  refine ⟨(GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K) (CommAlgCat.of K C)).symm
    (Matrix.GeneralLinearGroup.scalar (Fin n) c₀), ?_⟩
  -- the value of `α` through the restriction adjunction
  let S := (AffineWeil.tensorFunctor K L).obj C
  let χ' := (AffineWeil.latticeUnit K L).app C χ
  let x := (Corepresented.affinePointsEquiv _ pL S).symm χ'
  have hq : α.app C χ = x ≫ f.hom.hom := by
    have h := congrArg (fun T₀ => T₀.app C χ) (AffineWeil.Rank.unitTrans_counitTrans K L G α)
    simp only at h
    rw [← h, AffineWeil.unitTrans_app, homOfNat_affinePoints, MulEquiv.apply_symm_apply]
  have hf' : f = eL.hom ≫ d ≫ j := by
    rw [hd, Iso.hom_inv_id_assoc]
  have hbc : α.app C χ ≫ bc.hom.hom.hom = ((x ≫ eL.hom.hom.hom) ≫ d.hom.hom) ≫
      (GeneralLinear.scalarTorus (Fin n) (CommRingCat.of L)).hom.hom := by
    rw [hq, hf']
    simp only [j, Grp.comp_hom_hom, Category.assoc]
    rw [← Grp.comp_hom_hom bc.inv bc.hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  -- compare matrices over `L ⊗[K] C`
  apply (affinePointsBaseChangeMulEquiv K L (L ⊗[K] C) GLₙ).symm.injective
  apply (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K)
    (CommAlgCat.of K (L ⊗[K] C))).injective
  rw [← affinePointsEquiv_baseChange K L (L ⊗[K] C) n, MulEquiv.apply_symm_apply]
  change GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of L) S
      (α.app C χ ≫ bc.hom.hom.hom) = GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K)
        (CommAlgCat.of K (L ⊗[K] C))
        ((affinePointsBaseChangeMulEquiv K L (L ⊗[K] C) GLₙ).symm
          (affinePointsBaseChangeMulEquiv K L (L ⊗[K] C) GLₙ
            ((GLₙ).affinePointMap (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
              ((GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K)
                (CommAlgCat.of K C)).symm (Matrix.GeneralLinearGroup.scalar (Fin n) c₀)))))
  rw [MulEquiv.symm_apply_apply, GroupScheme.affinePointMap_apply,
    GeneralLinear.affinePointsEquiv_naturality, MulEquiv.apply_symm_apply, hbc,
    affinePointsEquiv_scalarTorus, hdm, gm_affinePointsEquiv_exponentCharacter]
  have ht : splitTorus.affinePointsEquiv I ((algSpec (CommRingCat.of L)).obj (op S)).hom
      (x ≫ eL.hom.hom.hom) = freeCharEquiv (CommRingCat.of L) I S χ' := by
    have h := algebraPointsEquiv_torusIso (CommRingCat.of L) I S x
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  rw [ht]
  have hc : (∏ k, (freeCharEquiv (CommRingCat.of L) I S χ' k) ^ m k) =
      Units.map (Algebra.TensorProduct.includeRight : C →ₐ[K] L ⊗[K] C).toMonoidHom c₀ := by
    simp only [c₀, map_prod, map_zpow]
    rfl
  rw [hc, Matrix.GeneralLinearGroup.map_scalar]
  rfl

/-- The Galois automorphism of `Res_{L/K} GL_n` attached to `σ` fixes every central split torus
of `Res_{L/K} GL_n`. -/
theorem comp_unitGaloisAut_of_isCentral (n : ℕ) (hn : 0 < n) (σ : L ≃ₐ[K] L)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wₙ)
    (I : Type u) [Finite I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) :
    i ≫ (unitGaloisAut K L GLₙ σ).asIso.hom = i := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let G := AffineWeil.unitBaseChange K L GLₙ
  let pK := latticeCorep (CommRingCat.of K) (FreeAbelianGroup I)
  let corepW := AffineWeil.corepresentableBy K L G
  let eK := torusIso (CommRingCat.of K) I ≪≫ e.symm
  let φ := eK.hom ≫ i
  let α := natOfHom pK corepW φ
  have hα : IsCentralNat α := isCentralNat_of_isCentral pK corepW (by
    rw [groupSchemeMap_natOfHom]
    exact hc.comp _)
  have hfix : α ≫ AffineWeil.unitGaloisTransformation K L GLₙ σ = α := by
    ext C χ
    obtain ⟨p, hp⟩ := central_app_eq_unitPointHom K L n hn I α hα C χ
    change AffineWeil.unitGaloisPointHom K L GLₙ σ C (α.app C χ) = α.app C χ
    rw [hp, unitGaloisPointHom_unitPointHom]
  have hφ : φ ≫ (unitGaloisAut K L GLₙ σ).asIso.hom = φ := by
    rw [unitGaloisAut_hom]
    have h := groupSchemeMap_comp pK corepW corepW α
      (AffineWeil.unitGaloisTransformation K L GLₙ σ)
    rw [hfix, groupSchemeMap_natOfHom] at h
    exact h.symm
  have h2 : eK.hom ≫ (i ≫ (unitGaloisAut K L GLₙ σ).asIso.hom) = eK.hom ≫ i := by
    rw [← Category.assoc]
    exact hφ
  exact (cancel_epi eK.hom).mp h2

/-- `Res_{L/K} GL_n` has a split component fixed by the Galois automorphism attached to `σ`. -/
theorem exists_galoisFixed_isSplitComponent (n : ℕ) (hn : 0 < n) (σ : L ≃ₐ[K] L) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wₙ),
      IsSplitComponent i ∧ i ≫ (unitGaloisAut K L GLₙ σ).asIso.hom = i := by
  obtain ⟨A, a, ha⟩ := exists_isSplitComponent (Wₙ)
  obtain ⟨I, hI, ⟨e⟩⟩ := ha.1.1.1
  exact ⟨A, a, ha, comp_unitGaloisAut_of_isCentral K L n hn σ A a I e ha.1.2⟩

/-- `Res_{L/K} GL_n` is connected reductive. -/
theorem isConnectedReductive_weilGroup (n : ℕ) : IsConnectedReductive (Wₙ) :=
  AffineWeil.isConnectedReductive_restriction K L (AffineWeil.unitBaseChange K L GLₙ)
    (IsConnectedReductive.of_iso (GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L))
      (isConnectedReductive_generalLinear L (Fin n)))

/-- The central split torus data for the simple twisted trace formula of `Res_{L/K} GL_n`: a
split torus `T ≅ 𝔾_m^I` with a central homomorphism `i` into `Res_{L/K} GL_n`, injective on
rational characters with finite-index image and fixed by the Galois automorphism attached
to `σ`. -/
theorem exists_galoisFixed_centralSplitTorus (n : ℕ) (hn : 0 < n) (σ : L ≃ₐ[K] L) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wₙ)
      (I : Type u) (_ : Fintype I) (_ : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I),
      Function.Injective (characterRestrict i) ∧ (characterRestrict i).range.FiniteIndex ∧
        IsCentral i ∧ i ≫ (unitGaloisAut K L GLₙ σ).asIso.hom = i := by
  obtain ⟨T, i, hs, hfix⟩ := exists_galoisFixed_isSplitComponent K L n hn σ
  have hG := isConnectedReductive_weilGroup K L n
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  exact ⟨T, i, I, Fintype.ofFinite I, e,
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hs,
    hs.finiteIndex_range_characterRestrict hG, hs.isCentralSplitTorus.2, hfix⟩

end Langlands.TraceFormula.WeilGeneralLinearSplitComponent
