import Langlands.TraceFormula.AdelicGroupAutomorphism
import Langlands.GroupScheme.GeneralLinearSmoothProof
import Langlands.GroupScheme.Dynamic.GeneralLinearBaseChange
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.GroupScheme.Rational.AffineWeilSplitRankProof
import Langlands.GroupScheme.Rational.SplitRankReduction
import Langlands.GroupScheme.Rational.SplitTorusMonomorphism
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # The diagonal scalar split component of Weil-restricted general linear groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.SplitComponent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

private local instance weilScalarTorus_affine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance weilScalarTorus_smooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (r : ℕ)

local notation "G" => GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "GL" => GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of L)
local notation "H" => AffineWeil.unitBaseChange K L G
local notation "W" => AffineWeil.groupScheme K L H
local notation "T" => Gm (Spec (CommRingCat.of K))
local notation "a" => GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
local notation "b" => GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of L)

/-- The scalar embedding of the base, followed by the actual Weil unit. -/
def weilGeneralLinearScalarMap : (T).toGrp ⟶ W := a ≫ AffineWeil.unit K L G

private theorem weilScalarTorus_closed : IsClosedSubgroup (weilGeneralLinearScalarMap K L r) :=
  (GeneralLinear.isClosedSubgroup_scalarTorus (Fin (r + 1)) (CommRingCat.of K)).comp
    (AffineWeil.isClosedImmersion_unit K L G)

private theorem weilScalarTorus_central : IsCentral (weilGeneralLinearScalarMap K L r) := by
  let R := CommRingCat.of K
  let p := latticeCorep R (FreeAbelianGroup PUnit.{u + 1})
  let d := AffineWeil.corepresentableBy K L H
  let e := torusIso R PUnit ≪≫ (splitTorus.gmIso (Spec R)).symm
  let α := natOfHom p d (e.hom ≫ weilGeneralLinearScalarMap K L r)
  have hα : IsCentralNat α := by
    intro A x y
    let z := (Corepresented.affinePointsEquiv _ p A).symm x
    let zT : GroupScheme.affinePoints (T).toGrp A := z ≫ e.hom.hom.hom
    let zG : (G).affinePoints A := zT ≫ (a).hom.hom
    have hact : α.app A x = AffineWeil.unitPointHom K L G A zG := by
      rw [natOfHom_app, ← AffineWeil.unit_affinePoints K L G A zG]
      change AffineWeil.pointsEquiv K L H A (z ≫ (e.hom ≫ weilGeneralLinearScalarMap K L r).hom.hom) =
        AffineWeil.pointsEquiv K L H A (zG ≫ (AffineWeil.unit K L G).hom.hom)
      simp only [weilGeneralLinearScalarMap, zG, zT, Grp.comp_hom_hom, Category.assoc]
    rw [hact]
    let B := CommAlgCat.of K (L ⊗[K] A)
    let f : A ⟶ B := CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A)
    let j := affinePointsBaseChangeMulEquiv K L (L ⊗[K] A) G
    let zB : GroupScheme.affinePoints (T).toGrp B := GroupScheme.affinePointMap (T).toGrp f zT
    have hcent := GroupScheme.GeneralLinear.isCentral_scalarTorus (n := Fin (r + 1))
      (R := CommRingCat.of K)
    have hc : Commute (zB ≫ (a).hom.hom) (j.symm y) :=
      commute_of_mem_center (hcent _ zB) (j.symm y)
    have hz : (G).affinePointMap f zG = zB ≫ (a).hom.hom := by
      change (algSpec R).map f.op ≫ zT ≫ (a).hom.hom = ((algSpec R).map f.op ≫ zT) ≫ (a).hom.hom
      exact (Category.assoc ((algSpec R).map f.op) zT (a).hom.hom).symm
    change Commute (j ((G).affinePointMap f zG)) y
    rw [hz, ← j.apply_symm_apply y]
    exact hc.map j
  have h := isCentral_groupSchemeMap p d hα
  rw [show α = natOfHom p d (e.hom ≫ weilGeneralLinearScalarMap K L r) from rfl, groupSchemeMap_natOfHom] at h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h.comp e.inv

private theorem exists_upper_centralSplitTorus [Algebra.FormallyUnramified K L]
    (H₀ : GroupScheme (Spec (CommRingCat.of L))) [IsAffine H₀.X.left]
    [LocallyOfFiniteType H₀.X.hom]
    (S : CommGroupScheme (Spec (CommRingCat.of K))) (j : S.toGrp ⟶ AffineWeil.groupScheme K L H₀)
    (hj : IsCentralSplitTorus j) (I : Type u) [Finite I]
    (e : S.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) :
    ∃ j' : splitTorus (Spec (CommRingCat.of L)) I ⟶ H₀,
      IsCentralSplitTorus (A := splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I) j' := by
  let p := latticeCorep (CommRingCat.of K) (FreeAbelianGroup I)
  let q := latticeCorep (CommRingCat.of L) (FreeAbelianGroup I)
  let d := AffineWeil.corepresentableBy K L H₀
  let f := ((torusIso (CommRingCat.of K) I).hom ≫ e.inv) ≫ j
  let α := natOfHom p d f
  have hf : IsClosedSubgroup f := hj.1.2.iso_comp ((torusIso (CommRingCat.of K) I) ≪≫ e.symm)
  have hα : ∀ A, Function.Injective (α.app A) := AffineWeil.Rank.natOfHom_injective p d f hf
  have hαc : IsCentralNat α := isCentralNat_of_isCentral p d (by
    rw [show α = natOfHom p d f from rfl, groupSchemeMap_natOfHom]
    exact hj.2.comp _)
  let β := AffineWeil.counitTrans K H₀ α
  have hβc : IsCentralNat β := AffineWeil.isCentralNat_counitTrans K H₀ hαc
  have hβ := AffineWeil.Rank.counit_classify_surjective K L H₀ α hα
  let j₀ := homOfNat H₀ q β
  have hj₀ : IsClosedSubgroup j₀ :=
    (isClosedSubgroup_groupSchemeMap q (AffineCoordinates.corepresentation H₀) hβ).comp_iso
      (AffineCoordinates.groupSchemeIso H₀)
  exact ⟨(torusIso (CommRingCat.of L) I).inv ≫ j₀,
    ⟨⟨isSplitTorus_splitTorus I, hj₀.iso_comp (torusIso (CommRingCat.of L) I).symm⟩,
      (isCentral_homOfNat H₀ q hβc).comp _⟩⟩

private theorem weilCentralSplitTorus_card_le [Algebra.FormallyUnramified K L]
    (S : CommGroupScheme (Spec (CommRingCat.of K))) (j : S.toGrp ⟶ W)
    (hj : IsCentralSplitTorus j) (I : Type u) [Finite I]
    (e : S.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) : Nat.card I ≤ Nat.card PUnit.{u + 1} := by
  let z : H ≅ GL := GroupScheme.GeneralLinear.baseChangeIso (Fin (r + 1)) (Spec.algebraMap K L)
  obtain ⟨j', hj'⟩ := exists_upper_centralSplitTorus K L H S j hj I e
  let b₁ : splitTorus (Spec (CommRingCat.of L)) I ⟶ GL := j' ≫ z.hom
  have hb₁ : IsCentralSplitTorus
      (A := splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I) b₁ :=
    ⟨⟨isSplitTorus_splitTorus I, hj'.1.2.comp_iso z⟩, hj'.2.comp_iso z⟩
  obtain ⟨g, hg⟩ := (GeneralLinear.scalarTorus_isSplitComponent (n := Fin (r + 1)) L).exists_comp_eq
    (finiteType_coordinateAlgebra GL) hb₁
  exact card_le_card_of_split_factorization PUnit I (splitTorus.gmIso _) b₁ hb₁.1.2 b g hg

private theorem weilUnit_fixed (G₀ : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G₀.X.left]
    [LocallyOfFiniteType G₀.X.hom] (σ : L ≃ₐ[K] L) :
    AffineWeil.unit K L G₀ ≫ AffineWeil.unitGaloisAction K L G₀ σ = AffineWeil.unit K L G₀ := by
  let W₀ := weilGroup K L G₀
  let U : G₀ ⟶ W₀ := AffineWeil.unit K L G₀
  let g : W₀ ⟶ W₀ := AffineWeil.unitGaloisAction K L G₀ σ
  let A := CommAlgCat.of K (AffineCoordinateRing K G₀.X)
  let e : (algSpec (CommRingCat.of K)).obj (op A) ≅ G₀.X := (affineSchemeOverIso K G₀.X).symm
  let x : G₀.affinePoints A := e.hom
  let y : W₀.affinePoints A := G₀.affinePointsTarget U A x
  let c := AffineWeil.unitGroundPointsEquiv K L G₀ A
  have h := AffineWeil.unitGaloisAction_groundPoints K L G₀ σ A y
  have hy : c y = TensorGaloisPoint.extend K L A G₀ x :=
    AffineWeil.unitGroundPointsEquiv_unit K L G₀ A x
  have hfix : y ≫ g.hom.hom = y := by
    apply c.injective
    change c (W₀.affinePointsTarget g A y) = c y
    change c (W₀.affinePointsTarget g A y) = TensorGaloisPoint.conjugate K L A G₀ σ (c y) at h
    rw [hy, TensorGaloisPoint.conjugate_extend, ← hy] at h
    exact h
  change U ≫ g = U
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom]
  apply (cancel_epi e.hom).mp
  change (x ≫ U.hom.hom ≫ g.hom.hom) = x ≫ U.hom.hom
  exact (Category.assoc x U.hom.hom g.hom.hom).symm.trans hfix

/-- In positive rank the diagonal scalar torus is a split component of the Weil restriction. -/
def WeilGeneralLinearScalarTorusStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.FormallyUnramified K L] (r : ℕ), IsSplitComponent (weilGeneralLinearScalarMap K L r) ∧
      ∀ σ : L ≃ₐ[K] L,
        weilGeneralLinearScalarMap K L r ≫ (unitGaloisAut K L (GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) σ).asIso.hom =
          weilGeneralLinearScalarMap K L r

theorem weilGeneralLinearScalarTorus : WeilGeneralLinearScalarTorusStatement.{u} := by
  intro K L _ _ _ _ _ r
  constructor
  · refine ⟨⟨⟨isSplitTorus_gm, weilScalarTorus_closed K L r⟩, weilScalarTorus_central K L r⟩, ?_⟩
    intro S j hj f hf
    obtain ⟨I, hI, ⟨e⟩⟩ := hj.1.1
    let : Finite I := hI
    let e₀ := splitTorus.gmIso (Spec (CommRingCat.of K))
    let f₀ : splitTorus (Spec (CommRingCat.of K)) PUnit ⟶ splitTorus (Spec (CommRingCat.of K)) I :=
      e₀.inv ≫ f ≫ e.hom
    have hfclosed : IsClosedSubgroup f := hj.1.2.of_comp (hf.symm ▸ weilScalarTorus_closed K L r)
    have hf₀ : IsClosedSubgroup f₀ := (hfclosed.comp_iso e).iso_comp e₀.symm
    have h₁ := splitTorus.card_le_card_of_isClosedSubgroup PUnit I f₀ hf₀
    have h₂ := weilCentralSplitTorus_card_le K L r S j hj I e
    let : IsClosedImmersion f₀.hom.hom.left := hf₀
    let : Mono f₀.hom.hom := Over.mono_of_mono_left _
    let : IsIso f₀ := splitTorus.isIso_of_mono_of_card_eq PUnit I f₀ (Nat.le_antisymm h₁ h₂)
    have heq : f = e₀.hom ≫ f₀ ≫ e.inv := by simp only [f₀, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
    rw [heq]
    infer_instance
  · intro σ
    let G₀ := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
    let W₀ := weilGroup K L G₀
    let a₀ := GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
    have h := weilUnit_fixed K L G₀ σ
    have key := congrArg (fun f : G₀ ⟶ W₀ => a₀ ≫ f) h
    simpa only [unitGaloisAut_hom, weilGeneralLinearScalarMap, Category.assoc] using key

end Langlands.TraceFormula
