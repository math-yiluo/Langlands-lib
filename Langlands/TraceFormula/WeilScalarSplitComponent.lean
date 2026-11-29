import Langlands.TraceFormula.AdelicGroupAutomorphism
import Langlands.GroupScheme.Dynamic.GeneralLinearBaseChange
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.GroupScheme.Rational.SplitTorusHomBaseChange
import Langlands.GroupScheme.Quaternionic.OrthogonalMoritaWeightMultiplicity
import Langlands.GroupScheme.SplitComponent.AffineTargetBridge
import Langlands.GroupScheme.AffineWeilTorusAdjunction
import Langlands.GroupScheme.Reductive.AffineWeilConnectedReductive
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndexProof

/-! # The scalar split component of the Weil restriction of `GL_n` -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.GroupScheme Langlands.GroupScheme.SplitComponent AdelicGroupAutomorphism

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

section AffineAdjunction

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {D H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffine D.X.left]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

local notation "b" => Spec.algebraMap K L
local notation "Dₗ" => AffineWeil.unitBaseChange K L D
local notation "Hₗ" => AffineWeil.unitBaseChange K L H
local notation "W" => weilGroup K L H
local notation "res" => AffineWeil.restrictScalars K L

private theorem affineSource_hom_ext {k : Type u} [Field k]
    {X Y : GroupScheme (Spec (CommRingCat.of k))} [IsAffine X.X.left]
    {f g : X ⟶ Y}
    (h : ∀ (A : CommAlgCat.{u} (CommRingCat.of k)) (p : X.affinePoints A),
      p ≫ f.hom.hom = p ≫ g.hom.hom) : f = g := by
  apply Grp.hom_ext
  obtain ⟨⟨B⟩, ⟨e⟩⟩ := (essImage_algSpec (G := X.X)).mpr inferInstance
  exact (cancel_epi e.hom).mp (h B e.hom)

private abbrev restrictPointEquiv (X : GroupScheme (Spec (CommRingCat.of K)))
    (A : CommAlgCat.{u} (CommRingCat.of L)) :
    ((GroupScheme.baseChange b).obj X).affinePoints A ≃* X.affinePoints ((res).obj A) :=
  letI : Algebra K A := Algebra.compHom A (algebraMap K L)
  letI : IsScalarTower K L A := IsScalarTower.of_algebraMap_eq' rfl
  (affinePointsBaseChangeMulEquiv K L A X).symm

omit [FiniteDimensional K L] [IsAffine D.X.left] in
private theorem restrictPointEquiv_naturality
    {A B : CommAlgCat.{u} (CommRingCat.of L)} (a : A ⟶ B) (p : (Dₗ).affinePoints A) :
    restrictPointEquiv K L D B ((Dₗ).affinePointMap a p) =
      D.affinePointMap ((res).map a) (restrictPointEquiv K L D A p) := by
  let : Algebra K A := Algebra.compHom A (algebraMap K L)
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  let : IsScalarTower K L A := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
  let e := affinePointsBaseChangeMulEquiv K L B D
  apply e.injective
  have h := affinePointsBaseChangeMulEquiv_naturality K L A B D a.hom
    (restrictPointEquiv K L D A p)
  have h' : (Dₗ).affinePointMap a p =
      e (D.affinePointMap ((res).map a) (restrictPointEquiv K L D A p)) := by
    change (Dₗ).affinePointMap a ((restrictPointEquiv K L D A).symm
      (restrictPointEquiv K L D A p)) = _ at h
    rwa [MulEquiv.symm_apply_apply] at h
  exact ((restrictPointEquiv K L D B).symm_apply_apply ((Dₗ).affinePointMap a p)).trans h'

private def upperPointHom (f : D ⟶ W) (A : CommAlgCat.{u} (CommRingCat.of L)) :
    (Dₗ).affinePoints A →* (Hₗ).affinePoints A :=
  ((Hₗ).affinePointMap (AffineWeil.multiplication K A)).comp
    ((AffineWeil.pointsEquiv K L Hₗ ((res).obj A)).toMonoidHom.comp
      ((D.affinePointsTarget f ((res).obj A)).comp (restrictPointEquiv K L D A).toMonoidHom))

omit [IsAffine D.X.left] in
private theorem upperPointHom_naturality (f : D ⟶ W)
    {A B : CommAlgCat.{u} (CommRingCat.of L)} (a : A ⟶ B) (p : (Dₗ).affinePoints A) :
    upperPointHom K L f B ((Dₗ).affinePointMap a p) =
      (Hₗ).affinePointMap a (upperPointHom K L f A p) := by
  change (Hₗ).affinePointMap (AffineWeil.multiplication K B)
      (AffineWeil.pointsEquiv K L Hₗ ((res).obj B)
        (D.affinePointsTarget f ((res).obj B)
          (restrictPointEquiv K L D B ((Dₗ).affinePointMap a p)))) =
    (Hₗ).affinePointMap a ((Hₗ).affinePointMap (AffineWeil.multiplication K A)
      (AffineWeil.pointsEquiv K L Hₗ ((res).obj A)
        (D.affinePointsTarget f ((res).obj A) (restrictPointEquiv K L D A p))))
  rw [restrictPointEquiv_naturality K L a p]
  have h := D.affinePointsTarget_naturality f ((res).map a)
  have hp := DFunLike.congr_fun h (restrictPointEquiv K L D A p)
  simp only [MonoidHom.comp_apply] at hp
  rw [← hp]
  erw [AffineWeil.pointsEquiv_naturality]
  let z := AffineWeil.pointsEquiv K L Hₗ ((res).obj A)
    (D.affinePointsTarget f ((res).obj A) (restrictPointEquiv K L D A p))
  change (Hₗ).affinePointMap (AffineWeil.multiplication K B)
    ((Hₗ).affinePointMap ((AffineWeil.tensorFunctor K L).map ((res).map a)) z) =
    (Hₗ).affinePointMap a ((Hₗ).affinePointMap (AffineWeil.multiplication K A) z)
  simp only [← MonoidHom.comp_apply, ← affinePointMap_comp]
  rw [AffineWeil.multiplication_naturality]

private def upperPointTrans (f : D ⟶ W) : (Dₗ).affinePointFunctor ⟶ (Hₗ).affinePointFunctor where
  app A := GrpCat.ofHom (upperPointHom K L f A)
  naturality A B a := by
    ext p
    exact upperPointHom_naturality K L f a p

private def upperHom (f : D ⟶ W) : Dₗ ⟶ Hₗ :=
  (AffineCoordinates.groupSchemeIso Dₗ).inv ≫
    homOfNat Hₗ (AffineCoordinates.corepresentation Dₗ) (by
      let e := AffineCoordinates.groupSchemeIso Dₗ
      let β := natToPoints (AffineCoordinates.corepresentation Dₗ) e.hom
      exact β ≫ upperPointTrans K L f)

private theorem upperHom_affinePoints (f : D ⟶ W)
    (A : CommAlgCat.{u} (CommRingCat.of L)) (p : (Dₗ).affinePoints A) :
    p ≫ (upperHom K L f).hom.hom = upperPointHom K L f A p := by
  rw [upperHom, Grp.comp_hom_hom, ← Category.assoc, homOfNat_affinePoints, NatTrans.comp_app]
  change upperPointHom K L f A
    ((natToPoints (AffineCoordinates.corepresentation Dₗ)
      (AffineCoordinates.groupSchemeIso Dₗ).hom).app A _) = _
  rw [natToPoints_app, MulEquiv.symm_apply_apply, Category.assoc, ← Grp.comp_hom_hom,
    Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

private theorem upperHom_central [Algebra.IsSeparable K L] {f : D ⟶ W} (hf : IsCentral f) :
    IsCentral (upperHom K L f) := by
  apply IsCentral.comp
  apply isCentral_homOfNat
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  intro A p y
  obtain ⟨y', rfl⟩ := AffineWeil.exists_affinePointMap_multiplication_eq K Hₗ A y
  let p' := restrictPointEquiv K L D A
    ((natToPoints (AffineCoordinates.corepresentation Dₗ)
      (AffineCoordinates.groupSchemeIso Dₗ).hom).app A p)
  let e := AffineWeil.pointsEquiv K L Hₗ ((res).obj A)
  obtain ⟨z, rfl⟩ := e.surjective y'
  change Commute ((Hₗ).affinePointMap (AffineWeil.multiplication K A)
    (e (p' ≫ f.hom.hom))) ((Hₗ).affinePointMap (AffineWeil.multiplication K A) (e z))
  exact ((commute_of_mem_center (hf _ p') z).map e.toMonoidHom).map
    ((Hₗ).affinePointMap (AffineWeil.multiplication K A))

private theorem upperHom_injective : Function.Injective
    (upperHom K L : (D ⟶ W) → (Dₗ ⟶ Hₗ)) := by
  intro f g he
  apply affineSource_hom_ext
  intro A p
  let B := (AffineWeil.tensorFunctor K L).obj A
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  let a : A ⟶ (res).obj B := CommAlgCat.ofHom
    { (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A).toRingHom with
      commutes' := fun k => by
        change (1 : L) ⊗ₜ[K] algebraMap K A k = algebraMap L (L ⊗[K] A) (algebraMap K L k)
        rw [Algebra.TensorProduct.algebraMap_apply, ← Algebra.TensorProduct.algebraMap_apply']
        rfl }
  have ha : (AffineWeil.tensorFunctor K L).map a ≫ AffineWeil.multiplication K B = 𝟙 B := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    change (AffineWeil.multiplication K B).hom (((AffineWeil.tensorFunctor K L).map a).hom z) = z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
        rw [AffineWeil.multiplication_tensorMap_tmul]
        change (x ⊗ₜ[K] (1 : A)) * ((1 : L) ⊗ₜ[K] y) = x ⊗ₜ[K] y
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => simp only [map_add, hx, hy]
  let q := (restrictPointEquiv K L D B).symm (D.affinePointMap a p)
  let e : (W).affinePoints ((res).obj B) ≃*
      (Hₗ).affinePoints ((AffineWeil.tensorFunctor K L).obj ((res).obj B)) :=
    AffineWeil.pointsEquiv K L Hₗ ((res).obj B)
  have h (j : D ⟶ W) : q ≫ (upperHom K L j).hom.hom =
      AffineWeil.pointsEquiv K L Hₗ A (p ≫ j.hom.hom) := by
    rw [upperHom_affinePoints]
    change (Hₗ).affinePointMap (AffineWeil.multiplication K B)
      (e (D.affinePointsTarget j ((res).obj B) (restrictPointEquiv K L D B q))) = _
    have hq := (restrictPointEquiv K L D B).apply_symm_apply (D.affinePointMap a p)
    have hp := DFunLike.congr_fun (D.affinePointsTarget_naturality j a) p
    change (W).affinePointMap a (D.affinePointsTarget j A p) =
      D.affinePointsTarget j ((res).obj B) (D.affinePointMap a p) at hp
    rw [hq, ← hp]
    have ht := AffineWeil.pointsEquiv_naturality K L Hₗ a.hom (D.affinePointsTarget j A p)
    let z := AffineWeil.pointsEquiv K L Hₗ A (D.affinePointsTarget j A p)
    change e ((W).affinePointMap a (D.affinePointsTarget j A p)) =
      (Hₗ).affinePointMap ((AffineWeil.tensorFunctor K L).map a) z at ht
    rw [ht, ← MonoidHom.comp_apply, ← affinePointMap_comp, ha, affinePointMap_id]
    rfl
  apply (AffineWeil.pointsEquiv K L Hₗ A).injective
  rw [← h f, ← h g, he]

private theorem upperHom_comp_unit (f : D ⟶ H) :
    upperHom K L (f ≫ AffineWeil.unit K L H) = (GroupScheme.baseChange b).map f := by
  apply affineSource_hom_ext
  intro A p
  let : Algebra K A := Algebra.compHom A (algebraMap K L)
  let : IsScalarTower K L A := IsScalarTower.of_algebraMap_eq' rfl
  rw [upperHom_affinePoints]
  let p₀ := restrictPointEquiv K L D A p
  change (Hₗ).affinePointMap (AffineWeil.multiplication K A)
    (AffineWeil.pointsEquiv K L Hₗ ((res).obj A)
      ((p₀ ≫ f.hom.hom) ≫ (AffineWeil.unit K L H).hom.hom)) = _
  rw [← affinePointsTarget_apply, AffineWeil.unit_affinePoints]
  change (Hₗ).affinePointMap (AffineWeil.multiplication K A)
    (affinePointsBaseChangeMulEquiv K L (L ⊗[K] A) H
      (H.affinePointMap (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
        (p₀ ≫ f.hom.hom))) = _
  erw [affinePointsBaseChangeMulEquiv_naturality K L (L ⊗[K] A) A H
    (AffineWeil.multiplication K A).hom]
  let a : (res).obj A ⟶ CommAlgCat.of K (L ⊗[K] A) := CommAlgCat.ofHom
    (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A)
  let m : CommAlgCat.of K (L ⊗[K] A) ⟶ (res).obj A := CommAlgCat.ofHom
    ((show L ⊗[K] A →ₐ[L] A from (AffineWeil.multiplication K A).hom).restrictScalars K)
  have ha : a ≫ m = 𝟙 _ := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change (AffineWeil.multiplication K A).hom (1 ⊗ₜ[K] x) = x
    simpa only [map_one, one_mul] using
      AffineWeil.multiplication_tmul K A (1 : L) (show A from x)
  change affinePointsBaseChangeMulEquiv K L A H
    (H.affinePointMap m (H.affinePointMap a (p₀ ≫ f.hom.hom))) = _
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp, ha, affinePointMap_id,
    MonoidHom.id_apply, affinePointsBaseChangeMulEquiv_comp]
  exact congrArg (fun q => q ≫ ((GroupScheme.baseChange b).map f).hom.hom)
    ((restrictPointEquiv K L D A).symm_apply_apply p)

private theorem comp_unit_central {f : D ⟶ H} (hf : IsCentral f) :
    IsCentral (f ≫ AffineWeil.unit K L H) := by
  let D₀ := AffineCoordinates.groupSchemeIso D
  suffices IsCentral (D₀.hom ≫ f ≫ AffineWeil.unit K L H) by
    have h := this.comp D₀.inv
    rwa [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
  rw [← groupSchemeMap_natOfHom (AffineCoordinates.corepresentation D)
    (AffineWeil.corepresentableBy K L Hₗ) (D₀.hom ≫ f ≫ AffineWeil.unit K L H)]
  apply isCentral_groupSchemeMap
  intro A x y
  let p : D.affinePoints A :=
    (Corepresented.affinePointsEquiv _ (AffineCoordinates.corepresentation D) A).symm x ≫
      D₀.hom.hom.hom
  change Commute (AffineWeil.pointsEquiv K L Hₗ A
    (H.affinePointsTarget (AffineWeil.unit K L H) A (D.affinePointsTarget f A p))) y
  rw [AffineWeil.unit_affinePoints]
  let e := affinePointsBaseChangeMulEquiv K L (L ⊗[K] A) H
  obtain ⟨z, rfl⟩ := e.surjective y
  change Commute (e (H.affinePointMap (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
    (D.affinePointsTarget f A p))) (e z)
  let a : A ⟶ CommAlgCat.of K (L ⊗[K] A) := CommAlgCat.ofHom
    (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A)
  have h := DFunLike.congr_fun (D.affinePointsTarget_naturality f a) p
  change Commute (e ((H.affinePointMap a).comp (D.affinePointsTarget f A) p)) (e z)
  rw [h]
  exact (commute_of_mem_center (hf _ (D.affinePointMap a p)) z).map e.toMonoidHom

private theorem unit_comp_galois (σ : L ≃ₐ[K] L) :
    AffineWeil.unit K L H ≫ (unitGaloisAut K L H σ).asIso.hom = AffineWeil.unit K L H := by
  apply affineSource_hom_ext
  intro A p
  apply (AffineWeil.unitGroundPointsEquiv K L H A).injective
  change AffineWeil.unitGroundPointsEquiv K L H A
    ((W).affinePointsTarget (AffineWeil.unitGaloisAction K L H σ) A
      (H.affinePointsTarget (AffineWeil.unit K L H) A p)) =
    AffineWeil.unitGroundPointsEquiv K L H A (H.affinePointsTarget (AffineWeil.unit K L H) A p)
  rw [AffineWeil.unitGaloisAction_groundPoints, AffineWeil.unitGroundPointsEquiv_unit,
    TensorGaloisPoint.conjugate_extend]

end AffineAdjunction

private theorem closedSubgroup_mono {S : Scheme.{u}} {D H : GroupScheme S}
    {i : D ⟶ H} (hi : IsClosedSubgroup i) : Mono i :=
  (Grp.forget _).mono_of_mono_map (f := i) hi.mono_overHom

local instance glAffine (k : Type u) [Field k] (n : ℕ) :
    IsAffine (GeneralLinear.groupScheme (Fin n) (CommRingCat.of k)).X.left :=
  GeneralLinear.isAffine_groupScheme _ _

local instance glSmooth (k : Type u) [Field k] (n : ℕ) :
    Smooth (GeneralLinear.groupScheme (Fin n) (CommRingCat.of k)).X.hom :=
  GeneralLinear.smoothStatement _ _

section Scalar

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] (r : ℕ)

local notation "G" => GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "G'" => GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of L)
local notation "A₀" => Gm (Spec (CommRingCat.of K))
local notation "b" => Spec.algebraMap K L
local notation "s" => GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
local notation "s'" => GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of L)

/-- The ground-field scalar torus in the actual Weil restriction of `GL_{r+1}`. -/
def weilScalarTorus : (A₀).toGrp ⟶ weilGroup K L G := s ≫ AffineWeil.unit K L G

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] in
private theorem baseChange_scalarTorus :
    (GroupScheme.baseChange b).map s ≫ (GeneralLinear.baseChangeIso (Fin (r + 1)) b).hom =
      (Gm.baseChangeIso b).hom ≫ s' := by
  apply (cancel_epi (Gm.baseChangeIso b).inv).mp
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  change Dynamic.baseChangeCocharacter b s ≫
    (GeneralLinear.baseChangeIso (Fin (r + 1)) b).hom = s'
  rw [GeneralLinear.scalarTorus_eq_diagonalCocharacter,
    GeneralLinear.baseChangeCocharacter_diagonalCocharacter,
    GeneralLinear.scalarTorus_eq_diagonalCocharacter]

private theorem weilScalarTorus_isClosed : IsClosedSubgroup (weilScalarTorus K L r) :=
  (GeneralLinear.isClosedSubgroup_scalarTorus _ _).comp
    (AffineWeil.isClosedImmersion_unit_of_field K L G)

private theorem weilScalarTorus_isCentral : IsCentral (weilScalarTorus K L r) := by
  have h := isSplitTorus_gm (S := Spec (CommRingCat.of K))
  let : IsAffineHom (A₀).X.hom := h.isAffineHom
  let : IsAffine (A₀).X.left := isAffine_of_isAffineHom (A₀).X.hom
  exact comp_unit_central K L GeneralLinear.isCentral_scalarTorus

private theorem weilScalarTorus_factors {D : CommGroupScheme (Spec (CommRingCat.of K))}
    (hD : IsSplitTorus D.toGrp) (j : D.toGrp ⟶ weilGroup K L G) (hj : IsCentral j) :
    ∃ f : D.toGrp ⟶ (A₀).toGrp, f ≫ weilScalarTorus K L r = j := by
  let : IsAffineHom D.X.hom := hD.isAffineHom
  let : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  let e := GeneralLinear.baseChangeIso (Fin (r + 1)) b
  let j' := upperHom K L j ≫ e.hom
  have hc : IsCentral j' := (upperHom_central K L hj).comp_iso e
  obtain ⟨f', hf'⟩ := (GeneralLinear.scalarTorus_isSplitComponent (n := Fin (r + 1)) L)
    |>.exists_comp_eq_of_isCentral (finiteType_coordinateAlgebra G') j' (hD.baseChange b) hc
  let B := (CommGroupScheme.baseChange b).obj D
  let χ : characterLattice B := Additive.ofMul f'
  obtain ⟨f, hf⟩ := (hD.characterLattice_baseChange_bijective b D).surjective χ
  have hf₀ :
      (GroupScheme.baseChange b).map (CommGroupScheme.groupHom f) ≫ (Gm.baseChangeIso b).hom = f' :=
    congrArg CommGroupScheme.groupHom hf
  refine ⟨CommGroupScheme.groupHom f, upperHom_injective K L ?_⟩
  apply (cancel_mono e.hom).mp
  change upperHom K L (CommGroupScheme.groupHom f ≫ s ≫ AffineWeil.unit K L G) ≫ e.hom = j'
  rw [← Category.assoc, upperHom_comp_unit, Functor.map_comp, Category.assoc,
    baseChange_scalarTorus, ← Category.assoc, hf₀, hf']

private theorem weilScalarTorus_isSplitComponent : IsSplitComponent (weilScalarTorus K L r) := by
  refine ⟨⟨⟨isSplitTorus_gm, weilScalarTorus_isClosed K L r⟩, weilScalarTorus_isCentral K L r⟩, ?_⟩
  intro D j hj f hf
  obtain ⟨p, hp⟩ := weilScalarTorus_factors K L r hj.1.1 j hj.2
  let : Mono (weilScalarTorus K L r) := closedSubgroup_mono (weilScalarTorus_isClosed K L r)
  let : Mono j := closedSubgroup_mono hj.1.2
  have hfp : f ≫ p = 𝟙 _ := (cancel_mono (weilScalarTorus K L r)).mp (by
    rw [Category.assoc, hp, hf, Category.id_comp])
  have hpf : p ≫ f = 𝟙 _ := (cancel_mono j).mp (by
    rw [Category.assoc, hf, hp, Category.id_comp])
  exact ⟨⟨p, hfp, hpf⟩⟩

end Scalar

/-- The scalar torus of the Weil restriction is a split component, detects rational
characters with finite-index restriction, and is fixed by coefficient conjugation. -/
def WeilScalarSplitComponentStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (r : ℕ),
    let G := GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
    let _ : IsAffine G.X.left := glAffine K (r + 1)
    let _ : Smooth G.X.hom := glSmooth K (r + 1)
    let i := weilScalarTorus K L r
    IsConnectedReductive (weilGroup K L G) ∧ IsSplitComponent i ∧
      Function.Injective (characterRestrict i) ∧ (characterRestrict i).range.FiniteIndex ∧
      ∀ σ : L ≃ₐ[K] L, i ≫ (unitGaloisAut K L G σ).asIso.hom = i

/-- A central split torus transfers by the Weil counit to a scalar morphism over the
upper field. Its scalar character descends, and the Weil unit recovers the original map. -/
theorem weilScalarSplitComponent : WeilScalarSplitComponentStatement.{u} := by
  intro K L _ _ _ _ _ r G _ _ i
  have hG : IsConnectedReductive G := isConnectedReductive_generalLinear K (Fin (r + 1))
  have hG' := connectedReductiveFieldExtensionStatement K L G hG
  have hW : IsConnectedReductive (weilGroup K L G) :=
    AffineWeil.isConnectedReductive_restriction K L (AffineWeil.unitBaseChange K L G) hG'
  have hi : IsSplitComponent i := weilScalarTorus_isSplitComponent K L r
  refine ⟨hW, hi, characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hW hi, IsSplitComponent.finiteIndex_range_characterRestrict hW hi, ?_⟩
  intro σ
  change (GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K) ≫ AffineWeil.unit K L G) ≫
    (unitGaloisAut K L G σ).asIso.hom = _
  rw [Category.assoc, unit_comp_galois]
  rfl

end Langlands.TraceFormula
