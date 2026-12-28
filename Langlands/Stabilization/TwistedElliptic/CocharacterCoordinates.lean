import Langlands.GroupScheme.CocharacterAffineTransport
import Langlands.GroupScheme.Torus.PointsTensorGalois
import Langlands.GroupScheme.Torus.WeilCocharacterTransfer
import Langlands.GroupScheme.Torus.CocharacterFieldValue

/-! # Cocharacter coordinates over semilinear algebras -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Coordinates

open GroupScheme GroupScheme.TorusPointsTensorGalois

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (A : Type u) [CommRing A] [Algebra F A] [Algebra E A] [IsScalarTower F E A]

/-- Cocharacters evaluated over an arbitrary algebra over a splitting field. -/
def evalEquiv (hs : IsSplitTorus (baseChanged F E T).toGrp) :
    Additive Aˣ ⊗[ULift.{u} ℤ] cocharacterLattice (baseChanged F E T) ≃ₗ[ULift.{u} ℤ]
      Additive (Lie.AffinePoints T.toGrp A) :=
  (TensorProduct.congr
    ((Gm.algebraPointsEquiv (R := CommRingCat.of E) A).symm.toAdditive.toIntLinearEquiv.restrictScalars
      (ULift.{u} ℤ)) (LinearEquiv.refl _ _)).trans
    ((TorusPointsTensor.tensorPointEquiv E (baseChanged F E T) hs
      ((algSpec (CommRingCat.of E)).obj (op (CommAlgCat.of E A)))).trans
      ((Lie.affineBaseChangeEquiv F E T.toGrp A).toAdditive.toIntLinearEquiv.restrictScalars
        (ULift.{u} ℤ)))

theorem evalEquiv_tmul (hs : IsSplitTorus (baseChanged F E T).toGrp) (u : Aˣ)
    (ν : cocharacterLattice (baseChanged F E T)) :
    evalEquiv F E T A hs (Additive.ofMul u ⊗ₜ[ULift.{u} ℤ] ν) =
      Additive.ofMul (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) A u) := rfl

theorem cocharacterValue_add (hs : IsSplitTorus (baseChanged F E T).toGrp) (u : Aˣ)
    (ν ν₂ : cocharacterLattice (baseChanged F E T)) :
    WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom (ν + ν₂)) A u =
      WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) A u *
      WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν₂) A u := by
  apply Additive.ofMul.injective
  rw [ofMul_mul, ← evalEquiv_tmul F E T A hs, ← evalEquiv_tmul F E T A hs,
      ← evalEquiv_tmul F E T A hs, TensorProduct.tmul_add, map_add]

private theorem eval_left (ν : (Gm (Spec (CommRingCat.of E))).toGrp ⟶
      (Over.pullback (algebraBaseMap F E)).mapGrp.obj T.toGrp) (u : Aˣ) :
    (WeilGm.cocharacterValue F E T ν A u).left =
      (((Gm.affinePointsEquiv (Spec.map (CommRingCat.ofHom (algebraMap E A)))).symm u).left ≫
        ν.hom.hom.left) ≫ pullback.fst T.X.hom (algebraBaseMap F E) :=
  Lie.affineBaseChangeEquiv_left F E T.toGrp A
    ((Gm.algebraPointsEquiv (R := CommRingCat.of E) A).symm u ≫ ν.hom.hom)

set_option maxHeartbeats 100000 in
private theorem transport_comp {S K : Scheme.{u}} (b : S ⟶ K) (a : S ⟶ S) (ha : a ≫ b = b)
    (G : GroupScheme K) (χ : (Gm S).toGrp ⟶ (Over.pullback b).mapGrp.obj G)
    (X Y : Over S) (h : (Over.map a).obj Y ⟶ X) (x : X ⟶ (Gm S).X) (y : Y ⟶ (Gm S).X)
    (hu : h ≫ x = (Gm.pointsEquiv _ ((Over.map a).obj Y)).symm (Gm.pointsEquiv _ Y y)) :
    h.left ≫ ((x.left ≫ χ.hom.hom.left) ≫ pullback.fst G.X.hom b) =
    (y.left ≫ (transportCocharacter b a ha G χ).hom.hom.left) ≫ pullback.fst G.X.hom b := by
  rw [transportCocharacter_points_left, ← hu, Over.comp_left]
  simp only [Category.assoc]

set_option maxHeartbeats 100000 in
private theorem transport_left {S K : Scheme.{u}} (b : S ⟶ K) (a : S ⟶ S) (ha : a ≫ b = b)
    (G : GroupScheme K) (χ : (Gm S).toGrp ⟶ (Over.pullback b).mapGrp.obj G)
    {R R' : CommRingCat.{u}} (φ : R ⟶ R') (p : Spec R ⟶ S) (q : Spec R' ⟶ S)
    (hp : Spec.map φ ≫ p = q ≫ a) (u : Rˣ) :
    Spec.map φ ≫ ((((Gm.affinePointsEquiv p).symm u).left ≫ χ.hom.hom.left) ≫
      pullback.fst G.X.hom b) =
    (((Gm.affinePointsEquiv q).symm (Units.map φ.hom.toMonoidHom u)).left ≫
      (transportCocharacter b a ha G χ).hom.hom.left) ≫ pullback.fst G.X.hom b := by
  let h : Over.mk (q ≫ a) ⟶ Over.mk p := Over.homMk (Spec.map φ) hp
  have hxy : h ≫ (Gm.affinePointsEquiv p).symm u =
      (Gm.affinePointsEquiv (q ≫ a)).symm (Units.map φ.hom.toMonoidHom u) := by
    apply (Gm.affinePointsEquiv (q ≫ a)).injective
    rw [Gm.affinePointsEquiv_naturality_of_left φ h rfl, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
  exact transport_comp b a ha G χ (Over.mk p) (Over.mk q) h
    ((Gm.affinePointsEquiv p).symm u) ((Gm.affinePointsEquiv q).symm (Units.map φ.hom.toMonoidHom u))
    (hxy.trans (Gm.affinePointsEquiv_change_structure q (q ≫ a) (Units.map φ.hom.toMonoidHom u)).symm)

variable {A} {B : Type u} [CommRing B] [Algebra F B] [Algebra E B] [IsScalarTower F E B]

private theorem spec_square {R R' C : CommRingCat.{u}} (r : C ⟶ R) (s : C ⟶ R')
    (σ : C ⟶ C) (f : R ⟶ R') (hf : ∀ x, f (r x) = s (σ x)) :
    Spec.map f ≫ Spec.map r = Spec.map s ≫ Spec.map σ := by
  have he : r ≫ f = σ ≫ s := CommRingCat.hom_ext (RingHom.ext hf)
  rw [← Spec.map_comp, ← Spec.map_comp, he]

private theorem apply_left (f : A →ₐ[F] B) (x : Lie.AffinePoints T.toGrp A) :
    (Lie.affineMap T.toGrp f x).left = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ x.left := rfl

private theorem on_hom (σ : Gal(E/F)) (f : A →ₐ[F] B)
    (hf : ∀ x, f (algebraMap E A x) = algebraMap E B (σ x))
    (ν : (Gm (Spec (CommRingCat.of E))).toGrp ⟶
      (Over.pullback (algebraBaseMap F E)).mapGrp.obj T.toGrp) (u : Aˣ) :
    Lie.affineMap T.toGrp f (WeilGm.cocharacterValue F E T ν A u) =
      WeilGm.cocharacterValue F E T (transportCocharacter (algebraBaseMap F E) (galoisBaseMap F E σ)
        (galoisBaseMap_over F E σ) T.toGrp ν) B (Units.map f.toMonoidHom u) := by
  let φ := CommRingCat.ofHom f.toRingHom
  let p := CommRingCat.ofHom (algebraMap E A)
  let q := CommRingCat.ofHom (algebraMap E B)
  have hp := spec_square p q (CommRingCat.ofHom σ.toRingHom) φ hf
  have he := transport_left (algebraBaseMap F E) (galoisBaseMap F E σ) (galoisBaseMap_over F E σ)
    T.toGrp ν φ (Spec.map p) (Spec.map q) hp u
  apply Over.OverMorphism.ext
  exact (apply_left F T f _).trans ((congrArg (fun z => Spec.map φ ≫ z)
    (eval_left F E T A ν u)).trans (he.trans (eval_left F E T B
      (transportCocharacter (algebraBaseMap F E) (galoisBaseMap F E σ)
        (galoisBaseMap_over F E σ) T.toGrp ν) (Units.map f.toMonoidHom u)).symm))

private theorem semilinear_hom (σ : Gal(E/F)) (f : A →ₐ[F] B)
    (hf : ∀ x, f (algebraMap E A x) = algebraMap E B (σ x))
    (ν ν' : (Gm (Spec (CommRingCat.of E))).toGrp ⟶
      (Over.pullback (algebraBaseMap F E)).mapGrp.obj T.toGrp)
    (hν : ν' = transportCocharacter (algebraBaseMap F E) (galoisBaseMap F E σ)
        (galoisBaseMap_over F E σ) T.toGrp ν) (u : Aˣ) :
    Lie.affineMap T.toGrp f (WeilGm.cocharacterValue F E T ν A u) =
      WeilGm.cocharacterValue F E T ν' B (Units.map f.toMonoidHom u) := by
  subst ν'
  exact on_hom F E T σ f hf ν u

/-- Semilinearity with the transported lattice element specified separately. -/
theorem cocharacterValue_semilinear_of_eq (σ : Gal(E/F)) (f : A →ₐ[F] B)
    (hf : ∀ x, f (algebraMap E A x) = algebraMap E B (σ x))
    (ν ν' : cocharacterLattice (baseChanged F E T))
    (he : cocharacterLattice.galoisRepresentation F E T σ ν = ν') (u : Aˣ) :
    Lie.affineMap T.toGrp f (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) A u) =
      WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν') B (Units.map f.toMonoidHom u) := by
  exact semilinear_hom F E T σ f hf (CommGroupScheme.groupHom ν) (CommGroupScheme.groupHom ν')
    ((congrArg CommGroupScheme.groupHom (he.symm.trans
      (cocharacterLattice.galoisRepresentation_apply F E T σ ν))).trans
      (cocharacterLattice.groupHom_transport _ _ _ _ _)) u

set_option maxHeartbeats 240000 in
/-- Evaluation commutes with a change of coefficients which acts by `σ` on the splitting field. -/
theorem cocharacterValue_semilinear (σ : Gal(E/F)) (f : A →ₐ[F] B)
    (hf : ∀ x, f (algebraMap E A x) = algebraMap E B (σ x))
    (ν : cocharacterLattice (baseChanged F E T)) (u : Aˣ) :
    Lie.affineMap T.toGrp f (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) A u) =
      WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom
        (cocharacterLattice.galoisRepresentation F E T σ ν)) B (Units.map f.toMonoidHom u) := by
  exact semilinear_hom F E T σ f hf (CommGroupScheme.groupHom ν)
    (CommGroupScheme.groupHom (cocharacterLattice.galoisRepresentation F E T σ ν))
    ((congrArg CommGroupScheme.groupHom (cocharacterLattice.galoisRepresentation_apply F E T σ ν)).trans
      (cocharacterLattice.groupHom_transport _ _ _ _ _)) u

section Tower

open StarActionFiniteStage cocharacterLattice

variable (M : Type u) [Field M] [Algebra F M] [Algebra E M] [IsScalarTower F E M]
  (C : Type u) [CommRing C] [Algebra F C] [Algebra E C] [Algebra M C]
  [IsScalarTower F E C] [IsScalarTower F M C] [IsScalarTower E M C]

private theorem tower_inv_fst {S V W : Scheme.{u}} (b' : V ⟶ S) (j' : W ⟶ V)
    (G : GroupScheme S) (c' : W ⟶ S) (hc' : j' ≫ b' = c') :
    (groupTowerIsoOf b' j' c' hc' G).inv.hom.hom.left ≫ pullback.fst G.X.hom c' =
      pullback.fst (pullback.snd G.X.hom b') j' ≫ pullback.fst G.X.hom b' := by
  subst c'
  rw [groupTowerIsoOf, eqToIso_refl, Iso.refl_trans]
  exact GroupScheme.baseChangeCompIso_inv_fst b' j' G

private theorem groupHom_congr_symm
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap E M)).obj
      (baseChanged F E T))) :
    CommGroupScheme.groupHom (cocharacterLattice.congr (towerIsoOf (algebraBaseMap F E)
        (algebraBaseMap E M) T (algebraBaseMap F M)
        (Lie.algebraBaseMap_tower (k := F) (K := E) (L := M))).symm ν) =
      CommGroupScheme.groupHom ν ≫ (groupTowerIsoOf (algebraBaseMap F E) (algebraBaseMap E M)
        (algebraBaseMap F M) (Lie.algebraBaseMap_tower (k := F) (K := E) (L := M)) T.toGrp).inv := by
  change CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom (towerIsoOf (algebraBaseMap F E)
    (algebraBaseMap E M) T (algebraBaseMap F M)
    (Lie.algebraBaseMap_tower (k := F) (K := E) (L := M))).inv = _
  rw [groupHom_towerIsoOf_inv]

private theorem value_towerIso
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap E M)).obj
      (baseChanged F E T))) (a : Cˣ) :
    WeilGm.cocharacterValue F M T (CommGroupScheme.groupHom (cocharacterLattice.congr
        (towerIsoOf (algebraBaseMap F E) (algebraBaseMap E M) T (algebraBaseMap F M)
          (Lie.algebraBaseMap_tower (k := F) (K := E) (L := M))).symm ν)) C a =
      Lie.affineBaseChangeEquiv F E T.toGrp C
        (WeilGm.cocharacterValue E M (baseChanged F E T) (CommGroupScheme.groupHom ν) C a) := by
  apply Over.OverMorphism.ext
  rw [eval_left F M T C, Lie.affineBaseChangeEquiv_left, eval_left E M (baseChanged F E T) C,
    groupHom_congr_symm, Grp.comp_hom_hom, Over.comp_left]
  simp only [Category.assoc, tower_inv_fst]
  rfl

private theorem value_apply (ν : (Gm (Spec (CommRingCat.of E))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap F E)).obj T.toGrp) (a : Cˣ) :
    WeilGm.cocharacterValue F E T ν C a = Lie.affineBaseChangeEquiv F E T.toGrp C
      ((Gm.algebraPointsEquiv (R := CommRingCat.of E) C).symm a ≫ ν.hom.hom) := rfl

omit [Algebra F M] [IsScalarTower F E M] [Algebra F C] [IsScalarTower F E C]
  [IsScalarTower F M C] in
private theorem value_baseChange (ν : cocharacterLattice (baseChanged F E T)) (a : Cˣ) :
    WeilGm.cocharacterValue E M (baseChanged F E T) (CommGroupScheme.groupHom
      (cocharacterLattice.baseChange (algebraBaseMap E M) (baseChanged F E T) ν)) C a =
      (Gm.algebraPointsEquiv (R := CommRingCat.of E) C).symm a ≫
        (CommGroupScheme.groupHom ν).hom.hom := by
  let P := (algSpec (CommRingCat.of M)).obj (op (CommAlgCat.of M C))
  let Q := (algSpec (CommRingCat.of E)).obj (op (CommAlgCat.of E C))
  let x := (Gm.algebraPointsEquiv (R := CommRingCat.of M) C).symm a
  let y := (Gm.algebraPointsEquiv (R := CommRingCat.of E) C).symm a
  let t := (Lie.affineBaseTestIso E M C).inv
  have hx : t ≫ (Gm.pointsEquiv _ ((Over.map (algebraBaseMap E M)).obj P)).symm
      (Gm.pointsEquiv _ P x) = y := by
    apply (Gm.pointsEquiv (Spec (CommRingCat.of E)) Q).injective
    rw [Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply]
    apply Units.ext
    apply (Scheme.ΓSpecIso (CommRingCat.of C)).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of C)).hom
       (Units.map t.left.appTop.hom.toMonoidHom (Gm.pointsEquiv _ P x)).val = _
    have ht : t.left = 𝟙 (Spec (CommRingCat.of C)) := rfl
    rw [ht, Scheme.Hom.id_appTop]
    change (Gm.algebraPointsEquiv (R := CommRingCat.of M) C x : C) =
      (Gm.algebraPointsEquiv (R := CommRingCat.of E) C y : C)
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  change t ≫ GroupScheme.baseChangePointsEquiv (algebraBaseMap E M) (baseChanged F E T).toGrp P
      (x ≫ (CommGroupScheme.groupHom (cocharacterLattice.baseChange (algebraBaseMap E M)
        (baseChanged F E T) ν)).hom.hom) =
    y ≫ (CommGroupScheme.groupHom ν).hom.hom
  rw [cocharacterLattice.baseChange_points, ← Category.assoc, hx]

private theorem step_extension (ν : cocharacterLattice (baseChanged F E T)) (a : Cˣ) :
    WeilGm.cocharacterValue F M T (CommGroupScheme.groupHom (towerExtension F E M T ν)) C a =
      WeilGm.cocharacterValue F M T (CommGroupScheme.groupHom (cocharacterLattice.congr
        (towerIsoOf (algebraBaseMap F E) (algebraBaseMap E M) T (algebraBaseMap F M)
          (Lie.algebraBaseMap_tower (k := F) (K := E) (L := M))).symm
        (cocharacterLattice.baseChange (algebraBaseMap E M) (baseChanged F E T) ν))) C a := by
  have hν : towerExtension F E M T ν = cocharacterLattice.congr (towerIsoOf (algebraBaseMap F E)
      (algebraBaseMap E M) T (algebraBaseMap F M)
      (Lie.algebraBaseMap_tower (k := F) (K := E) (L := M))).symm
      (cocharacterLattice.baseChange (algebraBaseMap E M) (baseChanged F E T) ν) := rfl
  exact congrArg (fun ψ : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F M)).obj T) =>
    WeilGm.cocharacterValue F M T (CommGroupScheme.groupHom ψ) C a) hν

omit [Algebra F M] [IsScalarTower F E M] [IsScalarTower F M C] in
private theorem step_base (ν : cocharacterLattice (baseChanged F E T)) (a : Cˣ) :
    Lie.affineBaseChangeEquiv F E T.toGrp C
        (WeilGm.cocharacterValue E M (baseChanged F E T) (CommGroupScheme.groupHom
          (cocharacterLattice.baseChange (algebraBaseMap E M) (baseChanged F E T) ν)) C a) =
      WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) C a :=
  (congrArg (fun p : Lie.AffinePoints (baseChanged F E T).toGrp C =>
    Lie.affineBaseChangeEquiv F E T.toGrp C p) (value_baseChange F E T M C ν a)).trans
      (value_apply F E T C (CommGroupScheme.groupHom ν) a).symm

/-- Evaluating a cocharacter over an algebra `C` over the top field `M` of a tower
`F ⊆ E ⊆ M` does not depend on whether the cocharacter is first extended to `M`. -/
theorem cocharacterValue_towerExtension (ν : cocharacterLattice (baseChanged F E T)) (a : Cˣ) :
    WeilGm.cocharacterValue F M T (CommGroupScheme.groupHom (towerExtension F E M T ν)) C a =
      WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) C a :=
  (step_extension F E T M C ν a).trans ((value_towerIso F E T M C
    (cocharacterLattice.baseChange (algebraBaseMap E M) (baseChanged F E T) ν) a).trans
      (step_base F E T M C ν a))

end Tower

end Langlands.Stabilization.TwistedElliptic.Coordinates
