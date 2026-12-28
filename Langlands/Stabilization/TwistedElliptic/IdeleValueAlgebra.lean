import Langlands.Stabilization.TwistedElliptic.GeometricCharacter
import Langlands.Stabilization.TwistedElliptic.CocharacterCoordinates
import Langlands.Global.HeckeNormPowerGaloisInvariance
import Langlands.ClassFieldTheory.Global.CohomologyTowerProof

/-! # Algebra of the idele value of a cocharacter -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Global GroupScheme Global.AdelicFunctoriality

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type u) [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

/-- The idele value of a cocharacter, as a homomorphism in the idele. -/
def ideleValueHom
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U)) :
    Ideles E →* Classes U :=
  (proj U).comp ((Lie.affineMap U.toGrp (Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) (AlgHom.id F (Adeles F)))).comp
    ((WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F)).comp
      (Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom)))

theorem ideleValueHom_apply
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b : Ideles E) : ideleValueHom U E x b = ideleValue U E x b := rfl

private theorem ideleValueHom_spelled
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b : Ideles E) :
    ideleValueHom U E x b = proj U (Lie.affineMap U.toGrp (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) (AlgHom.id F (Adeles F)))
      (WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F)
        (Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom b))) := by
  simp only [ideleValueHom, MonoidHom.comp_apply]

/-- The idele value written out as a composite. -/
private theorem ideleValue_spelled
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b : Ideles E) :
    ideleValue U E x b = proj U (Lie.affineMap U.toGrp (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) (AlgHom.id F (Adeles F)))
      (WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F)
        (Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom b))) :=
  (ideleValueHom_apply U E x b).symm.trans (ideleValueHom_spelled U E x b)

theorem ideleValue_mul
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b b' : Ideles E) :
    ideleValue U E x (b * b') = ideleValue U E x b * ideleValue U E x b' :=
  map_mul (ideleValueHom U E x) b b'

theorem ideleValue_one
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U)) :
    ideleValue U E x 1 = 1 :=
  map_one (ideleValueHom U E x)

/-- For a torus split by `E`, the idele value is additive in the cocharacter. -/
theorem ideleValue_add
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (x y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b : Ideles E) :
    ideleValue U E (x + y) b = ideleValue U E x b * ideleValue U E y b := by
  rw [← ideleValueHom_apply, ← ideleValueHom_apply, ← ideleValueHom_apply]
  simp only [ideleValueHom, MonoidHom.comp_apply]
  rw [Coordinates.cocharacterValue_add F E U (E ⊗[F] Adeles F) hs, map_mul, map_mul]

omit [NumberField E] in
private theorem extend_algebraMap :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F E (AlgebraicClosure F))
      (AlgHom.id F (Adeles F))).comp ((Algebra.ofId E (E ⊗[F] Adeles F)).restrictScalars F) =
      (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F] GeomAdeles F).comp
        (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) := by
  apply AlgHom.ext
  intro a
  change Algebra.TensorProduct.map (IsScalarTower.toAlgHom F E (AlgebraicClosure F))
      (AlgHom.id F (Adeles F)) (algebraMap E (E ⊗[F] Adeles F) a) =
    (IsScalarTower.toAlgHom F E (AlgebraicClosure F) a) ⊗ₜ[F] (1 : Adeles F)
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul]
  rfl

/-- Principal ideles have trivial idele value. -/
theorem ideleValue_principal
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (e : Eˣ) : ideleValue U E x (IdeleGroup.unitEmbedding (𝓞 E) E e) = 1 := by
  have hu : Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom
      (IdeleGroup.unitEmbedding (𝓞 E) E e) =
      Units.map (Algebra.ofId E (E ⊗[F] Adeles F)).toMonoidHom e := by
    apply Units.ext
    exact (numberFieldAdeleTensorEquiv F E).symm.commutes (e : E)
  rw [← ideleValueHom_apply]
  simp only [ideleValueHom, MonoidHom.comp_apply]
  rw [hu, WeilGm.cocharacterValue_naturality F E U (CommGroupScheme.groupHom x)
      (Algebra.ofId E (E ⊗[F] Adeles F)) e, ← Lie.affineMap_comp, extend_algebraMap,
    Lie.affineMap_comp]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩

/-- The idele value on idele classes. -/
def ideleClassValue
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U)) :
    IdeleClassGroup (𝓞 E) E →* Classes U :=
  QuotientGroup.lift _ (ideleValueHom U E x) (by
    rintro _ ⟨e, rfl⟩
    exact MonoidHom.mem_ker.mpr (ideleValue_principal U E x e))

theorem ideleClassValue_mk
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b : Ideles E) : ideleClassValue U E x (QuotientGroup.mk b) = ideleValue U E x b := rfl

theorem classAction_proj (s : Gal F) (p : Points U (GeomAdeles F)) :
    classAction U s (proj U p) = proj U (Lie.affineMap U.toGrp (sigma s) p) := rfl

omit [NumberField E] [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)] in
/-- Conjugation by `σ` on the tensor description of the adeles. -/
private def conj (σ : E ≃ₐ[F] E) : E ⊗[F] Adeles F →ₐ[F] E ⊗[F] Adeles F :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F (Adeles F))

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)] in
private theorem tensor_ideleEquiv (σ : E ≃ₐ[F] E) (b : Ideles E) :
    ((Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom
        (ideleEquiv σ.toRingEquiv b) : (E ⊗[F] Adeles F)ˣ) : E ⊗[F] Adeles F) =
      conj E σ ((Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom b :
        (E ⊗[F] Adeles F)ˣ) : E ⊗[F] Adeles F) := by
  change (numberFieldAdeleTensorEquiv F E).symm (adeleEquiv σ.toRingEquiv b.val) =
    conj E σ ((numberFieldAdeleTensorEquiv F E).symm b.val)
  have key : ∀ t, AdeleGalois.ringEquiv F E σ (numberFieldAdeleTensorEquiv F E t) =
      numberFieldAdeleTensorEquiv F E
        (conj E σ t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a y =>
      rw [AdeleGalois.ringEquiv_tensor, conj, Algebra.TensorProduct.map_tmul]
      rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [← AdeleGalois.ringEquiv_eq_adeleEquiv]
  obtain ⟨t, ht⟩ := (numberFieldAdeleTensorEquiv F E).surjective b.val
  rw [← ht, key, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

omit [NumberField E] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] in
private theorem conjugate_algebraMap (σ : E ≃ₐ[F] E) (a : E) :
    conj E σ
        (algebraMap E (E ⊗[F] Adeles F) a) = algebraMap E (E ⊗[F] Adeles F) (σ a) := by
  rw [conj, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.map_tmul]
  rfl

omit [NumberField E] in
private theorem extend_sigma (σ : E ≃ₐ[F] E) (s : Gal F)
    (hs : ∀ a : E, s (algebraMap E (AlgebraicClosure F) a) =
      algebraMap E (AlgebraicClosure F) (σ a)) :
    (sigma s).comp (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) (AlgHom.id F (Adeles F))) =
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F E (AlgebraicClosure F))
        (AlgHom.id F (Adeles F))).comp
        (conj E σ) := by
  apply Algebra.TensorProduct.ext'
  intro a v
  simp only [AlgHom.comp_apply, sigma, conj, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    IsScalarTower.coe_toAlgHom']
  exact congrArg (· ⊗ₜ[F] v) (hs a)

omit [NumberField F] [NumberField E] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] in
/-- Semilinearity of cocharacter evaluation, with the transformed unit given by its value
(this keeps the instance arguments of the unit group aligned with the ones of the caller). -/
private theorem semilinear_of_val {A : Type u} [CommRing A] [Algebra F A] [Algebra E A]
    [IsScalarTower F E A] (σ : E ≃ₐ[F] E) (f : A →ₐ[F] A)
    (hf : ∀ a, f (algebraMap E A a) = algebraMap E A (σ a))
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (u v : Aˣ) (huv : (v : A) = f u) :
    WeilGm.cocharacterValue F E U
        (CommGroupScheme.groupHom (cocharacterLattice.galoisRepresentation F E U σ x)) A v =
      Lie.affineMap U.toGrp f (WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom x) A u) := by
  obtain rfl : v = Units.map f.toMonoidHom u := Units.ext huv
  exact (Coordinates.cocharacterValue_semilinear F E U σ f hf x u).symm

omit [NumberField E] in
private theorem semilinear_extend (σ : E ≃ₐ[F] E) (s : Gal F)
    (hs : ∀ a : E, s (algebraMap E (AlgebraicClosure F) a) =
      algebraMap E (AlgebraicClosure F) (σ a))
    (p : Lie.AffinePoints U.toGrp (E ⊗[F] Adeles F)) :
    Lie.affineMap U.toGrp (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) (AlgHom.id F (Adeles F)))
      (Lie.affineMap U.toGrp (conj E σ) p) =
    Lie.affineMap U.toGrp (sigma s) (Lie.affineMap U.toGrp (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) (AlgHom.id F (Adeles F))) p) := by
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, extend_sigma E σ s hs]

/-- Galois semilinearity: conjugating the cocharacter and the idele by `σ` acts on the value
by any absolute Galois element `s` restricting to `σ`. -/
theorem ideleValue_semilinear (σ : E ≃ₐ[F] E) (s : Gal F)
    (hs : ∀ a : E, s (algebraMap E (AlgebraicClosure F) a) =
      algebraMap E (AlgebraicClosure F) (σ a))
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b : Ideles E) :
    ideleValue U E (cocharacterLattice.galoisRepresentation F E U σ x)
        (ideleEquiv σ.toRingEquiv b) =
      classAction U s (ideleValue U E x b) := by
  rw [ideleValue_spelled, ideleValue_spelled, semilinear_of_val U E σ (conj E σ) (conjugate_algebraMap E σ) x _ _
      (tensor_ideleEquiv E σ b), semilinear_extend U E σ s hs, classAction_proj]

section Tower

variable (E' : Type u) [Field E'] [NumberField E'] [Algebra F E']
  [Algebra E' (AlgebraicClosure F)] [IsScalarTower F E' (AlgebraicClosure F)]
  [Algebra E E'] [IsScalarTower F E E'] [IsScalarTower E E' (AlgebraicClosure F)]

omit [NumberField E] [NumberField E'] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [Algebra E' (AlgebraicClosure F)]
  [IsScalarTower F E' (AlgebraicClosure F)] [IsScalarTower E E' (AlgebraicClosure F)] in
/-- The inclusion of tensor descriptions of the adeles along `E ⊆ E'`. -/
private def incl : E ⊗[F] Adeles F →ₐ[E] E' ⊗[F] Adeles F :=
  Algebra.TensorProduct.map (Algebra.ofId E E') (AlgHom.id F (Adeles F))

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [Algebra E' (AlgebraicClosure F)] [IsScalarTower F E' (AlgebraicClosure F)]
  [IsScalarTower E E' (AlgebraicClosure F)] in
private theorem tensor_inclusion (t : E ⊗[F] Adeles F) :
    adeleInclusion (K := E) (L := E') (numberFieldAdeleTensorEquiv F E t) =
      numberFieldAdeleTensorEquiv F E'
        (incl E E' t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a y =>
    rw [incl, Algebra.TensorProduct.map_tmul, numberFieldAdeleTensorEquiv_tmul,
      numberFieldAdeleTensorEquiv_tmul, map_mul, adeleInclusion_diagonal, adeleInclusion_trans]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [Algebra E' (AlgebraicClosure F)] [IsScalarTower F E' (AlgebraicClosure F)]
  [IsScalarTower E E' (AlgebraicClosure F)] in
private theorem tensor_ideleInclusion (b : Ideles E) :
    ((Units.map (numberFieldAdeleTensorEquiv F E').symm.toAlgHom.toMonoidHom
      (ideleInclusion (K := E) (L := E') b) : (E' ⊗[F] Adeles F)ˣ) : E' ⊗[F] Adeles F) =
      incl E E' ((Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom b :
        (E ⊗[F] Adeles F)ˣ) : E ⊗[F] Adeles F) := by
  apply (numberFieldAdeleTensorEquiv F E').injective
  change numberFieldAdeleTensorEquiv F E' ((numberFieldAdeleTensorEquiv F E').symm
      (adeleInclusion (K := E) (L := E') (b : Adeles E))) =
    numberFieldAdeleTensorEquiv F E' (incl E E' ((numberFieldAdeleTensorEquiv F E).symm b))
  rw [AlgEquiv.apply_symm_apply, ← tensor_inclusion, AlgEquiv.apply_symm_apply]

omit [NumberField E] [NumberField E'] in
private theorem extend_inclusion :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F E' (AlgebraicClosure F))
      (AlgHom.id F (Adeles F))).comp ((incl E E').restrictScalars F) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom F E (AlgebraicClosure F))
        (AlgHom.id F (Adeles F)) := by
  apply Algebra.TensorProduct.ext'
  intro a v
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, incl,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom',
    Algebra.ofId_apply]
  rw [← IsScalarTower.algebraMap_apply]

omit [NumberField F] [NumberField E] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [NumberField E'] [Algebra E' (AlgebraicClosure F)]
  [IsScalarTower F E' (AlgebraicClosure F)] [IsScalarTower E E' (AlgebraicClosure F)]
  [Algebra F E'] [Algebra E E'] [IsScalarTower F E E'] in
/-- Naturality of cocharacter evaluation, with the image unit given by its value. -/
private theorem naturality_of_val {A B : Type u} [CommRing A] [CommRing B] [Algebra F A]
    [Algebra E A] [IsScalarTower F E A] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
    (f : A →ₐ[E] B)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (u : Aˣ) (v : Bˣ) (huv : (v : B) = f u) :
    WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom x) B v =
      Lie.affineMap U.toGrp (f.restrictScalars F)
        (WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom x) A u) := by
  obtain rfl : v = Units.map f.toMonoidHom u := Units.ext huv
  exact WeilGm.cocharacterValue_naturality F E U (CommGroupScheme.groupHom x) f u

omit [NumberField E] [NumberField E'] in
private theorem inclusion_extend (p : Lie.AffinePoints U.toGrp (E ⊗[F] Adeles F)) :
    Lie.affineMap U.toGrp (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom F E' (AlgebraicClosure F)) (AlgHom.id F (Adeles F)))
      (Lie.affineMap U.toGrp ((incl E E').restrictScalars F) p) =
    Lie.affineMap U.toGrp (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) (AlgHom.id F (Adeles F))) p := by
  rw [← Lie.affineMap_comp, extend_inclusion]

/-- Enlarging the splitting field: the idele value is unchanged when the cocharacter is
extended to `E'` and the idele is included into the ideles of `E'`. -/
theorem ideleValue_inclusion
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b : Ideles E) :
    ideleValue U E' (cocharacterLattice.towerExtension F E E' U x)
        (ideleInclusion (K := E) (L := E') b) = ideleValue U E x b := by
  rw [ideleValue_spelled, ideleValue_spelled, Coordinates.cocharacterValue_towerExtension F E U E' (E' ⊗[F] Adeles F),
    naturality_of_val U E (incl E E') x _ _ (tensor_ideleInclusion E E' b), inclusion_extend]

end Tower

end Langlands.Stabilization.TwistedElliptic.Adelic
