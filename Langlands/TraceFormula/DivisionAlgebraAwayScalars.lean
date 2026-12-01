import Langlands.TraceFormula.DivisionAlgebraInfiniteSpecialization
import Langlands.Global.AdelicDivisionPositiveCentre
import Langlands.Global.AdelicGLSplitCentreQuotient

/-! # Scalar ideles under the common away isomorphism

The away isomorphism `DivisionAlgebraAwayCharts.awayHomeomorph` is given at every place by an
algebra chart. This module records its local matrix coordinates, shows that it sends a scalar
idele of the unit group of the algebra to the corresponding scalar matrix, and deduces that it
identifies the canonical positive subgroups.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A] {n : ℕ}

local notation "P" => Langlands.Global.FinitePlace F
local notation "K" => FiniteCompletion F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance awayScalarMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance awayScalarMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

omit [FiniteDimensional F A] in
/-- A scalar-algebra chart onto a matrix algebra sends a scalar unit to the scalar matrix. -/
theorem units_mapEquiv_algebraMap {B X : Type} [CommRing B] [Ring X] [Algebra B X]
    (s : X ≃ₐ[B] Matrix (Fin n) (Fin n) B) (z : Bˣ) :
    Units.mapEquiv s.toRingEquiv.toMulEquiv (Units.map (algebraMap B X).toMonoidHom z) =
      Matrix.GeneralLinearGroup.scalar (Fin n) z := by
  apply Units.ext
  change s (algebraMap B X z.val) = Matrix.scalar (Fin n) z.val
  rw [s.commutes]
  rfl

/-- The local unit of an adelic point of the unit group is the coordinate projection of its
adelic unit. -/
theorem affinePointsEquiv_atPlace (j : Place F) (x : AdelicGroupPoints F D) :
    FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F j)
        (atPlace F D j x) =
      Units.map (Algebra.TensorProduct.map (adeleProjection F j) (AlgHom.id F A)).toMonoidHom
        (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F (Adeles F)) x) :=
  FiniteAlgebraUnits.affinePointsEquiv_naturality (Module.finBasis F A)
    (CommAlgCat.ofHom (adeleProjection F j)) x

/-- The local unit of a scalar idele is the scalar given by its local coordinate. -/
theorem affinePointsEquiv_atPlace_divisionAdelicScalar (j : Place F) (t : Ideles F) :
    FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F j)
        (atPlace F D j (divisionAdelicScalar F A t)) =
      Units.map (algebraMap (placeCompletion F j) (placeCompletion F j ⊗[F] A)).toMonoidHom
        (Units.map (adeleProjection F j).toRingHom.toMonoidHom t) := by
  rw [affinePointsEquiv_atPlace]
  have he : FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F (Adeles F))
      (divisionAdelicScalar F A t) =
        Units.map (algebraMap (Adeles F) (Adeles F ⊗[F] A)).toMonoidHom t :=
    MulEquiv.apply_symm_apply _ _
  rw [he]
  apply Units.ext
  change Algebra.TensorProduct.map (adeleProjection F j) (AlgHom.id F A)
      (algebraMap (Adeles F) (Adeles F ⊗[F] A) t.val) =
    algebraMap (placeCompletion F j) (placeCompletion F j ⊗[F] A) (adeleProjection F j t.val)
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.algebraMap_apply]
  rfl

/-- The local matrix of an adelic point of `GL_n` is the coordinate projection of its adelic
matrix. -/
theorem localGLEquiv_atPlace (j : Place F) (x : AdelicGroupPoints F G) :
    localGLEquiv F n j (atPlace F G j x) =
      Matrix.GeneralLinearGroup.map (adeleProjection F j).toRingHom
        (GeneralLinearGroupPoints.adelicHomeomorph F n x) :=
  GroupScheme.GeneralLinear.affinePointsEquiv_naturality (n := Fin n)
    (R := CommRingCat.of F) (CommAlgCat.ofHom (adeleProjection F j)) x

/-- The local matrix of an adelic scalar matrix. -/
theorem localGLEquiv_atPlace_scalar (j : Place F) (t : Ideles F) :
    localGLEquiv F n j (atPlace F G j
        ((GeneralLinearGroupPoints.adelicHomeomorph F n).symm (AdelicGL.scalar F n t))) =
      Matrix.GeneralLinearGroup.scalar (Fin n)
        (Units.map (adeleProjection F j).toRingHom.toMonoidHom t) := by
  rw [localGLEquiv_atPlace, ContinuousMulEquiv.apply_symm_apply]
  exact Matrix.GeneralLinearGroup.map_scalar _ t

namespace DivisionAlgebraAwayCharts

variable {p₁ p₂ : Langlands.Global.FinitePlace F} (C : DivisionAlgebraAwayCharts A n p₁ p₂)

/-- Local matrix coordinates of the away isomorphism at a finite place. -/
theorem localGLEquiv_awayHomeomorph_finite (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂)
    (x : awayTwoFinitePlaces F D p₁ p₂) :
    localGLEquiv F n (.inr p) (atPlace F G (.inr p) (C.awayHomeomorph x)) =
      Units.mapEquiv (C.finite p h₁ h₂).toRingEquiv.toMulEquiv
        (finiteAlgebraPlaceUnitEquiv F A p (atPlace F D (.inr p) x)) := by
  rw [C.atPlace_awayHomeomorph_finite p h₁ h₂]
  exact localGLEquiv_finiteSplitPointEquiv A n p (C.finite p h₁ h₂) _

/-- Local matrix coordinates of the away isomorphism at an archimedean place. -/
theorem localGLEquiv_awayHomeomorph_infinite (w : NumberField.InfinitePlace F)
    (x : awayTwoFinitePlaces F D p₁ p₂) :
    localGLEquiv F n (.inl w) (atPlace F G (.inl w) (C.awayHomeomorph x)) =
      Units.mapEquiv (infiniteCompletionMatrixChart C.infinite w).toRingEquiv.toMulEquiv
        (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F (.inl w))
          (atPlace F D (.inl w) x)) := by
  rw [C.atPlace_awayHomeomorph_infinite w]
  exact (localGLHomeomorph F n (.inl w)).apply_symm_apply _

/-- A scalar idele with trivial coordinates at the two omitted places lies in the away group. -/
theorem divisionAdelicScalar_mem_away (t : Ideles F) (h₁ : t.val.2 p₁ = 1)
    (h₂ : t.val.2 p₂ = 1) :
    divisionAdelicScalar F A t ∈ awayTwoFinitePlaces F D p₁ p₂ := by
  have key (p : P) (hp : t.val.2 p = 1) :
      atPlace F D (.inr p) (divisionAdelicScalar F A t) = 1 := by
    apply (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
      (placeCompletion F (.inr p))).injective
    rw [affinePointsEquiv_atPlace_divisionAdelicScalar, map_one]
    have hu : Units.map (adeleProjection F (.inr p)).toRingHom.toMonoidHom t = 1 :=
      Units.ext hp
    rw [hu, map_one]
  exact (mem_awayTwoFinitePlaces F D p₁ p₂ _).mpr ⟨key p₁ h₁, key p₂ h₂⟩

/-- The away isomorphism sends a scalar idele to the scalar matrix of the same idele. -/
theorem adelicHomeomorph_awayHomeomorph_scalar (t : Ideles F) (h₁ : t.val.2 p₁ = 1)
    (h₂ : t.val.2 p₂ = 1) :
    GeneralLinearGroupPoints.adelicHomeomorph F n
        (C.awayHomeomorph ⟨divisionAdelicScalar F A t, divisionAdelicScalar_mem_away t h₁ h₂⟩).val =
      AdelicGL.scalar F n t := by
  let c := GeneralLinearGroupPoints.adelicHomeomorph F n
  let x : awayTwoFinitePlaces F D p₁ p₂ :=
    ⟨divisionAdelicScalar F A t, divisionAdelicScalar_mem_away t h₁ h₂⟩
  suffices h : (C.awayHomeomorph x).val = c.symm (AdelicGL.scalar F n t) by
    change c (C.awayHomeomorph x).val = _
    rw [h, c.apply_symm_apply]
  apply ext_atPlace
  intro j
  apply (localGLEquiv F n j).injective
  rw [localGLEquiv_atPlace_scalar]
  have hmem := (mem_awayTwoFinitePlaces F G p₁ p₂ _).mp (C.awayHomeomorph x).property
  rcases j with w | p
  · rw [C.localGLEquiv_awayHomeomorph_infinite w x]
    change Units.mapEquiv (infiniteCompletionMatrixChart C.infinite w).toRingEquiv.toMulEquiv
      (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F (.inl w))
        (atPlace F D (.inl w) (divisionAdelicScalar F A t))) = _
    rw [affinePointsEquiv_atPlace_divisionAdelicScalar]
    exact units_mapEquiv_algebraMap (infiniteCompletionMatrixChart C.infinite w) _
  · by_cases hp₁ : p = p₁
    · subst hp₁
      rw [hmem.1, map_one]
      have hu : Units.map (adeleProjection F (.inr p)).toRingHom.toMonoidHom t = 1 :=
        Units.ext h₁
      rw [hu, map_one]
    by_cases hp₂ : p = p₂
    · subst hp₂
      rw [hmem.2, map_one]
      have hu : Units.map (adeleProjection F (.inr p)).toRingHom.toMonoidHom t = 1 :=
        Units.ext h₂
      rw [hu, map_one]
    rw [C.localGLEquiv_awayHomeomorph_finite p hp₁ hp₂ x]
    change Units.mapEquiv (C.finite p hp₁ hp₂).toRingEquiv.toMulEquiv
      (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F (.inr p))
        (atPlace F D (.inr p) (divisionAdelicScalar F A t))) = _
    rw [affinePointsEquiv_atPlace_divisionAdelicScalar]
    exact units_mapEquiv_algebraMap (C.finite p hp₁ hp₂) _

/-- A scalar matrix of an idele with trivial coordinates at the two omitted places lies in the
away group of `GL_n`. -/
theorem scalar_mem_away (t : Ideles F) (h₁ : t.val.2 p₁ = 1) (h₂ : t.val.2 p₂ = 1) :
    (GeneralLinearGroupPoints.adelicHomeomorph F n).symm (AdelicGL.scalar F n t) ∈
      awayTwoFinitePlaces F G p₁ p₂ := by
  have key (p : P) (hp : t.val.2 p = 1) : atPlace F G (.inr p)
      ((GeneralLinearGroupPoints.adelicHomeomorph F n).symm (AdelicGL.scalar F n t)) = 1 := by
    apply (localGLEquiv F n (.inr p)).injective
    rw [localGLEquiv_atPlace_scalar, map_one]
    have hu : Units.map (adeleProjection F (.inr p)).toRingHom.toMonoidHom t = 1 :=
      Units.ext hp
    rw [hu, map_one]
  exact (mem_awayTwoFinitePlaces F G p₁ p₂ _).mpr ⟨key p₁ h₁, key p₂ h₂⟩

variable [Nontrivial A]

/-- The canonical positive subgroup of the unit group of a division algebra lies in the away
group. -/
theorem canonicalSubgroup_division_le_away (hD : IsConnectedReductive D)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    RestrictionSplitCentre.canonicalSubgroup F D ≤ awayTwoFinitePlaces F D p₁ p₂ := by
  rw [canonicalSubgroup_division_eq_positiveScalar F A hD hdiv]
  rintro _ ⟨a, rfl⟩
  exact divisionAdelicScalar_mem_away (PositiveRealIdeles.full F a) rfl rfl

/-- The canonical positive subgroup of `GL_n` lies in the away group. -/
theorem canonicalSubgroup_matrix_le_away (hn : 0 < n) :
    RestrictionSplitCentre.canonicalSubgroup F G ≤ awayTwoFinitePlaces F G p₁ p₂ := by
  intro x hx
  obtain ⟨t, ⟨a, ha⟩, ht⟩ := (GeneralLinearGroupPoints.mem_splitCentre_iff F n hn x).mpr hx
  change PositiveRealIdeles.full F a = t at ha
  subst t
  have hx' : x = (GeneralLinearGroupPoints.adelicHomeomorph F n).symm
      (AdelicGL.scalar F n (PositiveRealIdeles.full F a)) := by
    apply (GeneralLinearGroupPoints.adelicHomeomorph F n).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact ht.symm
  rw [hx']
  exact scalar_mem_away (PositiveRealIdeles.full F a) rfl rfl

/-- The away isomorphism identifies the canonical positive subgroups of the two groups. -/
theorem awayHomeomorph_mem_canonicalSubgroup_iff (hn : 0 < n) (hD : IsConnectedReductive D)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (x : awayTwoFinitePlaces F D p₁ p₂) :
    (C.awayHomeomorph x).val ∈ RestrictionSplitCentre.canonicalSubgroup F G ↔
      x.val ∈ RestrictionSplitCentre.canonicalSubgroup F D := by
  rw [canonicalSubgroup_division_eq_positiveScalar F A hD hdiv]
  constructor
  · intro hx
    obtain ⟨t, ⟨a, ha⟩, ht⟩ :=
      (GeneralLinearGroupPoints.mem_splitCentre_iff F n hn _).mpr hx
    change PositiveRealIdeles.full F a = t at ha
    subst t
    refine ⟨a, ?_⟩
    let y : awayTwoFinitePlaces F D p₁ p₂ := ⟨divisionAdelicScalar F A (PositiveRealIdeles.full F a),
      divisionAdelicScalar_mem_away (PositiveRealIdeles.full F a) rfl rfl⟩
    have hy : C.awayHomeomorph y = C.awayHomeomorph x := by
      apply Subtype.ext
      apply (GeneralLinearGroupPoints.adelicHomeomorph F n).injective
      rw [← ht]
      exact C.adelicHomeomorph_awayHomeomorph_scalar (PositiveRealIdeles.full F a) rfl rfl
    exact congrArg Subtype.val (C.awayHomeomorph.injective hy)
  · rintro ⟨a, ha⟩
    have hx : x = ⟨divisionAdelicScalar F A (PositiveRealIdeles.full F a),
        divisionAdelicScalar_mem_away (PositiveRealIdeles.full F a) rfl rfl⟩ :=
      Subtype.ext ha.symm
    rw [hx]
    exact (GeneralLinearGroupPoints.mem_splitCentre_iff F n hn _).mp
      ⟨PositiveRealIdeles.full F a, ⟨a, rfl⟩,
        (C.adelicHomeomorph_awayHomeomorph_scalar (PositiveRealIdeles.full F a) rfl rfl).symm⟩

end DivisionAlgebraAwayCharts

end Langlands.TraceFormula
