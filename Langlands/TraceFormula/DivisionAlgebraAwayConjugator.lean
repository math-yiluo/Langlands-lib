import Langlands.TraceFormula.DivisionAlgebraAwayScalars
import Langlands.TraceFormula.SplitChartPolynomialConjugacy
import Langlands.TraceFormula.AdelicRegularConjugacy
import Langlands.TraceFormula.RationalLocalGeneralLinear

/-!
# Conjugating rational centralizers outside the division places

Let `r` be a rational point of `GL_n` with separable characteristic polynomial and `r'` a
rational unit of the central simple algebra `A` with the same reduced characteristic
polynomial. Outside two finite places the adelic groups of `GL_n` and of the units of `A` are
identified by `DivisionAlgebraAwayCharts.awayHomeomorph`. This module constructs an element
`h` of the away group of `GL_n` that conjugates the away component of `r` to the image of the
away component of `r'`, and shows that the same `h` conjugates the away component of `P(r)` to
the image of the away component of `P(r')` for every polynomial `P`.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField Polynomial
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.CentralSimple

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A] {n : ℕ}

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance awayConjugatorMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance awayConjugatorMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

/-- Two adeles with the same coordinates at all places are equal. -/
theorem adele_ext {a b : Adeles F}
    (h : ∀ j : Place F, adeleProjection F j a = adeleProjection F j b) : a = b :=
  Prod.ext (funext fun w => h (.inl w)) (Subtype.ext (funext fun v => h (.inr v)))

/-- The coordinate of a rational unit of the algebra at any place is its scalar extension. -/
theorem affinePointsEquiv_atPlace_rational (j : Place F) (z' : RationalGroupPoints F D) :
    (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F j)
        (atPlace F D j (rational F D z')) : placeCompletion F j ⊗[F] A) =
      1 ⊗ₜ[F] (finiteAlgebraRationalUnit z' : A) := by
  let coeffHom := CommAlgCat.ofHom (Algebra.ofId F (placeCompletion F j))
  have hp : atPlace F D j (rational F D z') = (D).affinePointMap coeffHom z' := by
    change (D).affinePointMap (CommAlgCat.ofHom (adeleProjection F j))
      ((D).affinePointMap (CommAlgCat.ofHom (Algebra.ofId F (Adeles F))) z') = _
    rw [← MonoidHom.comp_apply, ← GroupScheme.affinePointMap_comp]
    have he : CommAlgCat.ofHom (Algebra.ofId F (Adeles F)) ≫
        CommAlgCat.ofHom (adeleProjection F j) = coeffHom := by
      ext1
      exact Subsingleton.elim _ _
    exact congrArg (fun f => (D).affinePointMap f z') he
  rw [hp]
  change (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
      (CommAlgCat.of F (placeCompletion F j))
      ((algSpec (CommRingCat.of F)).map coeffHom.op ≫ z') : placeCompletion F j ⊗[F] A) = _
  rw [FiniteAlgebraUnits.affinePointsEquiv_naturality]
  let u := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F F) z'
  change Algebra.TensorProduct.map (Algebra.ofId F (placeCompletion F j)) (AlgHom.id F A) u.val =
    1 ⊗ₜ[F] Algebra.TensorProduct.lid F A u.val
  have htensor (x : F ⊗[F] A) :
      Algebra.TensorProduct.map (Algebra.ofId F (placeCompletion F j)) (AlgHom.id F A) x =
        1 ⊗ₜ[F] Algebra.TensorProduct.lid F A x := by
    refine TensorProduct.inductionOn x (fun c a => ?_) (fun x y hx hy => ?_)
    · simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, AlgHom.id_apply]
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    · rw [map_add, map_add, TensorProduct.tmul_add, hx, hy]
  exact htensor u.val

namespace DivisionAlgebraAwayCharts

variable {p₁ p₂ : Langlands.Global.FinitePlace F} (C : DivisionAlgebraAwayCharts A n p₁ p₂)

/-- At every place other than the two omitted ones the away isomorphism is given in matrix
coordinates by an algebra chart. -/
theorem exists_placeChart (j : Place F) (h₁ : j ≠ .inr p₁) (h₂ : j ≠ .inr p₂) :
    ∃ σ : placeCompletion F j ⊗[F] A ≃ₐ[placeCompletion F j]
        Matrix (Fin n) (Fin n) (placeCompletion F j),
      ∀ x : awayTwoFinitePlaces F D p₁ p₂,
        localGLEquiv F n j (atPlace F G j (C.awayHomeomorph x)) =
          Units.mapEquiv σ.toRingEquiv.toMulEquiv
            (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F j)
              (atPlace F D j x)) := by
  cases j with
  | inl w => exact ⟨infiniteCompletionMatrixChart C.infinite w,
      C.localGLEquiv_awayHomeomorph_infinite w⟩
  | inr p =>
    have hp₁ : p ≠ p₁ := fun h => h₁ (congrArg Sum.inr h)
    have hp₂ : p ≠ p₂ := fun h => h₂ (congrArg Sum.inr h)
    exact ⟨C.finite p hp₁ hp₂, C.localGLEquiv_awayHomeomorph_finite p hp₁ hp₂⟩

variable (hne : p₁ ≠ p₂)

local notation "aG" => awayTwoFinitePlaceProjection F G p₁ p₂ hne
local notation "aD" => awayTwoFinitePlaceProjection F D p₁ p₂ hne

/-- Matrix coordinates at a place of a conjugate of the away component of a rational
matrix. -/
theorem localGLEquiv_conj_awayProjection_rational (j : Place F) (h₁ : j ≠ .inr p₁)
    (h₂ : j ≠ .inr p₂) (h : awayTwoFinitePlaces F G p₁ p₂) (z : RationalGroupPoints F G) :
    (localGLEquiv F n j (atPlace F G j (h⁻¹ * aG (rational F G z) * h).val)).val =
      ((localGLEquiv F n j (atPlace F G j h.val))⁻¹ :
          (Matrix (Fin n) (Fin n) (placeCompletion F j))ˣ).val *
        (GeneralLinearGroupPoints.rationalEquiv F n z).val.map
          (algebraMap F (placeCompletion F j)) *
        (localGLEquiv F n j (atPlace F G j h.val)).val := by
  have hz : atPlace F G j (aG (rational F G z)).val = atPlace F G j (rational F G z) :=
    atPlace_awayTwoFinitePlaceProjection_of_ne F G p₁ p₂ hne j h₁ h₂ _
  change (localGLEquiv F n j (atPlace F G j
    (h.val⁻¹ * (aG (rational F G z)).val * h.val))).val = _
  simp only [map_mul, map_inv]
  rw [hz, localGLEquiv_atPlace_rational F n j z]
  rfl

/-- Matrix coordinates at a place of the image of the away component of a rational unit of
the algebra. -/
theorem localGLEquiv_awayHomeomorph_awayProjection_rational (j : Place F) (h₁ : j ≠ .inr p₁)
    (h₂ : j ≠ .inr p₂)
    (σ : placeCompletion F j ⊗[F] A ≃ₐ[placeCompletion F j]
      Matrix (Fin n) (Fin n) (placeCompletion F j))
    (hσ : ∀ x : awayTwoFinitePlaces F D p₁ p₂,
      localGLEquiv F n j (atPlace F G j (C.awayHomeomorph x)) =
        Units.mapEquiv σ.toRingEquiv.toMulEquiv
          (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F j)
            (atPlace F D j x)))
    (z' : RationalGroupPoints F D) :
    (localGLEquiv F n j (atPlace F G j (C.awayHomeomorph (aD (rational F D z'))).val)).val =
      σ (1 ⊗ₜ[F] (finiteAlgebraRationalUnit z' : A)) := by
  have hz : atPlace F D j (aD (rational F D z')).val = atPlace F D j (rational F D z') :=
    atPlace_awayTwoFinitePlaceProjection_of_ne F D p₁ p₂ hne j h₁ h₂ _
  rw [hσ, hz]
  change σ (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F j)
    (atPlace F D j (rational F D z')) : placeCompletion F j ⊗[F] A) = _
  rw [affinePointsEquiv_atPlace_rational]

include hne in
/-- An element conjugating the away component of `r` to the image of the away component of
`r'` conjugates the away component of `P(r)` to the image of the away component of `P(r')`. -/
theorem conj_awayProjection_rational_aeval (h : awayTwoFinitePlaces F G p₁ p₂)
    (r z : RationalGroupPoints F G) (r' z' : RationalGroupPoints F D) (P : F[X])
    (hz : (GeneralLinearGroupPoints.rationalEquiv F n z).val =
      aeval (GeneralLinearGroupPoints.rationalEquiv F n r).val P)
    (hz' : (finiteAlgebraRationalUnit z' : A) = aeval (finiteAlgebraRationalUnit r' : A) P)
    (hr : h⁻¹ * aG (rational F G r) * h = C.awayHomeomorph (aD (rational F D r'))) :
    h⁻¹ * aG (rational F G z) * h = C.awayHomeomorph (aD (rational F D z')) := by
  apply Subtype.ext
  apply ext_atPlace F G
  intro j
  by_cases h₁ : j = .inr p₁
  · subst h₁
    exact (((mem_awayTwoFinitePlaces F G p₁ p₂ _).mp
      (h⁻¹ * aG (rational F G z) * h).property).1).trans
      (((mem_awayTwoFinitePlaces F G p₁ p₂ _).mp
        (C.awayHomeomorph (aD (rational F D z'))).property).1).symm
  by_cases h₂ : j = .inr p₂
  · subst h₂
    exact (((mem_awayTwoFinitePlaces F G p₁ p₂ _).mp
      (h⁻¹ * aG (rational F G z) * h).property).2).trans
      (((mem_awayTwoFinitePlaces F G p₁ p₂ _).mp
        (C.awayHomeomorph (aD (rational F D z'))).property).2).symm
  obtain ⟨σ, hσ⟩ := C.exists_placeChart j h₁ h₂
  apply (localGLEquiv F n j).injective
  apply Units.ext
  have hrj := congrArg (fun x : awayTwoFinitePlaces F G p₁ p₂ =>
    (localGLEquiv F n j (atPlace F G j x.val)).val) hr
  change (localGLEquiv F n j (atPlace F G j (h⁻¹ * aG (rational F G r) * h).val)).val =
    (localGLEquiv F n j (atPlace F G j
      (C.awayHomeomorph (aD (rational F D r'))).val)).val at hrj
  rw [localGLEquiv_conj_awayProjection_rational hne j h₁ h₂ h r,
    C.localGLEquiv_awayHomeomorph_awayProjection_rational hne j h₁ h₂ σ hσ r'] at hrj
  rw [localGLEquiv_conj_awayProjection_rational hne j h₁ h₂ h z,
    C.localGLEquiv_awayHomeomorph_awayProjection_rational hne j h₁ h₂ σ hσ z', hz, hz']
  exact conj_map_aeval_eq_chart σ _ _ _ hrj P

variable [Algebra.IsCentral F A] [IsSimpleRing A]

/-- At a place other than the two omitted ones, the image of the away component of a rational
unit of the algebra has the characteristic polynomial of any rational matrix whose
characteristic polynomial is the reduced characteristic polynomial of the unit. -/
theorem charpoly_awayHomeomorph_awayProjection_rational (j : Place F) (h₁ : j ≠ .inr p₁)
    (h₂ : j ≠ .inr p₂) (r₀ : Matrix (Fin n) (Fin n) F) (z' : RationalGroupPoints F D)
    (hchar : r₀.charpoly = reducedCharpoly F A (finiteAlgebraRationalUnit z' : A)) :
    (localGLEquiv F n j (atPlace F G j
        (C.awayHomeomorph (aD (rational F D z'))).val)).val.charpoly =
      (r₀.map (algebraMap F (placeCompletion F j))).charpoly := by
  cases j with
  | inl w =>
    rw [C.localGLEquiv_awayHomeomorph_awayProjection_rational hne (.inl w) h₁ h₂
      (infiniteCompletionMatrixChart C.infinite w) (C.localGLEquiv_awayHomeomorph_infinite w) z']
    exact charpoly_chart_one_tmul (K := w.Completion)
      (infiniteCompletionMatrixChart C.infinite w) r₀ _ hchar
  | inr p =>
    have hp₁ : p ≠ p₁ := fun h => h₁ (congrArg Sum.inr h)
    have hp₂ : p ≠ p₂ := fun h => h₂ (congrArg Sum.inr h)
    rw [C.localGLEquiv_awayHomeomorph_awayProjection_rational hne (.inr p) h₁ h₂
      (C.finite p hp₁ hp₂) (C.localGLEquiv_awayHomeomorph_finite p hp₁ hp₂) z']
    exact charpoly_chart_one_tmul (K := FiniteCompletion F p) (C.finite p hp₁ hp₂) r₀ _ hchar

include hne in
/-- The away components of a rational matrix with separable characteristic polynomial and of
a rational unit of the algebra with the same reduced characteristic polynomial are conjugate
under the away isomorphism. -/
theorem exists_awayConjugator (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D)
    (hs : (GeneralLinearGroupPoints.rationalEquiv F n r).val.charpoly.Separable)
    (hchar : (GeneralLinearGroupPoints.rationalEquiv F n r).val.charpoly =
      reducedCharpoly F A (finiteAlgebraRationalUnit r' : A)) :
    ∃ h : awayTwoFinitePlaces F G p₁ p₂,
      h⁻¹ * aG (rational F G r) * h = C.awayHomeomorph (aD (rational F D r')) := by
  let g₀ := GeneralLinearGroupPoints.rationalEquiv F n r
  let e := GeneralLinearGroupPoints.adelicHomeomorph F n
  let a : awayTwoFinitePlaces F G p₁ p₂ := C.awayHomeomorph (aD (rational F D r'))
  let l := twoFinitePlaceProjection F G p₁ p₂ (rational F G r)
  let y : AdelicGroupPoints F G := twoFinitePlaceInclusion F G p₁ p₂ hne l * a.val
  have hcoord (j : Place F) (x : AdelicGroupPoints F G) :
      (e x).val.map (adeleProjection F j).toRingHom = (localGLEquiv F n j (atPlace F G j x)).val := by
    rw [localGLEquiv_atPlace]
    rfl
  have hrat (j : Place F) : (localGLEquiv F n j (atPlace F G j (rational F G r))).val =
      g₀.val.map (algebraMap F (placeCompletion F j)) := by
    rw [localGLEquiv_atPlace_rational F n j r]
    rfl
  have hy : (e y).val.charpoly = (AdelicGL.rational F n g₀).val.charpoly := by
    apply Polynomial.ext
    intro k
    apply adele_ext
    intro j
    change (adeleProjection F j).toRingHom ((e y).val.charpoly.coeff k) =
      (adeleProjection F j).toRingHom ((AdelicGL.rational F n g₀).val.charpoly.coeff k)
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, ← Matrix.charpoly_map,
      ← Matrix.charpoly_map, hcoord j y,
      ← GeneralLinearGroupPoints.adelicHomeomorph_rational F n r, hcoord j (rational F G r),
      hrat j]
    suffices hpoly : (localGLEquiv F n j (atPlace F G j y)).val.charpoly =
        (g₀.val.map (algebraMap F (placeCompletion F j))).charpoly by rw [hpoly]
    by_cases h₁ : j = .inr p₁
    · subst h₁
      have hat : atPlace F G (.inr p₁) y = atPlace F G (.inr p₁) (rational F G r) := by
        change atPlace F G (.inr p₁) (twoFinitePlaceInclusion F G p₁ p₂ hne l * a.val) = _
        rw [map_mul, ((mem_awayTwoFinitePlaces F G p₁ p₂ _).mp a.property).1, mul_one]
        exact congrArg Prod.fst (twoFinitePlaceProjection_inclusion F G p₁ p₂ hne l)
      rw [hat, hrat]
    by_cases h₂ : j = .inr p₂
    · subst h₂
      have hat : atPlace F G (.inr p₂) y = atPlace F G (.inr p₂) (rational F G r) := by
        change atPlace F G (.inr p₂) (twoFinitePlaceInclusion F G p₁ p₂ hne l * a.val) = _
        rw [map_mul, ((mem_awayTwoFinitePlaces F G p₁ p₂ _).mp a.property).2, mul_one]
        exact congrArg Prod.snd (twoFinitePlaceProjection_inclusion F G p₁ p₂ hne l)
      rw [hat, hrat]
    have hat : atPlace F G j y = atPlace F G j a.val := by
      change atPlace F G j (twoFinitePlaceInclusion F G p₁ p₂ hne l * a.val) = _
      rw [map_mul, atPlace_twoFinitePlaceInclusion_of_ne F G p₁ p₂ hne j h₁ h₂, one_mul]
    rw [hat]
    exact C.charpoly_awayHomeomorph_awayProjection_rational hne j h₁ h₂ g₀.val r' hchar
  obtain ⟨z, hz⟩ : ∃ z : AdelicGL F n, z⁻¹ * AdelicGL.rational F n g₀ * z = e y := by
    have hfiber := adelicRationalConjugacyOrbit_eq_charpolyFiber F n g₀ hs
    have hmem : e y ∈ {y : AdelicGL F n | y.val.charpoly =
        (AdelicGL.rational F n g₀).val.charpoly} := hy
    rw [← hfiber] at hmem
    exact hmem
  let g := e.symm z
  have hg : g⁻¹ * rational F G r * g = y := by
    apply e.injective
    rw [map_mul, map_mul, map_inv, GeneralLinearGroupPoints.adelicHomeomorph_rational,
      e.apply_symm_apply]
    exact hz
  refine ⟨aG g, ?_⟩
  have hproj := congrArg aG hg
  rw [map_mul, map_mul, map_inv] at hproj
  rw [hproj]
  exact congrArg Prod.snd
    ((twoFinitePlaceDecomposition F G p₁ p₂ hne).symm_apply_apply (l, a))

end DivisionAlgebraAwayCharts

end Langlands.TraceFormula
