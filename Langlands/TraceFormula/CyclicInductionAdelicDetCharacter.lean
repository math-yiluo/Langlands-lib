import Langlands.Automorphic.DeterminantMultiplier
import Langlands.BaseChange.CyclicInductionAlgebraFactorProduct
import Langlands.Global.ArchimedeanCharacterSmoothness
import Langlands.Global.Arithmetic.UnramifiedInfiniteNormCharacter
import Langlands.TraceFormula.CyclicShiftSplitUnramifiedAtInfinity
import Langlands.TraceFormula.GeneralLinearBaseChangePlaceData

/-!
# The adelic determinant character for cyclic induction

The determinant character on adelic general-linear points restricts to the
local determinant character on each single-place subgroup. For a character
trivial on the extension norm and an extension split at infinity, it is
trivial on the positive rational subgroup.
-/

noncomputable section

namespace Langlands.TraceFormula

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.BaseChange Langlands.GroupScheme

universe u v

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

local instance : AlgebraicGeometry.IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme _ _

private def placeIdeleInclusion : (i : Place K) → (placeCompletion K i)ˣ →* Ideles K
  | .inl w => (infiniteIdeleInclusion K w).toMonoidHom
  | .inr v => (finiteIdeleInclusion K v).toMonoidHom

private theorem adeleProjection_placeIdeleInclusion_same (i : Place K)
    (z : (placeCompletion K i)ˣ) :
    adeleProjection K i (placeIdeleInclusion K i z).val = (z : placeCompletion K i) := by
  cases i with
  | inl w => exact congrArg Units.val (infiniteIdeleProjection_inclusion K w z)
  | inr v => exact congrArg Units.val (finiteIdeleProjection_inclusion K v z)

private theorem adeleProjection_placeIdeleInclusion_ne (i j : Place K) (h : j ≠ i)
    (z : (placeCompletion K i)ˣ) :
    adeleProjection K j (placeIdeleInclusion K i z).val = 1 := by
  classical
  cases i with
  | inl w =>
    cases j with
    | inl w' =>
      exact Pi.mulSingle_eq_of_ne (show w' ≠ w from fun he => h (congrArg Sum.inl he)) z.val
    | inr v => rfl
  | inr v =>
    cases j with
    | inl w => rfl
    | inr v' =>
      exact Pi.mulSingle_eq_of_ne (show v' ≠ v from fun he => h (congrArg Sum.inr he)) z.val

private theorem adelicHomeomorph_atPlace (j : Place K) (g : AdelicGroupPoints K G) :
    Matrix.GeneralLinearGroup.map (adeleProjection K j).toRingHom
        (GeneralLinearGroupPoints.adelicHomeomorph K n g) =
      localGLEquiv K n j (atPlace K G j g) :=
  (GroupScheme.GeneralLinear.affinePointsEquiv_naturality
    (n := Fin n) (R := CommRingCat.of K) (CommAlgCat.ofHom (adeleProjection K j)) g).symm

private theorem adeleProjection_determinant (j : Place K) (g : AdelicGroupPoints K G) :
    adeleProjection K j (AdelicGL.determinant K n
      (GeneralLinearGroupPoints.adelicHomeomorph K n g)).val =
    (GeneralLinear.determinant (localGLEquiv K n j (atPlace K G j g))).val := by
  exact congrArg Units.val ((Matrix.GeneralLinearGroup.map_det _ _).symm.trans
    (congrArg GeneralLinear.determinant (adelicHomeomorph_atPlace K n j g)))

private theorem determinant_ofPlace (i : Place K) (g : GeneralLinear n (placeCompletion K i)) :
    AdelicGL.determinant K n (GeneralLinearGroupPoints.adelicHomeomorph K n
        (ofPlace K G i ((localGLEquiv K n i).symm g))) =
      placeIdeleInclusion K i (GeneralLinear.determinant g) := by
  classical
  let x := ofPlace K G i ((localGLEquiv K n i).symm g)
  have h (j : Place K) :
      adeleProjection K j (AdelicGL.determinant K n
        (GeneralLinearGroupPoints.adelicHomeomorph K n x)).val =
      adeleProjection K j (placeIdeleInclusion K i (GeneralLinear.determinant g)).val := by
    rw [adeleProjection_determinant]
    dsimp only [x]
    rcases eq_or_ne j i with rfl | hj
    · rw [atPlace_ofPlace_same, MulEquiv.apply_symm_apply, adeleProjection_placeIdeleInclusion_same]
    · rw [atPlace_ofPlace_of_ne K G i j hj, map_one, map_one, Units.val_one,
        adeleProjection_placeIdeleInclusion_ne K i j hj]
  apply Units.ext
  apply Prod.ext
  · exact funext fun w => h (.inl w)
  · apply IsDedekindDomain.FiniteAdeleRing.ext
    intro v
    exact h (.inr v)

/-- The unitary Hecke character composed with the adelic matrix determinant. -/
def cyclicInductionAdelicDetCharacter (χ : HeckeCharacter K) (hχ : χ.IsUnitary) :
    AdelicGroupPoints K G →* Circle where
  toFun g := ⟨(χ.adelicDeterminant n (GeneralLinearGroupPoints.adelicHomeomorph K n g) : ℂ),
    mem_sphere_zero_iff_norm.mpr (hχ (ideleClassMap K
      (AdelicGL.determinant K n (GeneralLinearGroupPoints.adelicHomeomorph K n g))))⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext (by
    change (χ.adelicDeterminant n (GeneralLinearGroupPoints.adelicHomeomorph K n (x * y)) : ℂ) =
      (χ.adelicDeterminant n (GeneralLinearGroupPoints.adelicHomeomorph K n x) : ℂ) *
        (χ.adelicDeterminant n (GeneralLinearGroupPoints.adelicHomeomorph K n y) : ℂ)
    rw [map_mul, map_mul, Units.val_mul])

@[simp] theorem cyclicInductionAdelicDetCharacter_val (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (g : AdelicGroupPoints K G) :
    (cyclicInductionAdelicDetCharacter K n χ hχ g : ℂ) =
      (χ.adelicDeterminant n (GeneralLinearGroupPoints.adelicHomeomorph K n g) : ℂ) := rfl

theorem continuous_cyclicInductionAdelicDetCharacter (χ : HeckeCharacter K) (hχ : χ.IsUnitary) :
    Continuous (cyclicInductionAdelicDetCharacter K n χ hχ) := by
  apply Continuous.subtype_mk
  exact Units.continuous_val.comp ((χ.adelicDeterminant n).continuous.comp
    (GeneralLinearGroupPoints.adelicHomeomorph K n).continuous)

/-- In the local matrix coordinates, the adelic character is the local
Hecke component composed with the determinant. -/
theorem cyclicInductionAdelicDetCharacter_ofPlace (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (i : Place K) (g : GeneralLinear n (placeCompletion K i)) :
    cyclicInductionAdelicDetCharacter K n χ hχ (ofPlace K G i ((localGLEquiv K n i).symm g)) =
      cyclicInductionPlaceCharacter χ hχ i (GeneralLinear.determinant g) := by
  apply Circle.ext
  rw [cyclicInductionAdelicDetCharacter_val]
  change (χ.onIdeles (AdelicGL.determinant K n (GeneralLinearGroupPoints.adelicHomeomorph K n
    (ofPlace K G i ((localGLEquiv K n i).symm g)))) : ℂ) = _
  rw [determinant_ofPlace]
  cases i <;> rfl

private theorem finite_eq_one_of_local_eq_one (g : AdelicGroupPoints K G)
    (hg : ∀ v : FinitePlace K, atPlace K G (.inr v) g = 1) :
    AdelicGroupPoints.finite K G g = 1 := by
  apply (GeneralLinearGroupPoints.finiteHomeomorph K n).injective
  rw [GeneralLinearGroupPoints.finiteHomeomorph_finite, map_one]
  apply FiniteAdelicGL.ext_localProjection
  intro v
  rw [map_one]
  have hv := adelicHomeomorph_atPlace K n (.inr v) g
  rw [hg, map_one] at hv
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact congrArg (fun z : FiniteLocalGL K n v => z.val i j) hv

/-- With trivial archimedean component the determinant character descends
through positive real and principal rational points. -/
theorem cyclicInductionAdelicDetCharacter_eq_one_on_positiveRational
    (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (hinf : χ.HasPrescribedInfinityComponent 1)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (inclusion : T.toGrp ⟶ G)
    (hT : IsSplitTorus T.toGrp) :
    positiveRationalSubgroup K G T inclusion ≤ (cyclicInductionAdelicDetCharacter K n χ hχ).ker := by
  apply sup_le
  · rintro _ ⟨a, ha, rfl⟩
    let b := positivePointMap K G T inclusion ⟨a, ha⟩
    have hb : AdelicGroupPoints.finite K G b = 1 :=
      finite_eq_one_of_local_eq_one K n b
        (fun v => atPlace_positivePointMap_finite K T inclusion hT v ⟨a, ha⟩)
    have hb' : ofInfinite K G (AdelicGroupPoints.infinite K G b) = b := by
      rw [ofInfinite_eq_pair, ← hb, pair_projections]
    change cyclicInductionAdelicDetCharacter K n χ hχ b = 1
    apply Circle.ext
    rw [← hb', cyclicInductionAdelicDetCharacter_val,
      GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite]
    change (χ.onIdeles (AdelicGL.determinant K n (AdelicGL.ofInfinite K n _)) : ℂ) = _
    rw [AdelicGL.determinant_ofInfinite]
    change (χ.atInfinity _ : ℂ) = _
    rw [show χ.atInfinity = 1 from hinf]
    rfl
  · rintro _ ⟨q, rfl⟩
    apply Circle.ext
    rw [cyclicInductionAdelicDetCharacter_val, GeneralLinearGroupPoints.adelicHomeomorph_rational,
      HeckeCharacter.adelicDeterminant_rational]
    rfl

/-- A norm-trivial character has trivial archimedean component when the
extension splits at every infinite completion. -/
theorem cyclicInduction_hasPrescribedInfinityComponent_one
    {L : Type v} [Field L] [NumberField L] [Algebra K L] (χ : HeckeCharacter K)
    (hχ : χ.IsTrivialOnNorm L) (σ : L ≃ₐ[K] L) (d : ℕ)
    (hs : ∀ w : InfinitePlace K, IsCyclicShiftSplit K L w.Completion σ d) :
    χ.HasPrescribedInfinityComponent 1 := by
  let : IsUnramifiedAtInfinitePlaces K L :=
    cyclicShiftSplitUnramifiedAtInfinity K L σ d hs
  exact hχ.hasPrescribedInfinityComponent_one

/-- The adelic determinant character is continuous, has the local determinant
components, and is trivial on positive rational points when the Hecke
character has trivial archimedean component. -/
def CyclicInductionAdelicDetCharacterStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) (χ : HeckeCharacter K) (hχ : χ.IsUnitary),
    let group := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
    let ω := cyclicInductionAdelicDetCharacter K n χ hχ
    Continuous ω ∧
      (∀ i g, ω (ofPlace K group i ((localGLEquiv K n i).symm g)) =
        cyclicInductionPlaceCharacter χ hχ i (GeneralLinear.determinant g)) ∧
      (χ.HasPrescribedInfinityComponent 1 →
        ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (inclusion : T.toGrp ⟶ group),
          IsSplitTorus T.toGrp → positiveRationalSubgroup K group T inclusion ≤ ω.ker)

theorem cyclicInductionAdelicDetCharacter_properties :
    CyclicInductionAdelicDetCharacterStatement.{u} := by
  intro K _ _ n χ hχ
  exact ⟨continuous_cyclicInductionAdelicDetCharacter K n χ hχ,
    cyclicInductionAdelicDetCharacter_ofPlace K n χ hχ,
    cyclicInductionAdelicDetCharacter_eq_one_on_positiveRational K n χ hχ⟩

end Langlands.TraceFormula
