import Langlands.JacquetLanglands.RationalMatchingParameters
import Langlands.Global.AdelicGroupRationalTopology
import Langlands.TraceFormula.DivisionAlgebraRationalConjugacy

/-!
# Partners of rational centralizer elements

Let `r` be a rational point of `GL_n` and `r'` a rational point of the unit group of a
central division algebra `A` that correspond. A rational norm-one point `c` of `GL_n` and a
rational norm-one point `c'` of the unit group are partners if they are the values `P(r)` and
`P(r')` of a common polynomial. Every rational element of the centralizer of `r` has a
partner in the centralizer of `r'`, and conversely.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 2700000

open CategoryTheory AlgebraicGeometry NumberField Polynomial
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.JacquetLanglands

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
  {n : ℕ}

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance rationalPartnersMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

/-- Rational norm-one points that are the values of a common polynomial at `r` and `r'`. -/
def RationalPartners (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D)
    (c : normOneSubgroup F G) (c' : normOneSubgroup F D) : Prop :=
  ∃ (P : F[X]) (z : RationalGroupPoints F G) (z' : RationalGroupPoints F D),
    c = rationalNormOne F G z ∧ c' = rationalNormOne F D z' ∧
      (GeneralLinearGroupPoints.rationalEquiv F n z).val =
        aeval (GeneralLinearGroupPoints.rationalEquiv F n r).val P ∧
      (finiteAlgebraRationalUnit z' : A) = aeval (finiteAlgebraRationalUnit r' : A) P

local notation "Z[" δ "]" => twistedCentralizer (MonoidHom.id _) δ

private theorem commute_of_mem_centralizer {X : Type*} [Group X] {δ c : X} (h : c ∈ Z[δ]) :
    c * δ = δ * c := by
  have h' : c⁻¹ * δ * c = δ := h
  calc c * δ = c * (c⁻¹ * δ * c) := by rw [h']
    _ = δ * c := by group

private theorem mem_centralizer_of_commute {X : Type*} [Group X] {δ c : X} (h : c * δ = δ * c) :
    c ∈ Z[δ] := by
  change c⁻¹ * δ * c = δ
  rw [mul_assoc, ← h]
  group

/-- Every rational element of the centralizer of `r` has a rational partner. -/
theorem exists_rationalPartner_of_split
    (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D)
    (hcorr : Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r)
      (finiteAlgebraRationalUnit r'))
    (c : Z[rationalNormOne F G r])
    (hc : c.val ∈ rationalNormOneSubgroup F G) :
    ∃ c' ∈ rationalNormOneSubgroup F D, RationalPartners r r' c.val c' := by
  obtain ⟨z, hz⟩ := hc
  have hcomm := commute_of_mem_centralizer c.property
  rw [← hz, ← map_mul, ← map_mul] at hcomm
  have hrat : z * r = r * z :=
    rational_injective F G (congrArg Subtype.val hcomm)
  let e := GeneralLinearGroupPoints.rationalEquiv F n
  have hmat : Commute (e z).val (e r).val := by
    have h := congrArg (fun x => (e x).val) hrat
    change (e z).val * (e r).val = (e r).val * (e z).val
    simpa only [map_mul, Units.val_mul] using h
  obtain ⟨P, u', hP, hP'⟩ := hcorr.exists_aeval_units_of_commute_split (e z) hmat
  let E : RationalGroupPoints F D ≃* Aˣ := finiteAlgebraRationalUnitEquiv F A
  let z' : RationalGroupPoints F D := E.symm u'
  have hz' : finiteAlgebraRationalUnit z' = u' := E.apply_symm_apply u'
  refine ⟨rationalNormOne F D z', ⟨z', rfl⟩, P, z, z', hz.symm, rfl, hP.symm, ?_⟩
  rw [hz']
  exact hP'.symm

/-- Every rational element of the centralizer of `r'` has a rational partner in the
centralizer of `r`. -/
theorem exists_rationalPartner_of_division
    (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D)
    (hcorr : Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r)
      (finiteAlgebraRationalUnit r'))
    (c' : Z[rationalNormOne F D r'])
    (hc' : c'.val ∈ rationalNormOneSubgroup F D) :
    ∃ c : Z[rationalNormOne F G r], c.val ∈ rationalNormOneSubgroup F G ∧
      RationalPartners r r' c.val c'.val := by
  obtain ⟨z', hz'⟩ := hc'
  have hcomm := commute_of_mem_centralizer c'.property
  rw [← hz', ← map_mul, ← map_mul] at hcomm
  have hrat : z' * r' = r' * z' :=
    rational_injective F D (congrArg Subtype.val hcomm)
  have hunit : Commute (finiteAlgebraRationalUnit z' : A) (finiteAlgebraRationalUnit r' : A) := by
    let E : RationalGroupPoints F D ≃* Aˣ := finiteAlgebraRationalUnitEquiv F A
    have h := congrArg (fun x => ((E x : Aˣ) : A)) hrat
    change ((E z' : Aˣ) : A) * ((E r' : Aˣ) : A) = ((E r' : Aˣ) : A) * ((E z' : Aˣ) : A)
    simpa only [map_mul, Units.val_mul] using h
  obtain ⟨P, u, hP, hP'⟩ :=
    hcorr.exists_aeval_units_of_commute_division (finiteAlgebraRationalUnit z') hunit
  let e := GeneralLinearGroupPoints.rationalEquiv F n
  let z := e.symm u
  have hz : e z = u := e.apply_symm_apply u
  have hzr : z * r = r * z := by
    apply e.injective
    apply Units.ext
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hz, ← hP]
    have hc : Commute (aeval (e r).val (X : F[X])) (aeval (e r).val P) :=
      (Polynomial.commute_X P).map (aeval (e r).val)
    rw [aeval_X] at hc
    exact hc.eq.symm
  have hmem : rationalNormOne F G z ∈ Z[rationalNormOne F G r] :=
    mem_centralizer_of_commute (by rw [← map_mul, ← map_mul, hzr])
  refine ⟨⟨rationalNormOne F G z, hmem⟩, ⟨z, rfl⟩, P, z, z', rfl, hz'.symm, ?_, hP'.symm⟩
  rw [hz]
  exact hP.symm

end Langlands.TraceFormula
