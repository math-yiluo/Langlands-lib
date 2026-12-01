import Langlands.JacquetLanglands.LocalPartnerComponents
import Langlands.JacquetLanglands.LocalMatchingVia
import Langlands.TraceFormula.RationalLocalGeneralLinear
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.Global.FiniteCompletionLocalField

/-!
# Local centralizer isomorphisms for corresponding rational points

At a finite place where a central division algebra over a number field stays a division
algebra, corresponding rational points of `GL_n` and of the unit group have local components
whose centralizers are identified by an isomorphism that is compatible with the rational
centralizers and through which matching local functions match.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 2700000

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Polynomial
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.JacquetLanglands Langlands.CentralSimple
open FiniteAlgebraUnits.PlaceChart (placeChart)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

local notation "Z[" δ "]" => twistedCentralizer (MonoidHom.id _) δ

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
  {n : ℕ} (p : Langlands.Global.FinitePlace F)

set_option hygiene false in
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
set_option hygiene false in
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
set_option hygiene false in
local notation "K" => FiniteCompletion F p

local instance localRationalIsoMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance : ValuativeRel K := FiniteCompletion.valuativeRel p
local instance : IsNonarchimedeanLocalField K := FiniteCompletion.isNonarchimedeanLocalField p
local instance : CharZero K := Algebra.charZero_of_charZero F K
local instance : MeasurableSpace (GeneralLinear n K) := borel _
local instance : BorelSpace (GeneralLinear n K) := ⟨rfl⟩

/-- The local points of `GL_n` at a finite place, as invertible matrices over the
completion. -/
def finiteMatrixChart : PlaceGroupPoints F G (.inr p) ≃ₜ* GeneralLinear n K :=
  localGLHomeomorph F n (.inr p)

omit [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A] in
/-- The local matrix of a rational point is its image under the scalar extension. -/
theorem finiteMatrixChart_rational (z : RationalGroupPoints F G) :
    (finiteMatrixChart p (atPlace F G (.inr p) (rational F G z))).val =
      (GeneralLinearGroupPoints.rationalEquiv F n z).val.map (algebraMap F K) := by
  change (localGLEquiv F n (.inr p) (atPlace F G (.inr p) (rational F G z))).val = _
  rw [localGLEquiv_atPlace_rational F n (.inr p) z]
  rfl

variable {Δ : Type} [DivisionRing Δ] [Algebra K Δ] [FiniteDimensional K Δ]
  [Algebra.IsCentral K Δ] [TopologicalSpace Δ] [IsModuleTopology K Δ] [IsTopologicalRing Δ]

local instance : MeasurableSpace Δˣ := borel _
local instance : BorelSpace Δˣ := ⟨rfl⟩

omit [Algebra.IsCentral F A] [Algebra.IsCentral K Δ] [IsTopologicalRing Δ] in
/-- The chart of the local component of a rational unit is the chart of its scalar
extension. -/
theorem placeChart_rational (t : K ⊗[F] A ≃ₐ[K] Δ) (z' : RationalGroupPoints F D) :
    ((placeChart A p t (atPlace F D (.inr p) (rational F D z'))).val : Δ) =
      t (1 ⊗ₜ[F] (finiteAlgebraRationalUnit z' : A)) := by
  change t (finiteAlgebraPlaceUnitEquiv F A p (atPlace F D (.inr p) (rational F D z')) :
    K ⊗[F] A) = _
  rw [finiteAlgebraPlaceUnitEquiv_rational]

/-- For corresponding rational points, the centralizers of their local components at a
division place are identified by an isomorphism that sends the local component of `P(r)` to
that of `P(r')` for every polynomial `P`, and through which matching functions match. -/
theorem exists_localCentralizerIso (t : K ⊗[F] A ≃ₐ[K] Δ)
    (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D)
    (hcorr : Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r)
      (finiteAlgebraRationalUnit r'))
    (m : Measure (GeneralLinear n K)) (m' : Measure Δˣ) :
    ∃ Ψ : Z[finiteMatrixChart p (atPlace F G (.inr p) (rational F G r))] ≃ₜ*
        Z[placeChart A p t (atPlace F D (.inr p) (rational F D r'))],
      (∀ (P : F[X]) (z : RationalGroupPoints F G) (z' : RationalGroupPoints F D),
        (GeneralLinearGroupPoints.rationalEquiv F n z).val =
          aeval (GeneralLinearGroupPoints.rationalEquiv F n r).val P →
        (finiteAlgebraRationalUnit z' : A) = aeval (finiteAlgebraRationalUnit r' : A) P →
        ∀ hmem : finiteMatrixChart p (atPlace F G (.inr p) (rational F G z)) ∈
            Z[finiteMatrixChart p (atPlace F G (.inr p) (rational F G r))],
          (Ψ ⟨_, hmem⟩).val = placeChart A p t (atPlace F D (.inr p) (rational F D z'))) ∧
      ∀ (f : GeneralLinear n K → ℂ) (f' : Δˣ → ℂ), AreMatching m m' f f' →
        OrbitalMatchingVia (finiteMatrixChart p (atPlace F G (.inr p) (rational F G r)))
          (placeChart A p t (atPlace F D (.inr p) (rational F D r'))) Ψ m m' f f' := by
  let u₀ := finiteMatrixChart p (atPlace F G (.inr p) (rational F G r))
  let u₀' := placeChart A p t (atPlace F D (.inr p) (rational F D r'))
  have h : Corresponds K Δ u₀ u₀' :=
    corresponds_of_divisionChart t (GeneralLinearGroupPoints.rationalEquiv F n r)
      (finiteAlgebraRationalUnit r') u₀ u₀' (finiteMatrixChart_rational p r)
      (placeChart_rational p t r') hcorr.1.1 hcorr.2.2
  refine ⟨h.centralizerEquiv, ?_, ?_⟩
  · intro P z z' hz hz' hmem
    apply Units.ext
    rw [placeChart_rational, hz']
    exact h.centralizerEquiv_apply_rational_aeval t _ _ (finiteMatrixChart_rational p r)
      (placeChart_rational p t r') P ⟨_, hmem⟩ (by rw [finiteMatrixChart_rational, hz])
  · intro f f' hm
    exact (hm.2 u₀ u₀' h).orbitalMatchingVia h.centralizerEquiv h.centralizerEquiv_apply_self

end Langlands.TraceFormula
