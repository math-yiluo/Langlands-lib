import Langlands.TraceFormula.Ordinary.OutsideSmoothDescent
import Langlands.TraceFormula.Ordinary.OutsideSplitInduction
import Langlands.TraceFormula.TwistedParabolic.SpecialLinearTwoBorelProof
import Langlands.GroupScheme.SimplyConnected.SpecialLinearTitsCocycleReindex
import Langlands.GroupScheme.SpecialLinearPointTopology
import Langlands.Global.ReductiveInfiniteAdelicManifold

/-! # The diagonal inducing torus of split SL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Opposite Langlands.GMFamily
open scoped CategoryTheory.MonObj RealInnerProductSpace NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.SpecialLinear.FinSucc

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

open Local.ConstantTerm InducingKernel OutsideSplitting

universe w

namespace Upper

variable (F : Type) [Field F] [NumberField F]

local notation "R₀" => CommRingCat.of F
local notation "A₀" => CommAlgCat.of F (Adeles F)

abbrev ambientGroup := SpecialLinear.groupScheme (Fin 2) R₀

omit [NumberField F] in
theorem reductive_ambient : IsConnectedReductive (ambientGroup F) :=
  SpecialLinear.isConnectedReductive F (Fin 2) 0

scoped instance affine_ambient : IsAffine (ambientGroup F).X.left :=
  (reductive_ambient F).affineScheme

scoped instance finite_ambient : LocallyOfFiniteType (ambientGroup F).X.hom := by
  let := (reductive_ambient F).smooth
  infer_instance

/-- The diagonal torus in the one-coordinate convention of `SplitDual`. -/
def diagonal : group F ⟶ ambientGroup F :=
  (splitTorus.reindexIso (Spec R₀) (Equiv.ofUnique Unit (ULift (Fin 1)))).hom ≫
    diagonalTorus 1 R₀

/-- The adelic matrix of a point of the ambient special linear group. -/
def matrix : AdelicGroupPoints F (ambientGroup F) ≃* Matrix.SpecialLinearGroup (Fin 2) (Adeles F) :=
  SpecialLinear.affinePointsEquiv (Fin 2) R₀ A₀

theorem continuous_matrix : Continuous (matrix F) :=
  SpecialLinear.continuous_affinePointsEquiv (Fin 2) R₀ A₀

abbrev embed := AdelicGroupPoints.map F (group F) (ambientGroup F) (diagonal F)

set_option maxHeartbeats 900000 in
theorem matrix_embed (m : AdelicGroupPoints F (group F)) :
    (matrix F (embed F m)).val =
      !![(adelicCoordinate F m : Adeles F), 0; 0, (↑((adelicCoordinate F m)⁻¹) : Adeles F)] := by
  let e := Equiv.ofUnique Unit (ULift (Fin 1))
  let j := (splitTorus.reindexIso (Spec R₀) e).hom
  let t := (group F).affinePointsTarget j A₀ m
  have ht : GeneralLinear.torusCoords (R := R₀) (A := Adeles F) (n := Fin 1) t =
      fun _ => adelicCoordinate F m := by
    rw [← units_map_pointsEquiv_eq_torusCoords]
    funext c
    dsimp only [t, j, Langlands.GroupScheme.affinePointsTarget_apply]
    rw [splitTorus.pointsEquiv_reindexIso_hom]
    rw [Corepresented.affineSectionsIso_hom_ringHom (R := R₀) A₀]
    rfl
  have hm := affinePointsEquiv_diagonalTorus_inclusion (n := 1) (R := R₀) (A := Adeles F) t
  rw [Grp.comp_hom_hom, ← Category.assoc, affinePointsEquiv_inclusion, ht] at hm
  have h := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (Adeles F) => g.val) hm
  have he : embed F m = t ≫ (diagonalTorus 1 R₀).hom.hom := by
    change m ≫ (j ≫ diagonalTorus 1 R₀).hom.hom = _
    simp only [Grp.comp_hom_hom, ← Category.assoc, t, Langlands.GroupScheme.affinePointsTarget_apply]
  rw [he]
  change (matrix F (t ≫ (diagonalTorus 1 R₀).hom.hom)).val = _ at h
  rw [h, GeneralLinear.coe_diagonalTorusUnits]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [TwistedParabolic.SpecialLinearTwoBorel.torusEntry_const, weightCoord_apply]

/-- The positive density of weight one for the upper chamber. -/
def density : C(AdelicGroupPoints F (group F), ℂ) := heightDensity F (generator F) 1

theorem density_eq (m : AdelicGroupPoints F (group F)) :
    density F m = (((IdeleAbsoluteValue.full F (adelicCoordinate F m) : ℝ≥0) : ℝ) : ℂ) := by
  change (Real.exp (1 * heightChart F (characterLog F (group F) m)) : ℂ) = _
  rw [one_mul, heightChart_log, Real.exp_log (IdeleAbsoluteValue.full_pos _ _)]

end Upper

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
