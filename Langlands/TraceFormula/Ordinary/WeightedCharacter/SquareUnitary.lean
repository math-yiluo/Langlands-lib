import Langlands.TraceFormula.Ordinary.WeightedCharacter.StandardUnitary
import Langlands.TraceFormula.Ordinary.WeightedCharacter.AdaptedCompact
import Langlands.TraceFormula.Ordinary.WeightedCharacter.FixedPoleProduct

/-! # Ambient invariance of unitary normalization for square-integrable induction -/

noncomputable section

set_option maxHeartbeats 6400000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u uV

open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily Haar
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open OppositeIntertwiningHermitianAdjunction OppositeIntertwiningDualAdjunction
open DynamicOppositeHermitianAdjunctionProof DynamicOppositeDualAdjunctionProof
open DynamicOppositeContragredientDomain DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicCommonLeviPairDual DynamicCommonLeviPairNormIdentity DynamicCommonLeviPairPoleClearing
open DynamicCommonLeviContinuation

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  Langlands.Plancherel.hermitianAdjunctionPointMeasurable
  Langlands.Plancherel.hermitianAdjunctionPointBorel
open DynamicCommonLeviPairPoleData
attribute [local instance] pairDataLeviMeasurable pairDataLeviBorel pairDataLeviLocallyCompact
  pairDataLeviSecondCountable pairDataRadicalMeasurable pairDataRadicalBorel
  pairDataRadicalLocallyCompact pairDataRadicalSecondCountable pairDataIntersectionMeasurable
  pairDataIntersectionBorel pairDataQuotientMeasurable pairDataQuotientBorel

open ActualConjugateLeviCoherence (LeviNormalization)


universe v w t

attribute [local instance] fixedPoleTopology in
/-- A torus normalization with an ambient-invariant pole product, unit and
normalized isometries. The invariance of the isometries holds for every
balanced realization using this fraction and these continuations. -/
def FixedNormalization {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (f : H ⟶ G)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {Ω Ω' : Set (unramifiedCharacters (fun a => (rationalNormCharacters H a).toMul))}
    (J : Ω → V →ₗ[ℂ] W) (J' : Ω' → W →ₗ[ℂ] V)
    (q m d : unramifiedRegularFunctions (fun a => (rationalNormCharacters H a).toMul)) : Prop :=
  let z := unitaryToUnramified H
  let σ := fun y => m.val (z y) / d.val (z y)
  TorusNormalization.{t} z J J' q m d ∧
  (∀ x y, q.val (rationalUnramifiedCharacterRestrict f x * y) = q.val y) ∧
  (∀ x y, σ (rationalUnitaryUnramifiedCharacterRestrict f x * y) = σ y) ∧
  ∀ A B U, ClearedFamily z q J A → ClearedFamily z q J' B →
    BalancedUnitary.{_,v,w,t} σ A B U →
    ∀ x y, U (rationalUnitaryUnramifiedCharacterRestrict f x * y) = U y

namespace OppositeCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (C : OppositeCompact χ)
  (hG : IsConnectedReductive G) (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (S : C.Data hG A) (b : InvariantPositiveForm A.representation)

local notation "L" => parameterScheme χ
local notation "R" => unramifiedRegularFunctions (normCharacters χ)

/-- An ambient-invariant global normalization with the inverse canonical
composite scalar of the opposite pair. -/
def UnitaryNormalization : Prop :=
  ∃ (qs : List (RationalUnitaryBasisPole L)) (m d : R),
    let q := rationalUnitaryPoleProduct L qs
    algebraMap R _ (q ^ 2 * m) / algebraMap R _ d = S.scalar⁻¹ ∧
    FixedNormalization.{u,_,_,t} (Dynamic.Affine.centralizerHom χ)
      (C.forward hG A S b) (C.reverse hG A S b) q m d

end OppositeCompact

/-- Every adapted compact model of a square-integrable irreducible Levi
representation admits an ambient-invariant normalization on the unitary torus. -/
def SquareUnitaryStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (_D : LeviNormalization χ A),
    Nonempty (OppositeCompact χ) ∧ ∀ C : OppositeCompact χ,
      Nonempty (C.Data hG A) ∧ Nonempty (InvariantPositiveForm A.representation) ∧
        ∀ (S : C.Data hG A) (b : InvariantPositiveForm A.representation),
          OppositeCompact.UnitaryNormalization.{u,uV,t} C hG A S b

end Langlands.TraceFormula.Ordinary.WeightedCharacter
