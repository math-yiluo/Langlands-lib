import Langlands.TraceFormula.Ordinary.WeylCompact
import Langlands.TraceFormula.Ordinary.UnitaryNormalizer
import Langlands.Global.InfinitePlaceStandardLeviCompact
import Langlands.GroupScheme.Rational.StandardMinimalLeviMultiplication

/-! # Archimedean compact subgroups compatible with the Weyl equations -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation

open GroupScheme Global AdelicGroupPoints CoordinateCompactAssembly CoordinateCompactPatching
  InfinitePlaceGroupPoints CompactIwasawa

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

local notation "P₀" => Standard.parabolicScheme i ν ∅
local notation "M₀" => Standard.leviScheme i ν ∅
local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "j₀" => Standard.leviHom i ν ∅

/-- A maximal Iwasawa compact with representatives for the full local Levi normalizer. -/
def IsLeviNormalizerCompactAt (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (v : Place F) (K : Subgroup (PlaceGroupPoints F G v)) : Prop :=
  IsLocalIwasawaCompact ((Standard.parabolicScheme i ν ∅).affinePointsTarget
    (Standard.parabolicHom i ν ∅) (placeCompletion F v)) K ∧
  RepresentsNormalizer ((Standard.leviScheme i ν ∅).affinePointsTarget
    (Standard.leviHom i ν ∅) (placeCompletion F v)) K

include hG hi hν in
theorem isWeylCompactAt_of_leviNormalizer {v : Place F} {K : Subgroup (PlaceGroupPoints F G v)}
    (h : IsLeviNormalizerCompactAt i ν v K) : IsWeylCompactAt i ν v K := by
  refine ⟨h.1, fun n => h.2 _ ?_⟩
  let X := (algSpec (CommRingCat.of F)).obj (Opposite.op (placeCompletion F v))
  have he : atPlace F G v (rational F G (basePointEquiv n.val)) = G.constantPoint n.val X := by
    rw [rational_basePointEquiv]
    exact G.constantPoint_naturality n.val ((algSpec (CommRingCat.of F)).map
      (CommAlgCat.ofHom (adeleProjection F v)).op)
  rw [he]
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  change x ∈ (SubgroupFunctor.range j₀).carrier X ↔
    G.constantPoint n.val X * x * (G.constantPoint n.val X)⁻¹ ∈ (SubgroupFunctor.range j₀).carrier X
  rw [(Standard.isRepresentedBy_leviHom i ν ∅).2,
    standardLevi_empty_eq_torusCentralizer_of_generic i ν hG hi hν]
  have heq := torusCentralizer_comap_innerIso_normalizer i n
  conv_lhs => rw [← heq, SubgroupFunctor.mem_comap, comp_innerIso_hom]

local instance completionTopology {E : Type} [Field E]
    (H : GroupScheme (Spec (CommRingCat.of E))) (v : NumberField.InfinitePlace E) :
    TopologicalSpace ((completionBaseChange E H v).affinePoints
      (CommAlgCat.of v.Completion v.Completion)) :=
  (completionBaseChange E H v).affinePointsTopologicalSpace _

include hG hi hν in
set_option maxHeartbeats 1300000 in
/-- At every infinite place the compact can represent even the full local Levi normalizer. -/
theorem exists_infiniteLeviNormalizerCompact [IsAffine G.X.left]
    (v : NumberField.InfinitePlace F) : ∃ K, IsLeviNormalizerCompactAt i ν (.inl v) K := by
  let : IsRCLikeNormedField v.Completion := v.completion_isRCLikeNormedField
  let := IsRCLikeNormedField.rclike v.Completion
  let b := Spec.algebraMap F v.Completion
  let B := GroupScheme.baseChange b
  let Gv := completionBaseChange F G v
  let hGv := isConnectedReductive_completionBaseChange F G hG v
  let : IsAffineHom Gv.X.hom := hGv.isAffineHom
  let : IsAffine Gv.X.left := isAffine_of_isAffineHom Gv.X.hom
  let A := CommAlgCat.of v.Completion v.Completion
  let chi := CommGroupScheme.groupHom ν ≫ i
  let psi := Dynamic.baseChangeCocharacter b chi
  have hp : (Dynamic.parabolic psi).IsRepresentedBy (B.map p₀) := by
    rw [Dynamic.parabolic_baseChange, ← standardParabolic_empty_eq_dynamic_of_generic i ν hG hi hν]
    exact (Standard.isRepresentedBy_parabolicHom i ν ∅).baseChange b
  have hj : (Dynamic.centralizer psi).IsRepresentedBy (B.map j₀) := by
    rw [Dynamic.centralizer_baseChange, ← standardLevi_empty_eq_dynamic_of_generic i ν hG hi hν]
    exact (Standard.isRepresentedBy_leviHom i ν ∅).baseChange b
  obtain ⟨d, rho, _, e, hpair, hstar⟩ :=
    (show MatrixRepresentation.HasClosedStarRealization Gv from
      SelfAdjointRealization.connectedReductiveSelfAdjointRealizationStatement
        v.Completion Gv hGv).hasRCLikeDiagonalStarLeviRealization psi hp hj
  let U := rho.affineUnitarySubgroup (S := v.Completion)
  have hLocal := hpair.isLeviCompatibleDecomposition_affineUnitarySubgroup hstar
  have hW := representsNormalizer_unitary hpair hstar
  let eG := completionBaseChangeHomeomorph F G v
  have hComm {H : GroupScheme (Spec (CommRingCat.of F))} (j : H ⟶ G)
      (x : (B.obj H).affinePoints A) :
      H.affinePointsTarget j (CommAlgCat.of F v.Completion)
          ((affinePointsBaseChangeMulEquiv F v.Completion v.Completion H).symm x) =
        eG.symm ((B.obj H).affinePointsTarget (B.map j) A x) := by
    apply eG.injective
    rw [eG.apply_symm_apply]
    exact (affinePointsBaseChangeMulEquiv_target F v.Completion v.Completion j
      ((affinePointsBaseChangeMulEquiv F v.Completion v.Completion H).symm x)).trans
        (congrArg ((B.obj H).affinePointsTarget (B.map j) A) (MulEquiv.apply_symm_apply _ _))
  let eP := affinePointsBaseChangeMulEquiv F v.Completion v.Completion P₀
  let : IsClosedImmersion (j₀).hom.hom.left := Standard.isClosedSubgroup_leviHom i ν ∅
  let : IsAffine (M₀).X.left := isAffine_of_isAffineHom (j₀).hom.hom.left
  let eM := completionBaseChangeHomeomorph F M₀ v
  have hOriginal := hLocal.transport eP.symm eM.symm eG.symm (hComm p₀) (hComm j₀)
  refine ⟨U.map eG.symm.toMonoidHom, ⟨hOriginal.1, hOriginal.2.1⟩, ?_⟩
  exact hW.map eG.symm.toMulEquiv eM.symm.toMulEquiv (fun m => (hComm j₀ m).symm)

include hG hi hν in
theorem exists_infiniteWeylCompact [IsAffine G.X.left] (v : NumberField.InfinitePlace F) :
    ∃ K, IsWeylCompactAt i ν (.inl v) K := by
  obtain ⟨K, hK⟩ := exists_infiniteLeviNormalizerCompact hG hi hν v
  exact ⟨K, isWeylCompactAt_of_leviNormalizer hG hi hν hK⟩

end Langlands.TraceFormula.Ordinary.Truncation
