import Langlands.TraceFormula.Ordinary.WeylCompact
import Langlands.TraceFormula.Ordinary.WeylExtension
import Langlands.Global.FinitePlaceStandardLeviCompact
import Langlands.Geometry.Building.BruhatTitsAvailabilityProof
import Langlands.GroupScheme.Torus.WeylPointTransport
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Rational.StandardMinimalLeviStructure

/-! # Finite-place Iwasawa compacts with Weyl representatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation

open GroupScheme Global AdelicGroupPoints AdelicSiegelFactors FinitePlaceGroupPoints
  Geometry.Building BruhatTits Langlands.AlgebraicGeometry.PointTopology CompactIwasawa

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}

/-- A rational normalizer point viewed in the normalizer of the extended torus. -/
def localNormalizerPoint (hi : IsMaximalSplitTorus i) (k : Type) [Field k] [Algebra F k]
    (n : normalizerPoints i) :
    normalizerPoints (T := (CommGroupScheme.baseChange (Spec.algebraMap F k)).obj T)
      ((GroupScheme.baseChange (Spec.algebraMap F k)).map i) := by
  let b := Spec.algebraMap F k
  let U := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let : Mono ((GroupScheme.baseChange b).map i).hom.hom.left :=
    (hi.isSplitSubtorus.2.baseChange b).mono
  refine ⟨(baseChangePointsEquiv b G U).symm
    (G.constantPoint n.val ((Over.map b).obj U)), ?_⟩
  apply torusNormalizer_le_normalizerPoints
  rw [mem_torusNormalizer_baseChange_iff, MulEquiv.apply_symm_apply]
  exact (normalizerPointsRestrict i _ n).property

@[simp] theorem baseChangeMulEquiv_localNormalizerPoint (hi : IsMaximalSplitTorus i)
    (v : Global.FinitePlace F) (n : normalizerPoints i) :
    baseChangeMulEquiv F G v (localNormalizerPoint hi (FiniteCompletion F v) n).val =
      atPlace F G (.inr v) (rational F G (basePointEquiv n.val)) := by
  let b := Spec.algebraMap F (FiniteCompletion F v)
  let U := Over.mk (𝟙 (Spec (CommRingCat.of (FiniteCompletion F v))))
  let e : Over.mk b ≅ (Over.map b).obj U := Over.isoMk (Iso.refl _) (by simp [U])
  change e.hom ≫ baseChangePointsEquiv b G U ((baseChangePointsEquiv b G U).symm _) = _
  rw [MulEquiv.apply_symm_apply, constantPoint_naturality, rational_basePointEquiv]
  exact (G.constantPoint_naturality n.val ((algSpec (CommRingCat.of F)).map
    (CommAlgCat.ofHom (adeleProjection F (.inr v))).op)).symm

local instance pointTopology {k : Type} [Field k] [TopologicalSpace k]
    (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffine H.X.left] :
    TopologicalSpace (rationalPoints H) := rationalPointTopology k H.X

set_option maxHeartbeats 1800000 in
/-- A special vertex for a maximal split torus extending the initial one gives a
maximal compact with both the parabolic decomposition and the normalizer property. -/
theorem exists_finiteWeylCompact [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {ν : cocharacterLattice T}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (v : Global.FinitePlace F) : ∃ K, IsWeylCompactAt i ν (.inr v) K := by
  obtain ⟨D, hD⟩ := bruhatTitsAvailability.{0}
  let k := FiniteCompletion F v
  let : ValuativeRel k := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField k := FiniteCompletion.isNonarchimedeanLocalField v
  let b := Spec.algebraMap F k
  let C := GroupScheme.baseChange b
  let Gv := baseChangedGroup F G v
  let hGv := baseChanged_isConnectedReductive F G hG v
  let : IsAffineHom Gv.X.hom := hGv.isAffineHom
  let : IsAffine Gv.X.left := isAffine_of_isAffineHom Gv.X.hom
  let : Smooth Gv.X.hom := hGv.smooth
  let : LocallyOfFiniteType Gv.X.hom := inferInstance
  let Tv := (CommGroupScheme.baseChange b).obj T
  have hTv : IsSplitSubtorus (T := Tv) (C.map i) :=
    ⟨hi.isSplitSubtorus.1.baseChange b, hi.isSplitSubtorus.2.baseChange b⟩
  obtain ⟨S, s, hs, f, hf⟩ := exists_maximalSplitTorus_extension (T := Tv) Gv (C.map i) hTv
  obtain ⟨D', hD', hS, hs'⟩ := SpecialCompact.validAssignmentTorusRebasing D hD k Gv hGv S s hs
  let B := (D'.datum k Gv hGv).base
  subst S
  have hsEq : B.i = s := eq_of_heq hs'
  subst s
  let : Mono B.i.hom.hom.left := B.isMaximalSplitTorus.isSplitSubtorus.mono
  obtain ⟨nu, hnu⟩ := B.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter B.i
  have hAvail := hD'.isAvailableFor (F := k) (G := Gv) (hG := hGv)
  obtain ⟨x, hx⟩ := SpecialCompact.availableSpecialVertexExistence k Gv hGv D' hAvail
  let K := B.apartment.specialCompactSubgroup x
  have hIwas := ((Iwasawa.availableIwasawa k Gv hGv D' hAvail nu hnu).1 x hx)
  have hK : SpecialCompact.HasWeylRepresentatives B.i K := by
    intro w
    have hA := hAvail.satisfiesPartialBuildingAxioms
    obtain ⟨m, hm, hmw⟩ := SpecialCompact.WeylRepresentatives.special_parahoric_normalizer_surjective
      B hA.apartmentAxioms hA.hasZeroFixerGenerators
      (rootRankOneFactorization k Gv hGv B.S B.i B.isMaximalSplitTorus) nu hnu hx.1 w
    exact ⟨m, hIwas.2.1 hm, hmw⟩
  let eG := baseChangeContinuousMulEquiv F G v
  let p := Standard.parabolicHom i ν ∅
  let j := Standard.leviHom i ν ∅
  obtain ⟨_, _, _, _, hp, _, _, hlevi, _⟩ := exists_siegelAlgebraicSetup_of_generic F i ν hG hi hν
  have hp₀ := baseChange_isParabolicSubgroup F G hG p hp.1 v
  have hK₀ := hIwas.2.2.2.isLocalIwasawaCompact (C.map p) (hIwas.2.2.1.1 _ _ hp₀)
  refine ⟨K.map eG.toMonoidHom,
    hK₀.map eG (baseChangeMulEquiv F _ v) (baseChangeMulEquiv_map F G p v), ?_⟩
  intro n
  have hZ : (torusCentralizer (T := Tv) (C.map i)).IsRepresentedBy (C.map j) := by
    rw [torusCentralizer_baseChange, ← hlevi]
    exact (Standard.isRepresentedBy_leviHom i ν ∅).baseChange b
  have hM := baseChanged_isConnectedReductive F _ (Standard.isConnectedReductive_emptyLevi i ν hG hi hν) v
  obtain ⟨m, hm⟩ := weyl_factor_of_extension B.isMaximalSplitTorus f hf hM
    ((Standard.isClosedSubgroup_leviHom i ν ∅).baseChange b) hZ K hK (localNormalizerPoint hi k n)
  refine ⟨baseChangeMulEquiv F _ v m, _, hm, ?_⟩
  change baseChangeMulEquiv F G v (_ * _) = _
  rw [map_mul, map_inv, baseChangeMulEquiv_map, baseChangeMulEquiv_localNormalizerPoint]
  rfl

end Langlands.TraceFormula.Ordinary.Truncation
