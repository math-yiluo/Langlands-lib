import Langlands.Automorphic.CanonicalRealizationLocalOccurrence
import Langlands.TraceFormula.DivisionAlgebraTraceHaar

/-! # Spherical isolation of a cuspidal canonical quotient summand -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Analysis Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GeneralLinearLocalChart Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Hecke OperatorDeterminantSlice

local instance generalLinearIsolationAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance generalLinearIsolationSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

set_option hygiene false in
local notation "Place" => Langlands.Global.FinitePlace F
set_option hygiene false in
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
set_option hygiene false in
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (r + 1))
set_option hygiene false in
local notation "L" => Lp ℂ 2 (canonicalMeasure F GLG)
set_option hygiene false in
local notation "π" => canonicalL2RightAction F GLG centralSplitTorusCharacter hGL
set_option hygiene false in
local notation "U" => integralOpenSubgroup F r
set_option hygiene false in
local notation "hU" => isCompact_integralOpenSubgroup F r
set_option hygiene false in
local notation "C" => SphericalTraceChart.ofGeneralLinear F r
set_option hygiene false in
local notation "e∞" => GeneralLinearGroupPoints.infiniteHomeomorph F (r + 1)

local instance generalLinearIsolationTotallyDisconnected (p : Place) :
    TotallyDisconnectedSpace (PlaceGroupPoints F GLG (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace F r p

set_option hygiene false in
local notation "GTrace" => RestrictedTraceSummand hGL U hU
  (localHaar F r) (archimedeanChartHaar e∞)

variable {V : Submodule ℂ L} [CompleteSpace V] (A : GTrace V)

/-- The charted character of a canonical `GL` summand acts on spherical vectors for
exactly the finite local action appearing in the discrete-spectrum isolation statement. -/
theorem RestrictedTraceSummand.hasSphericalHeckeCharacterOn_canonicalL2
    (p : Place) (hA : A.fixedDim p = 1) :
    HasSphericalHeckeCharacterOn (canonicalL2LocalAction F r p) V
      (A.sphericalCharacter hA (C p)) :=
  A.hasSphericalHeckeCharacterOn hA (C p)

local instance generalLinearIsolationRationalGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
local instance generalLinearIsolationContinuousGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
local instance generalLinearIsolationFiniteSmoothGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
local instance generalLinearIsolationFormsGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
local instance generalLinearIsolationStableGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions K n) := Submodule.addCommGroup _
local instance generalLinearIsolationRealizationGroup {K : Type} [Field K] [NumberField K] {n : ℕ}
    (R : OperatorRealization K n) : AddCommGroup R.Space := Submodule.addCommGroup _
local instance generalLinearIsolationLocalGroup {K : Type} [Field K] [NumberField K] {n : ℕ}
    {p : Langlands.Global.FinitePlace K} (R : LocalRealization K n p) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient F)] {S : CuspidalOperatorRealization F r}
  {χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ} {hχ : ∀ z, ‖(χ z : ℂ)‖ = 1}
  {hSχ : S.realization.HasCentralCharacter χ} {b : S.realization.UnitaryForm}
  {hb : ComputesBandInnerProduct S.realization b}
  (hcomp : HasCanonicalRealizationCompletion F r S χ hχ hSχ b hb)
  (P : CuspidalSpectralPresentation.{0, 0} S)
  (hP : ∀ p, (P.localComponent p).IsIrreducible)

include hcomp P hP in
/-- Identify a local factor of the cuspidal closure with the presented component
in the matrix completion. -/
theorem RestrictedTraceSummand.nonempty_equiv_presentedLocalFactor
    (hV : V = cuspidalRealizationClosure F r S) (p : Place) :
    Nonempty ((P.localComponent p).representation.Equiv
      ((A.ρ p).comp (matrixTraceChart (r := r) p).symm.toMonoidHom)) := by
  obtain ⟨e⟩ := canonicalPresentedLocalEquivOfIsotypy F r p hcomp P (hP p) (A.ρ p) (by
    intro W _ _ τ hs hi j hj hjP he
    exact A.localIsotypy p W τ hs hi j hj (hV.symm ▸ hjP) he)
  let c := matrixTraceChart (r := r) p
  have hleft : (localRealizationPlaceRepresentation (P.localComponent p)).comp
      c.symm.toMonoidHom = (P.localComponent p).representation := by
    apply MonoidHom.ext
    intro g
    change (P.localComponent p).representation (c (c.symm g)) =
      (P.localComponent p).representation g
    rw [c.apply_symm_apply]
  have h : Nonempty (Representation.Equiv
      ((localRealizationPlaceRepresentation (P.localComponent p)).comp c.symm.toMonoidHom)
      ((A.ρ p).comp c.symm.toMonoidHom)) :=
    ⟨CuspidalSupport.equivComp e c.symm.toMonoidHom⟩
  rwa [hleft] at h

include hcomp P hP in
/-- The canonical cuspidal closure and its realization carry the same spherical character
where the finite local factor of the closure has a fixed line. -/
theorem RestrictedTraceSummand.hasSphericalHeckeCharacterOn_realization
    (hV : V = cuspidalRealizationClosure F r S) (p : Place) (hA : A.fixedDim p = 1) :
    HasSphericalHeckeCharacterOn (S.realization.localRepresentation p) ⊤
      (A.sphericalCharacter hA (C p)) := by
  have hIso := canonicalPresentedLocalEquivOfIsotypy F r p hcomp P (hP p) (A.ρ p)
  obtain ⟨e⟩ := hIso (by
    intro W _ _ τ hs hi j hj hjP he
    exact A.localIsotypy p W τ hs hi j hj (hV.symm ▸ hjP) he)
  have hpos : 0 < A.fixedDim p := hA.symm ▸ Nat.one_pos
  have : Nontrivial (fixedVectors (A.ρ p) (U p).toSubgroup) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) hpos
  obtain ⟨y, hy⟩ := exists_ne (0 : fixedVectors (A.ρ p) (U p).toSubgroup)
  let eU := fixedVectorsEquiv e (U p).toSubgroup
  have hfix : ∃ x : fixedVectors (localRealizationPlaceRepresentation (P.localComponent p))
      (U p).toSubgroup, x ≠ 0 := ⟨eU.symm y, eU.symm.map_ne_zero_iff.mpr hy⟩
  have hchar : HasCornerCharacterOn (localHaar F r p) (U p) (hU p)
      (MonoidHom.comp π (ofPlace F GLG (.inr p))) (cuspidalRealizationClosure F r S)
      (A.character p hA) := by
    obtain ⟨⟨x, hxV, hx⟩, hc⟩ := A.hasCornerCharacterOn hA
    exact ⟨⟨x, hV ▸ hxV, hx⟩, fun a y hy => hc a y (hV.symm ▸ hy)⟩
  have hc := hasCanonicalRealizationCornerCharacter F r p hcomp P (localHaar F r p)
    (U p) (hU p) (A.character p hA) hchar hfix
  have ht := (C p).hasSphericalHeckeCharacterOn (hU p) hc
  let : TopologicalSpace (FiniteLocalGL F (r + 1) p) := canonicalTopology F r p
  let eGL := (localChart F r p).toMulEquiv
  have he : ((S.realization.localRepresentation p).comp eGL.toMonoidHom).comp
      eGL.symm.toMonoidHom = S.realization.localRepresentation p := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro x
    change S.realization.localRepresentation p (eGL (eGL.symm g)) x = _
    rw [eGL.apply_symm_apply]
  change HasSphericalHeckeCharacterOn
    (((S.realization.localRepresentation p).comp eGL.toMonoidHom).comp eGL.symm.toMonoidHom)
    ⊤ (A.sphericalCharacter hA (C p)) at ht
  rw [he] at ht
  exact ht

include hcomp P hP in
/-- The discrete-spectrum isolation statement singles out the canonical cuspidal subspace
in the spherical Hecke class of a summand realizing it. -/
theorem eq_cuspidalRealizationClosure_of_same_sphericalCharacters
    (hisolate : GeneralLinearDiscreteCuspidalHeckeIsolationStatement)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hV : V = cuspidalRealizationClosure F r S)
    {W : Submodule ℂ L} [CompleteSpace W] (B : GTrace W)
    (hW : IsIrreducibleSubrepresentation π W) (Ω : Finset Place)
    (ha : A.HasFixedLinesOutside Ω) (hb' : B.HasFixedLinesOutside Ω)
    (hχeq : ∀ p (hp : p ∉ Ω), B.sphericalCharacter (hb' p hp) (C p) =
      A.sphericalCharacter (ha p hp) (C p)) :
    W = cuspidalRealizationClosure F r S := by
  refine (hisolate F r S hS W hW Ω ?_).2
  intro p hp
  refine ⟨_, B.hasSphericalHeckeCharacterOn_canonicalL2 p (hb' p hp), ?_⟩
  rw [hχeq p hp]
  exact A.hasSphericalHeckeCharacterOn_realization hcomp P hP hV p (ha p hp)

omit [CompleteSpace V] in
include hcomp P hP in
/-- In an injectively indexed family of canonical summands, the spherical class
of the cuspidal closure has only its own index. -/
theorem eq_index_of_same_sphericalCharacters
    (hisolate : GeneralLinearDiscreteCuspidalHeckeIsolationStatement)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    {J : Type} {R : J → Submodule ℂ L} [∀ j, CompleteSpace (R j)]
    (B : ∀ j, GTrace (R j)) (hR : Function.Injective R)
    (hirr : ∀ j, IsIrreducibleSubrepresentation π (R j))
    (Ω : Finset Place)
    (j₀ : {j : J // (B j).HasFixedLinesOutside Ω})
    (h₀ : R j₀.1 = cuspidalRealizationClosure F r S)
    (j : {j : J // (B j).HasFixedLinesOutside Ω})
    (heq : ∀ p (hp : p ∉ Ω), (B j.1).sphericalCharacter (j.2 p hp) (C p) =
      (B j₀.1).sphericalCharacter (j₀.2 p hp) (C p)) :
    j = j₀ := by
  apply Subtype.ext
  apply hR
  exact (eq_cuspidalRealizationClosure_of_same_sphericalCharacters (B j₀.1)
    hcomp P hP hisolate hS h₀ (B j.1) (hirr j.1) Ω j₀.2 j.2 heq).trans h₀.symm

end Langlands.TraceFormula
