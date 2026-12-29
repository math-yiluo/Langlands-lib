import Langlands.GroupScheme.Reductive.AlmostAllPlacesQuasiSplitProof
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelUniqueProof
import Langlands.Stabilization.TwistedElliptic.OrbitalSignExistenceStatement
import Langlands.Stabilization.TwistedElliptic.OrbitalSignReduction
import Langlands.Stabilization.TwistedElliptic.AdelicEndpointLocalProof
import Langlands.Stabilization.TwistedElliptic.NeutralReductiveProof

/-! # Existence and translation invariance of the orbital sign via almost-everywhere quasi-splitness -/

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme

open Global

/-- A quasi-split group is isomorphic to the model of any of its quasi-split inner-form
presentations. Both are quasi-split étale inner forms of the model. -/
theorem QuasiSplitInnerForm.nonempty_iso_of_quasiSplit {K : Type u} [Field K]
    {H : GroupScheme (Spec (CommRingCat.of K))} (q : QuasiSplitInnerForm H)
    (hq : IsQuasiSplit H) : Nonempty (q.model ≅ H) := by
  have hπ := q.isAdjointQuotient
  exact (reductiveSemilocalQuasiSplitInnerForm K inferInstance q.model
    q.isQuasiSplit.isConnectedReductive.isReductive q.adjoint q.quotient hπ.isFppfQuotient
    hπ.innerAction hπ.innerAction_restrict).2 q.model H q.isQuasiSplit.isRelativeQuasiSplit
    (AutomorphicAction.IsEtaleInnerForm.refl _) hq.isRelativeQuasiSplit
    (q.isEtaleInnerForm_of_iso (Iso.refl H))

/-- At a quasi-split group the rank difference is zero. -/
theorem kottwitzRankSign_of_quasiSplit {K : Type u} [Field K]
    {H : GroupScheme (Spec (CommRingCat.of K))} (q : QuasiSplitInnerForm H)
    (hq : IsQuasiSplit H) : kottwitzRankSign q = 1 := by
  obtain ⟨e⟩ := q.nonempty_iso_of_quasiSplit hq
  rw [kottwitzRankSign, splitRank_eq_of_iso e, sub_self, zpow_zero]

/-- Finite support of the nonarchimedean Kottwitz signs for arbitrary local presentations. -/
theorem kottwitzRankSign_finite_support {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (qf : ∀ v : Global.FinitePlace F, QuasiSplitInnerForm (baseChangeField G (FiniteCompletion F v))) :
    {v | kottwitzRankSign (qf v) ≠ 1}.Finite := by
  apply eventually_cofinite.mp
  filter_upwards [(almostAllPlacesQuasiSplit F G hG).1] with v hv
  exact kottwitzRankSign_of_quasiSplit (qf v) hv

end Langlands.GroupScheme

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer GaloisPointComparison OrbitalSign

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Local sign existence and comparison outside a finite set with a rational neutral
centralizer suffice for a unique adelic sign. -/
theorem OrbitalSign.existsUnique_of_comparison (hG : IsConnectedReductive G)
    (θ : G ≅ G) (p : rationalPoints G) (hp : IsQuasiSemisimple θ p)
    (δ : AdelicGroupPoints F G) (hδ : IsLocallyQuasiSemisimple θ δ)
    (hiso : {v | ¬FiniteNeutralIso hG θ δ (adelicPoint p) v}.Finite) :
    ∃! e, HasSign θ δ e := by
  have hN := neutralReductive hG θ p hp
  have hbc := (adelicEndpointLocal hG θ p hp).1.2.1
  have hfin (a : Global.FinitePlace F → ℤˣ) (ha : ∀ v, finite θ δ v (a v)) :
      {v | a v ≠ 1}.Finite := by
    apply eventually_cofinite.mp
    filter_upwards [eventually_cofinite.mpr hiso, (almostAllPlacesQuasiSplit F _ hN).1] with v hv hq
    let : CharZero (FiniteCompletion F v) :=
      charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
    obtain ⟨j⟩ := hv
    obtain ⟨i⟩ := hbc v
    obtain ⟨_, _, _, q, hsign⟩ := ha v
    exact hsign.trans (kottwitzRankSign_of_quasiSplit q (hq.of_iso (j ≪≫ i.symm)))
  obtain ⟨e, he⟩ := exists_hasSign neutralReductive hG hδ hfin
  exact ⟨e, he, fun _ h => hasSign_unique quasiSplitInnerFormModelUnique hG h he⟩

/-- The sign exists uniquely on the diagonal and at every endpoint, and its value
is invariant under right translation of the stable coset. -/
theorem orbitalSignExistence : OrbitalSignExistenceStatement.{u} := by
  intro F _ _ G hG θ p hp
  obtain ⟨⟨hloc, _⟩, hend⟩ := adelicEndpointLocal hG θ p hp
  have endpoint (c : AdelicCoset (stableι hG θ p)) (δ : AdelicGroupPoints F G)
      (hδ : c.HasEndpoint θ p δ) : ∃! e, HasSign θ δ e :=
    existsUnique_of_comparison hG θ p hp δ (hend c δ hδ).1.1 (hend c δ hδ).1.2
  refine ⟨existsUnique_of_comparison hG θ p hp _ hloc ?_, ?_⟩
  · exact Set.finite_empty.subset fun _ h => (h ⟨Iso.refl _⟩).elim
  intro c δ hδ
  refine ⟨endpoint c δ hδ, ?_⟩
  intro g c' δ' ht hδ'
  obtain ⟨hf, hr⟩ := (hend c δ hδ).2 g c' δ' ht hδ'
  exact hasSign_eq_of_neutralIso quasiSplitInnerFormModelUnique hG
    (value_spec θ δ (endpoint c δ hδ).exists) (value_spec θ δ' (endpoint c' δ' hδ').exists) hf hr

end Langlands.Stabilization.TwistedElliptic
