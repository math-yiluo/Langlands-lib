import Langlands.Stabilization.TwistedElliptic.ToralEvaluation
import Langlands.Endoscopy.LocalDuality.EllipticTorusProof
import Langlands.Endoscopy.Rigid.AnisotropicTorusH2
import Langlands.GroupScheme.Derived.SemisimplePerfectProof
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.Torus.CocharacterAnisotropy
import Langlands.GroupScheme.Torus.LatticeBaseInvariants
import Langlands.GroupScheme.GaloisPointRationalTower
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Reductive.CenterBaseChangeProof
import Langlands.Global.CompletionPadic

/-! # Primitives of central local two-cocycles in simply connected groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter NumberField
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.Neutralization

open Global GroupScheme Elliptic.AdelicLocalization Adelic
open Approximation (Level res lc onto)
open scoped Approximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 140000

variable {F : Type u} [Field F] [NumberField F]

open Endoscopy.LocalDuality GroupScheme.AlgebraicFundamentalGroup

private theorem elliptic (k L : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Field L] [Algebra k L] [IsSepClosure k L]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G) :
    ∃ a : Choice k G, IsEllipticChoice k L a := by
  obtain ⟨a⟩ := nonempty_choice k G hG
  obtain ⟨hAff, I, hI, P, hP, hred, hsep, ρ, hρo, hρ⟩ := scTorusRootDatum k L G hG a
  obtain ⟨w, hw, hcoc, hell⟩ :=
    EllipticWeylTwistProof.ellipticWeylTwist k L I _ _ P hred hsep ρ hρo
  have hsc : IsSimplyConnected a.cover := a.isCover.isSimplyConnectedCover.isSimplyConnected
  obtain ⟨n, hn, hncoc, hθ⟩ := NormalizerCocycleLift.normalizerCocycleLift k L a.cover
    hsc.isSemisimple.isConnectedReductive a.scTorus a.scInclusion a.scInclusion_isMaximalTorus
    I P hP ρ hρ w hw hcoc hell
  choose θ hθN hθ using hθ
  obtain ⟨b, e, he⟩ :=
    NormalizerCocycleRealizationReductionProof.normalizerCocycleRealizationReduction
      preimageTorusCentralizer k L G hG a n θ hn hncoc hθN
  refine ⟨b, fun ν hν => ?_⟩
  have h0 : e.symm ν = 0 := by
    refine hell _ fun σ => e.injective ?_
    have h := he σ⁻¹ (e.symm ν)
    rw [hθ σ⁻¹ _, inv_inv, LinearEquiv.apply_symm_apply, hν σ⁻¹] at h
    rwa [LinearEquiv.apply_symm_apply]
  simpa using congrArg e h0

private theorem anisotropic {k : Type u} [Field k] [CharZero k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsSimplyConnected G) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of k))) (s : S.toGrp ⟶ G),
      IsMaximalTorus s ∧ IsAnisotropic S.toGrp := by
  let E := AlgebraicClosure k
  obtain ⟨a,ha⟩ := elliptic k E G hG.isSemisimple.isConnectedReductive
  have hid : IsDerivedSubgroup (𝟙 G) :=
    ⟨(derivedSubgroup_total_admissible G).1,
      (SubgroupFunctor.range_id G).trans (semisimplePerfect k G hG.isSemisimple).symm⟩
  let e : a.derived ≅ G :=
    a.isCover.isDerivedSubgroup.isRepresentedBy.isoOfIsRepresentedBy hid.isRepresentedBy
  have hπ := a.isCover.isSimplyConnectedCover
  have : IsIso (a.covering ≫ e.hom) :=
    hG.central_isogeny_isIso _ _ hπ.isSimplyConnected.isSemisimple
      (hπ.isCentralIsogeny.comp_iso e)
  refine ⟨a.scTorus, _, a.scInclusion_isMaximalTorus.comp_iso (asIso (a.covering ≫ e.hom)),
    isAnisotropic_of_cocharacter_eq_zero _ ?_⟩
  intro ν
  apply cocharacterLattice.algebraBaseChange_injective k E a.scTorus
  rw [map_zero]
  exact ha _ (fun σ => cocharacterLattice.galoisRepresentation_baseChange k E a.scTorus σ ν)

open GaloisPointComparison Endoscopy.Rigid
open Langlands.AlgebraicGeometry.PointTopology

variable (v : FinPl F) (C : GroupScheme (Spec (CommRingCat.of F)))
local notation "p" => (Sum.inl v : Pl F)
local notation "k₁" => K F p
local notation "E₁" => Ω F p

private theorem central_change (z : (baseChanged F k₁ C).affinePoints (CommAlgCat.of k₁ E₁))
    (hz : coefficientBaseChangeEquiv F k₁ E₁ C z ∈ (center C).carrier _) :
    z ∈ (center (baseChanged F k₁ C)).carrier _ := by
  let q := ringTestRestrictScalarsIso F k₁ E₁
  let b := baseChangePointsEquiv (baseMap F k₁) C (ringTest k₁ E₁)
  have h := (center C).comp_mem q.hom hz
  change q.hom ≫ q.inv ≫ b z ∈ (center C).carrier _ at h
  rw [Iso.hom_inv_id_assoc] at h
  unfold baseChanged
  rw [center_baseChange, SubgroupFunctor.mem_baseChange]
  exact h

theorem local_smul_lc (hC : IsSimplyConnected C) (x : At p C) :
    IsLocallyConstant fun σ : Γ F p => σ • x := by
  let e := coefficientBaseChangeEquiv F k₁ E₁ C
  obtain ⟨y, rfl⟩ := e.surjective x
  have hG := (isSimplyConnectedFieldExtension F k₁ C hC).isSemisimple.isConnectedReductive
  have h := (AnisotropicTorusH2.isLocallyConstant_smul k₁ E₁ hG y).comp e
  have he : (fun σ : Γ F p => σ • e y) = e ∘ (fun σ : Γ F p => σ • y) :=
    funext fun σ => (coefficientBaseChangeEquiv_conjugate F k₁ E₁ C σ y).symm
  rwa [he]

/-- A central two-cocycle admits a locally constant primitive in the group,
by passage to an anisotropic maximal torus over the completion. -/
theorem central_primitive (hC : IsSimplyConnected C) (c : Γ F p → Γ F p → At p C)
    (hl : IsLocallyConstant (Function.uncurry c))
    (hz : ∀ σ τ, c σ τ ∈ (center C).carrier _)
    (hc : ∀ σ τ υ, σ • c τ υ * c σ (τ * υ) = c σ τ * c (σ * τ) υ) :
    ∃ n : Γ F p → At p C, IsLocallyConstant n ∧ ∀ σ τ, n σ * σ • n τ = n (σ * τ) * c σ τ := by
  let : ValuativeRel k₁ := (CompletionPadic.topologicalData v).valuativeRel
  let : TopologicalSpace k₁ := (CompletionPadic.topologicalData v).topology
  let : IsNonarchimedeanLocalField k₁ := (CompletionPadic.topologicalData v).localField
  let G := baseChanged F k₁ C
  have hG : IsSimplyConnected G := isSimplyConnectedFieldExtension F k₁ C hC
  obtain ⟨S,j,hj,hs⟩ := anisotropic G hG
  let e := coefficientBaseChangeEquiv F k₁ E₁ C
  let i := GroupScheme.affinePointsTarget S.toGrp j (CommAlgCat.of k₁ E₁)
  let m := e.toMonoidHom.comp i
  have hi : Function.Injective m := by
    have := hj.2.1.mono_overHom
    intro x y h
    exact (cancel_mono j.hom.hom).1 (e.injective h)
  have hm (σ : Γ F p) (x : GroupScheme.affinePoints S.toGrp (CommAlgCat.of k₁ E₁)) :
      m (σ • x) = σ • m x := by
    have h : i (σ • x) = σ • i x := Category.assoc _ x j.hom.hom
    exact (congrArg e h).trans (coefficientBaseChangeEquiv_conjugate F k₁ E₁ C σ (i x))
  have hex (σ τ : Γ F p) : ∃ x, m x = c σ τ := by
    obtain ⟨z,hz'⟩ := e.surjective (c σ τ)
    have hZ := central_change v C z (hz'.symm ▸ hz σ τ)
    have h : z ∈ (SubgroupFunctor.range j).carrier _ := by
      rw [← maximalTorusCentralizer k₁ G hG.isSemisimple.isConnectedReductive S j hj]
      exact fun W q x => hZ W q (x ≫ j.hom.hom)
    obtain ⟨x,hx⟩ := h
    exact ⟨x, (congrArg e (show i x = z from hx)).trans hz'⟩
  choose b hb using hex
  have hb' : IsTwoCocycle b := by
    constructor
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      filter_upwards [hl.eventually_eq x] with y hy
      apply hi
      rw [hb, hb]
      exact hy
    · intro σ τ υ
      apply hi
      rw [map_mul, map_mul, hm, hb, hb, hb, hb, hc]
  obtain ⟨n, hn, hn'⟩ := AnisotropicTorusH2.isTwoCoboundary_of_nonarchimedean k₁ E₁ S hj.1 hs hb'
  refine ⟨fun σ => m (n σ), hn.comp m, fun σ τ => ?_⟩
  beta_reduce
  rw [← hb, ← hm, ← map_mul, ← map_mul, hn']
  apply congrArg m
  rw [mul_comm (n σ), mul_assoc (σ • n τ), mul_left_comm (n (σ * τ)), mul_inv_cancel_left]

end Langlands.Stabilization.TwistedElliptic.Neutralization
