import Langlands.Analysis.EigenimageRank
import Langlands.TraceFormula.TwistedDiscrete.CorootSectionSpan
import Langlands.Global.AdelicRelativeIwasawaHeight
import Langlands.Global.AdelicCharacteristicRegionCovering
import Langlands.Global.AdelicCuspidalTestAlgebra

/-! # Recovering face terms from coroot sections -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.RestrictionSplitCentre
open Langlands.Stabilization.Spectral Langlands.QuotientIntegration

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open ProperLevi

/-- Simultaneous interpolation of sections with a common scalar profile space.
The observation point and the height may both vary with the argument. -/
theorem exists_reconstruction_space {A B : Type*} (p : A → A) (b : A → B)
    (V : Submodule ℂ (A → ℂ)) (W : Submodule ℂ (B → ℂ))
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    ∃ S : Submodule ℂ (A → ℂ), FiniteDimensional ℂ S ∧
      Module.finrank ℂ S ≤ Module.finrank ℂ W * Module.finrank ℂ V ∧
      ∀ f : B → A → ℂ, (∀ t, f t ∈ V) → (∀ x, (fun t => f t x) ∈ W) →
        (fun x => f (b x) (p x)) ∈ S := by
  obtain ⟨t, e, he⟩ := EisensteinJet.exists_evaluationEquiv W.subtype W.injective_subtype
  let I := Fin (Module.finrank ℂ W)
  let atPoint (x : A) : (I → V) →ₗ[ℂ] (I → ℂ) :=
    LinearMap.pi fun j => ((LinearMap.proj (p x)).comp V.subtype).comp (LinearMap.proj j)
  let L : (I → V) →ₗ[ℂ] (A → ℂ) := LinearMap.pi fun x =>
    ((LinearMap.proj (b x)).comp W.subtype).comp (e.symm.toLinearMap.comp (atPoint x))
  refine ⟨LinearMap.range L, inferInstance, L.finrank_range_le.trans_eq ?_, fun f hV hW => ?_⟩
  · simp [Module.finrank_pi_fintype, I]
  · let u (j : I) : V := ⟨f (t j), hV _⟩
    refine ⟨u, ?_⟩
    funext x
    let w : W := ⟨fun y => f y (p x), hW (p x)⟩
    have hw : atPoint x u = e w := funext fun j => (he w j).symm
    change (e.symm (atPoint x u)).val (b x) = _
    rw [hw, LinearEquiv.symm_apply_apply]

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (𝓓 : InductionData F G) (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {n d : ℕ}
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "B" => (fam.relativeSimpleRoots J → ℝ)
variable {𝓓} {X : Fin n → smoothModel F 𝓓.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p J) 𝓓.K) (hI : IsIwasawaCompact (fam.p fam.bot) 𝓓.K)
local notation "p" => normOneEnd 𝓓.hG

/-- At a norm-one point, the full parabolic height has precisely the
relative coroot coordinates of the minimal height. -/
theorem corootHeight_normOne (g : A) (hg : g ∈ normOneSubgroup F G) :
    corootHeight fam J (fam.weightCoordinate J (fam.minimalHeight hI g)) = hK.height g := by
  have hm : fam.minimalHeight hI g ∈ fam.coroots.realCorootSpan :=
    ArthurTruncation.height_mem_realCorootSpan_of_normOne fam.connectedReductive fam.maximalSplit
      fam.coroots (fam.isIwasawaCompact_standardBot hI) fam.bijective_restrictToTorus_bot hg
  exact (fam.splitDual_eq_sum_relativeCoroot J hm).symm.trans (fam.splitDual_minimalHeight J hI g)

/-- A represented face term can be read off without any additional modulus
factor by observing its section at the projected point's own height. -/
theorem IsCuspidalFaceTerm.recover {s : ℝ} {ψ : A → ℂ}
    (hψ : IsCuspidalFaceTerm 𝓓 fam J X U s ψ) (g : A) :
    corootSection fam J hK ψ (fam.weightCoordinate J (fam.minimalHeight hI (p g))) (p g) = ψ g := by
  have hp : p g ∈ normOneSubgroup F G := (canonicalNormOneProjection 𝓓.hG g).property
  rw [corootSection, corootHeight_normOne fam J hK hI _ hp, heightSection_height]
  obtain ⟨_, f, _, hf, _, rfl⟩ := hψ
  obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection 𝓓.hG g
  have hc := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G a.property)
  have hm : a.val ∈ canonicalRationalSubgroup F G :=
    (le_sup_left : canonicalSubgroup F G ≤ canonicalRationalSubgroup F G) a.property
  let φ := evaluate F G f.val
  have hφ : (fun x => φ (x * a.val)) = φ := by
    funext x
    rw [hc x]
    exact hf.2.1 a.val hm x
  have he : p g * a.val = g := (hc _).trans ha.symm
  exact (congrArg (fun u => fam.constantTerm J u (p g)) hφ.symm).trans
    ((fam.constantTerm_mul_right J φ a.val (p g)).trans (congrArg _ he))

/-- A common scalar space of polynomial dimension for the normalized relative
profiles at a fixed level, including all eigenvalues in the window. -/
def HasPolynomialCorootModes (𝓓 : InductionData F G) (fam : StandardParabolicFamily F G)
    (J : StandardIndex F G fam.i fam.ν) (X : Fin n → smoothModel F 𝓓.d)
    (U : OpenSubgroup Hf) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
    ∃ W : Submodule ℂ ((fam.relativeSimpleRoots J → ℝ) → ℂ),
      FiniteDimensional ℂ W ∧ (Module.finrank ℂ W : ℝ) ≤ C * R ^ k ∧
      ∀ (s : ℝ) (ψ : A → ℂ), ‖(s : ℂ)‖ ≤ R → IsCuspidalFaceTerm 𝓓 fam J X U s ψ →
        relativeHeightModes fam J ψ ≤ W

variable {D : Finset (Fin n)}
set_option quotPrecheck false in
local notation "K∞" => 𝓓.K.comap (ofInfinite F G).toMonoidHom
local notation "Y" => InducingParabolic.ofStandard 𝓓 fam J hK

/-- The row rank at one face is bounded by the product of the height mode
count and the inducing section count. -/
theorem HasPolynomialCorootModes.rowSpan (hir : InducingRadialStatement)
    (hI : IsIwasawaCompact (fam.p fam.bot) 𝓓.K)
    (hM : ∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (𝓓.K.comap (AdelicGroupPoints.map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom))
    (hX : AdaptedFrame 𝓓.hsmooth K∞ X D) (hle : finiteLevel U ≤ 𝓓.K)
    (hU : IsCompact (U : Set Hf)) {v : Module.Basis (Fin d) ℝ B}
    (hv : CorootHeightEquation (D := 𝓓) X fam J hK v)
    (htrace : CanonicalDiscreteTraceClass (Y).r.isCompatible.levi.isConnectedReductive)
    (hmode : HasPolynomialCorootModes 𝓓 fam J X U) :
    HasPolynomialRowSpan (IsCuspidalFaceTerm 𝓓 fam J X U) := by
  obtain ⟨C, k, hC, hW⟩ := hmode
  obtain ⟨C', k', hC', hV⟩ := polynomial_coroot_sections fam J hK hir hI hM hX hle hU hv htrace
  refine ⟨C * C', mul_nonneg hC hC', k + k', ?_⟩
  intro R hR I _ s ψ hs hψ
  obtain ⟨W, _, hd, hw⟩ := hW R hR
  obtain ⟨V, _, hd', hv'⟩ := hV R hR
  obtain ⟨S, _, hr, hS⟩ := exists_reconstruction_space (p)
    (fun g => fam.weightCoordinate J (fam.minimalHeight hI (p g))) V W
  have hleS : Submodule.span ℂ (Set.range ψ) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have h := hS (corootSection fam J hK (ψ j)) (hv' _ _ (hs j) (hψ j))
      (fun g => hw _ _ (hs j) (hψ j) (corootSection_profile fam J hK (ψ j) g))
    simp only [IsCuspidalFaceTerm.recover fam J hK hI (hψ j)] at h
    exact h
  apply (Nat.cast_le.mpr ((Submodule.finrank_mono hleS).trans hr)).trans
  rw [Nat.cast_mul, pow_add, mul_mul_mul_comm C C']
  exact mul_le_mul hd hd' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hd)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
