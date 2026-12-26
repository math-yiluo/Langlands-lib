import Langlands.TraceFormula.TwistedDiscrete.RelativePacketPullbackStatement
import Langlands.TraceFormula.TwistedDiscrete.EisensteinPullbackProof
import Langlands.Global.AdelicRelativeWavePacketDescentProof
import Langlands.Global.AdelicCanonicalProbabilityMeasure
import Langlands.Global.LocalWavePacketParabolicIsoTransport
import Langlands.Global.AdelicIntertwiningAdjunctionQuotient
import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
import Langlands.Analysis.Meromorphic.RootFactorization
import Langlands.Analysis.Meromorphic.CoordinateGluing

/-! # Proof of the pullback of relative wave packets on the canonical quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.TraceFormula.TwistedDiscrete

open Global Global.AdelicGroupPoints Global.RestrictionSplitCentre GroupScheme ProperLevi
  Langlands.Analysis.Meromorphic

set_option autoImplicit false

section Parameters

variable {F : Type} [Field F] [NumberField F]
  {G P Q : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Restriction along `f : Q → P` carries relative real parameters of `p` to relative real
parameters of `q` when `f ≫ p = q ≫ σ` for an automorphism `σ` of `G`. -/
theorem realCharacterParameterPullback_mem_relativeParameterSpace
    {p : P ⟶ G} {q : Q ⟶ G} (f : Q ⟶ P) (σ : G ≅ G) (h : f ≫ p = q ≫ σ.hom)
    {x₀ : RealCharacterParameter F P} (hx₀ : x₀ ∈ relativeParameterSpace (F := F) p) :
    realCharacterParameterPullback f x₀ ∈ relativeParameterSpace (F := F) q := by
  simp only [relativeParameterSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.flip_apply] at hx₀ ⊢
  intro y hy
  have hx : map F P G p (map F Q P f y) ∈ canonicalSubgroup F G := by
    rw [map_map_eq_comp_apply, h, ← map_map_eq_comp_apply]
    exact map_mem_canonicalSubgroup σ hy
  have h₀ := hx₀ (map F Q P f y) hx
  rwa [characterLog_map, realParameterPairing_realCharacterDualMap] at h₀

/-- Restriction along an isomorphism `e : Q ≅ P` with `e ≫ p = q ≫ τ⁻¹` identifies the
relative real parameter spaces. -/
def relativeParameterRestrictEquiv {p : P ⟶ G} {q : Q ⟶ G} (e : Q ≅ P) (τ : G ≅ G)
    (h : e.hom ≫ p = q ≫ τ.inv) :
    relativeParameterSpace (F := F) p ≃ₗ[ℝ] relativeParameterSpace (F := F) q :=
  (realParameterRestrictIsoEquiv e).ofSubmodules _ _ (by
    have h' : e.inv ≫ q = p ≫ τ.hom := by
      rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact realCharacterParameterPullback_mem_relativeParameterSpace e.hom τ.symm h hx
    · intro hy
      refine ⟨(realParameterRestrictIsoEquiv e).symm y, ?_, LinearEquiv.apply_symm_apply _ _⟩
      exact realCharacterParameterPullback_mem_relativeParameterSpace e.inv τ h' hy)

theorem coe_relativeParameterRestrictEquiv {p : P ⟶ G} {q : Q ⟶ G} (e : Q ≅ P) (τ : G ≅ G)
    (h : e.hom ≫ p = q ≫ τ.inv) (x : relativeParameterSpace (F := F) p) :
    (relativeParameterRestrictEquiv e τ h x : RealCharacterParameter F Q) =
      realCharacterParameterPullback e.hom (x : RealCharacterParameter F P) :=
  rfl

theorem parameterRestrictIsoEquiv_symm_imaginaryParameter (e : Q ≅ P)
    (y : RealCharacterParameter F Q) :
    (parameterRestrictIsoEquiv e).symm (imaginaryParameter F Q y) =
      imaginaryParameter F P (realCharacterParameterPullback e.inv y) :=
  parameterRestrict_imaginaryParameter e.inv y

end Parameters

section Scalar

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

theorem coe_canonicalQuotientIso_eq (σ : G ≅ G) :
    ⇑(canonicalQuotientIso (F := F) σ) = canonicalQuotientMap σ := by
  funext z
  induction z using Quotient.inductionOn with
  | _ g => rfl

/-- For a connected reductive group the scalar transporting `canonicalMeasure` along an
automorphism is one, since the measure has finite positive total mass. -/
theorem map_canonicalMeasure_choose_eq_one (hG : IsConnectedReductive G) (σ : G ≅ G) :
    (map_canonicalMeasure (F := F) σ).choose = 1 := by
  have hmap := (map_canonicalMeasure (F := F) σ).choose_spec.2
  have := canonicalMeasure_isFiniteMeasure (F := F) hG
  have h₁ := congrArg (fun m : Measure (CanonicalQuotient F G) => m Set.univ) hmap
  rw [Measure.map_apply (measurable_canonicalQuotientMap σ) MeasurableSet.univ,
    Set.preimage_univ, Measure.smul_apply, smul_eq_mul] at h₁
  have h₂ := (ENNReal.mul_eq_right (canonicalMeasure_univ_pos (F := F) hG).ne'
    (measure_ne_top (canonicalMeasure F G) Set.univ)).mp h₁.symm
  exact_mod_cast h₂

/-- For a connected reductive group, `canonicalL2Iso` along an automorphism is composition with
the quotient identification, without normalizing scalar. -/
theorem coeFn_canonicalL2Iso (hG : IsConnectedReductive G) (σ : G ≅ G)
    (f : Lp ℂ 2 (canonicalMeasure F G)) :
    ⇑(canonicalL2Iso (F := F) σ f) =ᵐ[canonicalMeasure F G]
      fun z => f (canonicalQuotientIso σ z) := by
  have hspec := (map_canonicalMeasure (F := F) σ).choose_spec
  have hm : (canonicalMeasure F G).map (canonicalQuotientIso (F := F) σ) =
      ((map_canonicalMeasure (F := F) σ).choose : ℝ≥0∞) • canonicalMeasure F G := by
    rw [coe_canonicalQuotientIso_eq σ]
    exact hspec.2
  have h := NormalizedL2Pullback.coeFn_isometryEquiv (canonicalQuotientIso (F := F) σ)
    _ hspec.1.ne' hm f
  refine h.trans (Filter.Eventually.of_forall fun z => ?_)
  simp only [map_canonicalMeasure_choose_eq_one hG σ, NormalizedL2Pullback.normalization_one,
    one_smul]

/-- The quotient identification is null-class preserving. -/
theorem quasiMeasurePreserving_canonicalQuotientIso (σ : G ≅ G) :
    QuasiMeasurePreserving (canonicalQuotientIso (F := F) σ)
      (canonicalMeasure F G) (canonicalMeasure F G) := by
  have hspec := (map_canonicalMeasure (F := F) σ).choose_spec
  have hm : (canonicalMeasure F G).map (canonicalQuotientIso (F := F) σ) =
      ((map_canonicalMeasure (F := F) σ).choose : ℝ≥0∞) • canonicalMeasure F G := by
    rw [coe_canonicalQuotientIso_eq σ]
    exact hspec.2
  exact NormalizedL2Pullback.quasiMeasurePreserving _ _ hm

end Scalar

section Packets

variable {F : Type} [Field F] [NumberField F]
  {G M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
  {D D' : InductionData F G}

/-- Under the hypotheses of `RelativePacketPullbackStatement`, the pullback of a relative wave
packet of `X` is a relative wave packet of `Y`. -/
theorem isRelativeWavePacket_packetPullback (hE : EisensteinPullbackStatement)
    (X : InducingParabolic D M) (Y : InducingParabolic D' N)
    (τ : G ≅ G) (e : Y.P ≅ X.P) (he : e.hom ≫ X.p = Y.p ≫ τ.inv)
    (hK : ∀ g ∈ D'.K, AdelicGroupPoints.map F G G τ.inv g ∈ D.K)
    (χ : AdelicGroupPoints F G →* Circle)
    (hΓ : ∀ g ∈ canonicalRationalSubgroup F G, χ g = 1)
    (ν : relativeParameterSpace (F := F) Y.p)
    (hForm : ∀ v, X.IsForm v → Y.IsForm (shiftedSection Y.hK τ χ ν v))
    (hCone : ∀ R : ℝ, ∃ S : ℝ, ∀ lam : ComplexCharacterParameter F X.P,
      Y.r.IsRegularParameter Y.hA Y.hT S
        (parameterRestrict e.hom lam + imaginaryParameter F Y.P ν) →
      X.r.IsRegularParameter X.hA X.hT R lam)
    {Θ : AdelicGroupPoints F G → ℂ}
    (hΘ : IsRelativeWavePacket X.hK D.rho D.hsmooth D.hcalc X.iU X.l X.r X.hA X.hT Θ) :
    IsRelativeWavePacket Y.hK D'.rho D'.hsmooth D'.hcalc Y.iU Y.l Y.r Y.hA Y.hT
      (packetPullback τ χ Θ) := by
  obtain ⟨n, eX, k, v, c, E, DX, hv, hc, hI, hM, hR, rfl⟩ := hΘ
  set eY : (Fin n → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) Y.p :=
    eX.trans (relativeParameterRestrictEquiv e τ he) with heY
  set t : Fin n → ℝ := eY.symm ν with ht
  have hshift : ∀ x : Fin n → ℝ,
      (parameterRestrictIsoEquiv e).symm
          (imaginaryParameter F Y.P (eY x : RealCharacterParameter F Y.P) +
            -imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P)) =
        imaginaryParameter F X.P (eX (x - t) : RealCharacterParameter F X.P) := by
    intro x
    rw [← map_neg (imaginaryParameter F Y.P), ← map_add, ← sub_eq_add_neg,
      parameterRestrictIsoEquiv_symm_imaginaryParameter]
    congr 1
    have hν : (ν : RealCharacterParameter F Y.P) = (eY t : RealCharacterParameter F Y.P) := by
      rw [ht, LinearEquiv.apply_symm_apply]
    rw [hν, ← Submodule.coe_sub, ← map_sub, heY, LinearEquiv.trans_apply,
      coe_relativeParameterRestrictEquiv]
    exact (realParameterRestrictIsoEquiv e).symm_apply_apply _
  have hrat : ∀ x ∈ AdelicGroupPoints.rationalSubgroup F G, χ x = 1 := fun x hx =>
    hΓ x (Subgroup.mem_sup_right hx)
  have hvrat : ∀ j, ∀ x ∈ AdelicGroupPoints.rationalSubgroup F X.P, ∀ g,
      v j (map F X.P G X.p x * g) = v j g := by
    intro j x hx g
    have : IsIso (subgroupMultiplication X.l X.iU) := X.hMul
    exact (hv j).1.1 _ (mem_parabolicQuotientSubgroup_of_rational_range X.iU X.l X.hUR
      (map_mem_rationalSubgroup_of_hom X.p hx) ⟨x, rfl⟩) g
  refine ⟨n, eY, k, fun j => shiftedSection Y.hK τ χ ν (v j), fun j x => c j (x - t),
    fun j lam => packetPullback τ χ (E j ((parameterRestrictIsoEquiv e).symm
      (lam + -imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P)))),
    (fun lam => lam + -imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P)) ⁻¹'
      ((parameterRestrictIsoEquiv e).symm ⁻¹' DX),
    fun j => hForm _ (hv j), fun j => ?_, ?_, fun j g => ?_, fun j => ?_, ?_⟩
  · exact ⟨(hc j).1.comp (contDiff_id.sub contDiff_const),
      (hc j).2.comp_homeomorph (Homeomorph.subRight t)⟩
  · rintro _ ⟨y, rfl⟩
    show (parameterRestrictIsoEquiv e).symm (imaginaryParameter F Y.P y +
      -imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P)) ∈ DX
    rw [← map_neg (imaginaryParameter F Y.P), ← map_add,
      parameterRestrictIsoEquiv_symm_imaginaryParameter]
    exact hI ⟨_, rfl⟩
  · have h₁ := ((hM j (map F G G τ.inv g)).comp_linearEquiv
      (parameterRestrictIsoEquiv e).symm).comp_add_const
        (-imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P))
    convert h₁.mul_const' h₁.isOpenDenseInCoordinates (χ (map F G G τ.inv g) : ℂ) using 1
    funext lam
    exact mul_comm _ _
  · obtain ⟨R, hRj⟩ := hR j
    obtain ⟨S, hS⟩ := hCone R
    refine ⟨S, fun lam hlam => ?_⟩
    obtain ⟨lam₀, rfl⟩ : ∃ lam₀, parameterRestrict e.hom lam₀ +
        imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P) = lam :=
      ⟨(parameterRestrictIsoEquiv e).symm
          (lam + -imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P)), by
        show parameterRestrictIsoEquiv e ((parameterRestrictIsoEquiv e).symm
          (lam + -imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P))) + _ = lam
        rw [LinearEquiv.apply_symm_apply, neg_add_cancel_right]⟩
    have hlam₀ : (parameterRestrictIsoEquiv e).symm (parameterRestrict e.hom lam₀ +
        imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P) +
          -imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P)) = lam₀ := by
      rw [add_neg_cancel_right]
      exact (parameterRestrictIsoEquiv e).symm_apply_apply lam₀
    obtain ⟨-, -, -, h₄⟩ := hE X.hK Y.hK τ e he hK χ (ν : RealCharacterParameter F Y.P) lam₀ (v j)
    obtain ⟨-, -, h₅⟩ := h₄ hrat (hvrat j)
    show packetPullback τ χ (E j ((parameterRestrictIsoEquiv e).symm
      (parameterRestrict e.hom lam₀ +
        imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P) +
          -imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P)))) = _
    rw [hlam₀, hRj lam₀ (hS lam₀ hlam)]
    exact h₅.symm
  · funext g
    have hinv : (spectralMeasure n).IsAddRightInvariant := by
      unfold spectralMeasure
      infer_instance
    change (χ (map F G G τ.inv g) : ℂ) * ∫ x, ∑ j, c j x *
        E j (imaginaryParameter F X.P (eX x : RealCharacterParameter F X.P))
          (map F G G τ.inv g) ∂spectralMeasure n =
      ∫ x, ∑ j, c j (x - t) * ((χ (map F G G τ.inv g) : ℂ) *
        E j ((parameterRestrictIsoEquiv e).symm
          (imaginaryParameter F Y.P (eY x : RealCharacterParameter F Y.P) +
            -imaginaryParameter F Y.P (ν : RealCharacterParameter F Y.P)))
          (map F G G τ.inv g)) ∂spectralMeasure n
    simp_rw [hshift]
    have hint : ∫ x, (fun y => ∑ j, c j y * ((χ (map F G G τ.inv g) : ℂ) *
        E j (imaginaryParameter F X.P (eX y : RealCharacterParameter F X.P))
          (map F G G τ.inv g))) (x - t) ∂spectralMeasure n =
        ∫ x, (fun y => ∑ j, c j y * ((χ (map F G G τ.inv g) : ℂ) *
          E j (imaginaryParameter F X.P (eX y : RealCharacterParameter F X.P))
            (map F G G τ.inv g))) x ∂spectralMeasure n := by
      exact integral_sub_right_eq_self («μ» := spectralMeasure n)
        (fun y => ∑ j, c j y * ((χ (map F G G τ.inv g) : ℂ) *
          E j (imaginaryParameter F X.P (eX y : RealCharacterParameter F X.P))
            (map F G G τ.inv g))) t
    refine Eq.trans ?_ hint.symm
    rw [← integral_const_mul]
    congr 1
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end Packets

/-- The pointwise transport of Eisenstein series in `EisensteinPullbackStatement` implies the
transport of relative wave packets, of their almost-everywhere representatives and of their
closed spans in `RelativePacketPullbackStatement`. -/
theorem relativePacketPullback_of_eisensteinPullback (hE : EisensteinPullbackStatement) :
    RelativePacketPullbackStatement := by
  intro F _ _ G M N _ _ _ _ _ _ _ D D' X Y τ e he hK χ hχ hΓ ν hForm hCone U
  have := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.hG
  have hPacket : ∀ Θ, IsRelativeWavePacket X.hK D.rho D.hsmooth D.hcalc X.iU X.l X.r X.hA X.hT Θ →
      IsRelativeWavePacket Y.hK D'.rho D'.hsmooth D'.hcalc Y.iU Y.l Y.r Y.hA Y.hT
        (packetPullback τ χ Θ) := fun Θ hΘ =>
    isRelativeWavePacket_packetPullback hE X Y τ e he hK χ hΓ ν hForm hCone hΘ
  have hRep : ∀ Θ, IsRelativeWavePacket X.hK D.rho D.hsmooth D.hcalc X.iU X.l X.r X.hA X.hT Θ →
      ∀ f : Lp ℂ 2 (canonicalMeasure F G),
        ⇑f =ᵐ[canonicalMeasure F G] (fun z => Θ z.out) →
        ⇑(U f) =ᵐ[canonicalMeasure F G] fun z => packetPullback τ χ Θ z.out := by
    intro Θ hΘ f hf
    obtain ⟨-, hout⟩ := relativeWavePacketDescent F G X.P M X.U X.A X.p X.iU X.l X.a X.r
      X.hA X.hT D.hG X.hUR D.K X.hK D.rho D.hsmooth D.hcalc Θ hΘ
    have hqmp := quasiMeasurePreserving_canonicalQuotientIso (F := F) (G := G) τ.symm
    filter_upwards [coeFn_canonicalL2Iso D.hG τ.symm (quotientCharacterMultiplier
        (canonicalRationalSubgroup F G) χ hΓ (canonicalMeasure F G) hχ f),
      hqmp.ae_eq_comp (quotientCharacterMultiplier_coeFn (canonicalRationalSubgroup F G) χ hΓ
        (canonicalMeasure F G) hχ f),
      hqmp.ae_eq_comp hf] with z h₁ h₂ h₃
    have hz : canonicalQuotientIso (F := F) τ.symm z =
        LeftCosetSpace.mk (canonicalRationalSubgroup F G) (map F G G τ.inv z.out) := by
      rw [coe_canonicalQuotientIso_eq]
      exact congrArg (canonicalQuotientMap τ.symm) (Quotient.out_eq z).symm
    change canonicalL2Iso (F := F) τ.symm (quotientCharacterMultiplier
      (canonicalRationalSubgroup F G) χ hΓ (canonicalMeasure F G) hχ f) z = _
    simp only [Function.comp_apply] at h₂ h₃
    rw [h₁, h₂, h₃, hz, hout]
    rfl
  refine ⟨hPacket, hRep, fun f hf => ?_⟩
  have hle : parabolicSpectrum X.hK D.rho D.hsmooth D.hcalc X.iU X.l X.r X.hA X.hT ≤
      (parabolicSpectrum Y.hK D'.rho D'.hsmooth D'.hcalc Y.iU Y.l Y.r Y.hA Y.hT).comap
        U.toLinearEquiv.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · rw [Submodule.span_le]
      rintro g ⟨Θ, hΘ, hg⟩
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨_, hPacket Θ hΘ, hRep Θ hΘ g hg⟩)
    · exact (Submodule.isClosed_topologicalClosure _).preimage U.continuous
  exact hle hf

/-- Relative wave packets and their closed spans transport along the canonical unitary. -/
theorem relativePacketPullback : RelativePacketPullbackStatement :=
  relativePacketPullback_of_eisensteinPullback eisensteinPullback

end Langlands.TraceFormula.TwistedDiscrete
