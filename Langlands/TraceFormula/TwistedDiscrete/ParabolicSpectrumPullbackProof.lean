import Langlands.TraceFormula.TwistedDiscrete.ParabolicSpectrumPullbackStatement
import Langlands.TraceFormula.TwistedDiscrete.RelativePacketPullbackProof
import Langlands.TraceFormula.TwistedDiscrete.InducingFormPullbackProof
import Langlands.Global.AdelicEisensteinRegularityPresentationComparison
import Langlands.Global.AdelicEisensteinLineContinuation

/-! # Transport of relative packets and parabolic spectra by an automorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

open Global Global.AdelicGroupPoints Global.RestrictionSplitCentre GroupScheme ProperLevi

set_option autoImplicit false

namespace SpectrumPullback

section Cone

variable {F : Type} [Field F] [NumberField F]
  {G M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
  {D D' : InductionData F G}

/-- Regularity cones of two inducing parabolics identified through an automorphism are
cofinal in each other, uniformly in an added imaginary parameter. -/
theorem regular_cone (X : InducingParabolic D M) (Y : InducingParabolic D' N)
    (τ : G ≅ G) (e : Y.P ≅ X.P) (m : N ≅ M)
    (hp : e.hom ≫ X.p = Y.p ≫ τ.inv) (hl : Y.l ≫ e.hom = m.hom ≫ X.l) (R : ℝ) :
    ∃ S : ℝ, ∀ (lam : ComplexCharacterParameter F X.P) (ν : RealCharacterParameter F Y.P),
      Y.r.IsRegularParameter Y.hA Y.hT S
        (parameterRestrict e.hom lam + imaginaryParameter F Y.P ν) →
      X.r.IsRegularParameter X.hA X.hT R lam := by
  let r₂ := Y.r.compAmbientIso τ.symm
  have : Mono r₂.data.i.hom.hom.left := by
    let : IsIso τ.symm.hom.hom.hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso τ.symm)).hom)
    change Mono (Y.r.data.i.hom.hom.left ≫ τ.symm.hom.hom.hom.left)
    infer_instance
  let : Fintype (relativeWeylGroup r₂.data.i) :=
    @Fintype.ofFinite _ (D.hG.finite_relativeWeylGroup _ r₂.isCompatible.maximalSplit)
  have : Mono (CommGroupScheme.groupHom r₂.data.f).hom.hom.left :=
    inferInstanceAs (Mono (CommGroupScheme.groupHom Y.r.data.f).hom.hom.left)
  have hP : SubgroupFunctor.range X.p = SubgroupFunctor.range (Y.p ≫ τ.symm.hom) := by
    rw [← SubgroupFunctor.range_iso_comp e X.p, hp]
    rfl
  have hM : SubgroupFunctor.range (X.l ≫ X.p) =
      SubgroupFunctor.range (Y.l ≫ Y.p ≫ τ.symm.hom) := by
    rw [← SubgroupFunctor.range_iso_comp m (X.l ≫ X.p)]
    congr 1
    change m.hom ≫ X.l ≫ X.p = Y.l ≫ Y.p ≫ τ.inv
    rw [← Category.assoc, ← hl, Category.assoc, hp]
  obtain ⟨S, hS⟩ := rootPresentationRegularityComparison F G X.P M Y.P N X.A Y.A
    X.p X.l X.a X.r (Y.p ≫ τ.symm.hom) Y.l Y.a r₂ X.hA X.hT Y.hA Y.hT D.hG e.hom hp hP hM R
  refine ⟨S, fun lam ν h => hS lam ?_⟩
  rw [EisensteinLine.isRegularParameter_add_imaginaryParameter] at h
  exact (eisensteinRegularityAmbientTransport F G G Y.P N Y.A Y.p Y.l Y.a Y.r τ.symm
    Y.hA Y.hT S (parameterRestrict e.hom lam)).mpr h

end Cone

section Points

variable {F : Type} [Field F] [NumberField F] {G Q : GroupScheme (Spec (CommRingCat.of F))}

theorem map_inv_map (τ : G ≅ G) (g : AdelicGroupPoints F G) :
    AdelicGroupPoints.map F G G τ.inv (AdelicGroupPoints.map F G G τ.hom g) = g := by
  rw [← map_comp_apply_of_hom, Iso.hom_inv_id]
  exact Category.comp_id g

/-- With zero shift the shifted section is the twisted pullback itself. -/
theorem shiftedSection_zero [IsAffine G.X.left] [IsAffine Q.X.left]
    {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {L : Subgroup (AdelicGroupPoints F G)}
    (hL : IsIwasawaCompact q L) (τ : G ≅ G) (χ : AdelicGroupPoints F G →* Circle) :
    shiftedSection hL τ χ 0 = packetPullback τ χ := by
  apply LinearMap.ext
  intro v
  funext g
  change packetPullback τ χ v g / hL.heightPower (imaginaryParameter F Q 0) g =
    packetPullback τ χ v g
  simp only [map_zero, IsIwasawaCompact.heightPower, LinearMap.zero_apply, Complex.exp_zero,
    div_one]

/-- Twisted pullback by `τ` followed by twisted pullback by `τ⁻¹` with a character `ψ`
satisfying `ψ(τ g) χ(g) = 1` is the identity. -/
theorem packetPullback_symm_packetPullback (τ : G ≅ G) (χ ψ : AdelicGroupPoints F G →* Circle)
    (hψ : ∀ g, ψ (AdelicGroupPoints.map F G G τ.hom g) * χ g = 1)
    (Θ : AdelicGroupPoints F G → ℂ) :
    packetPullback τ.symm ψ (packetPullback τ χ Θ) = Θ := by
  funext g
  change (ψ (AdelicGroupPoints.map F G G τ.hom g) : ℂ) *
    ((χ (AdelicGroupPoints.map F G G τ.inv (AdelicGroupPoints.map F G G τ.hom g)) : ℂ) *
      Θ (AdelicGroupPoints.map F G G τ.inv (AdelicGroupPoints.map F G G τ.hom g))) = Θ g
  rw [map_inv_map, ← mul_assoc, ← Circle.coe_mul, hψ, Circle.coe_one, one_mul]

end Points

section L2

variable {F : Type} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

theorem coe_canonicalQuotientIso (e : G ≅ H) :
    ⇑(canonicalQuotientIso e) = canonicalQuotientMap e := by
  funext q
  induction q using Quotient.inductionOn with
  | _ g => rfl

/-- The pushforward law defining the normalization of `canonicalL2Iso`. -/
theorem map_canonicalQuotientIso (e : G ≅ H) :
    (canonicalMeasure F G).map (canonicalQuotientIso e) =
      (map_canonicalMeasure e).choose • canonicalMeasure F H := by
  rw [coe_canonicalQuotientIso e]
  exact (map_canonicalMeasure e).choose_spec.2

theorem quasiMeasurePreserving_canonicalQuotientIso (e : G ≅ H) :
    QuasiMeasurePreserving (canonicalQuotientIso e) (canonicalMeasure F G)
      (canonicalMeasure F H) :=
  NormalizedL2Pullback.quasiMeasurePreserving _ _ (map_canonicalQuotientIso e)

/-- `canonicalL2Iso` is composition with the quotient identification times a scalar. -/
theorem coeFn_canonicalL2Iso (e : G ≅ H) (f : Lp ℂ 2 (canonicalMeasure F H)) :
    canonicalL2Iso e f =ᵐ[canonicalMeasure F G] fun q =>
      NormalizedL2Pullback.normalization (map_canonicalMeasure e).choose •
        f (canonicalQuotientIso e q) :=
  NormalizedL2Pullback.coeFn_isometryEquiv _ _ _ _ f

theorem rightTranslate_eq (g : AdelicGroupPoints F G) :
    ⇑(QuotientIntegration.rightTranslate (canonicalRationalSubgroup F G) g) =
      LeftCosetSpace.rightTranslate (canonicalRationalSubgroup F G) g := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x => rfl

theorem canonicalMeasure_rightTranslate (hG : IsConnectedReductive G) (g : AdelicGroupPoints F G) :
    MeasurePreserving (QuotientIntegration.rightTranslate (canonicalRationalSubgroup F G) g)
      (canonicalMeasure F G) (canonicalMeasure F G) := by
  rw [rightTranslate_eq]
  exact canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG g

/-- The canonical right action is the right regular representation of the quotient. -/
theorem canonicalL2RightAction_eq_quotientRightRegular (hG : IsConnectedReductive G)
    (g : AdelicGroupPoints F G) (f : Lp ℂ 2 (canonicalMeasure F G)) :
    canonicalL2RightAction F G centralSplitTorusCharacter hG g f =
      quotientRightRegular (canonicalRationalSubgroup F G) (canonicalMeasure F G)
        (canonicalMeasure_rightTranslate hG) g f := by
  apply Lp.ext
  filter_upwards [coeFn_rationalQuotientL2RightTranslate F G (canonicalMeasure F G)
      (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG) g f,
    quotientRightRegular_coeFn (canonicalRationalSubgroup F G) (canonicalMeasure F G)
      (canonicalMeasure_rightTranslate hG) g f] with q h₁ h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [rightTranslate_eq]

variable [BorelSpace (CanonicalQuotient F G)]

/-- Covariance of the twisted unitary: `ρ(g) U = χ(τ⁻¹ g) U ρ(τ⁻¹ g)`. -/
theorem twisted_covariance (hG : IsConnectedReductive G) (τ : G ≅ G)
    (χ : AdelicGroupPoints F G →* Circle) (hχ : Continuous χ)
    (hΓ : ∀ g ∈ canonicalRationalSubgroup F G, χ g = 1)
    (g : AdelicGroupPoints F G) (f : Lp ℂ 2 (canonicalMeasure F G)) :
    canonicalL2RightAction F G centralSplitTorusCharacter hG g
        (((quotientCharacterMultiplier (canonicalRationalSubgroup F G) χ hΓ
          (canonicalMeasure F G) hχ).trans (canonicalL2Iso (F := F) τ.symm)) f) =
      (χ (AdelicGroupPoints.map F G G τ.inv g) : ℂ) •
        ((quotientCharacterMultiplier (canonicalRationalSubgroup F G) χ hΓ
          (canonicalMeasure F G) hχ).trans (canonicalL2Iso (F := F) τ.symm))
          (canonicalL2RightAction F G centralSplitTorusCharacter hG
            (AdelicGroupPoints.map F G G τ.inv g) f) := by
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    ← canonicalL2Iso_rightAction τ.symm centralSplitTorusCharacter hG hG g,
    adelicPointsIso_apply, Iso.symm_hom, canonicalL2RightAction_eq_quotientRightRegular,
    canonicalL2RightAction_eq_quotientRightRegular,
    quotientCharacterMultiplier_covariance, LinearIsometryEquiv.map_smul]

/-- The twisted unitary for `(τ⁻¹, ψ)` inverts the one for `(τ, χ)` up to a nonzero
scalar when `ψ(τ g) χ(g) = 1`. -/
theorem twisted_inverse (τ : G ≅ G) (χ ψ : AdelicGroupPoints F G →* Circle)
    (hχ : Continuous χ) (hψc : Continuous ψ)
    (hΓ : ∀ g ∈ canonicalRationalSubgroup F G, χ g = 1)
    (hψ : ∀ g ∈ canonicalRationalSubgroup F G, ψ g = 1)
    (hψχ : ∀ g, ψ (AdelicGroupPoints.map F G G τ.hom g) * χ g = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f : Lp ℂ 2 (canonicalMeasure F G),
      ((quotientCharacterMultiplier (canonicalRationalSubgroup F G) ψ hψ
          (canonicalMeasure F G) hψc).trans (canonicalL2Iso (F := F) τ.symm.symm))
        (((quotientCharacterMultiplier (canonicalRationalSubgroup F G) χ hΓ
          (canonicalMeasure F G) hχ).trans (canonicalL2Iso (F := F) τ.symm)) f) = c • f := by
  let k₁ := NormalizedL2Pullback.normalization (map_canonicalMeasure (F := F) τ.symm).choose
  let k₂ := NormalizedL2Pullback.normalization (map_canonicalMeasure (F := F) τ.symm.symm).choose
  refine ⟨k₂ * k₁, mul_ne_zero
    (NormalizedL2Pullback.normalization_ne_zero (map_canonicalMeasure (F := F) τ.symm.symm).choose_spec.1.ne')
    (NormalizedL2Pullback.normalization_ne_zero (map_canonicalMeasure (F := F) τ.symm).choose_spec.1.ne'),
    fun f => ?_⟩
  let Γ := canonicalRationalSubgroup F G
  let meas := canonicalMeasure F G
  let M₁ := quotientCharacterMultiplier Γ χ hΓ meas hχ
  let M₂ := quotientCharacterMultiplier Γ ψ hψ meas hψc
  let E₁ := canonicalQuotientIso (F := F) τ.symm
  let E₂ := canonicalQuotientIso (F := F) τ.symm.symm
  have hE (q : CanonicalQuotient F G) : E₁ (E₂ q) = q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change LeftCosetSpace.mk Γ (AdelicGroupPoints.map F G G τ.inv
        (AdelicGroupPoints.map F G G τ.hom x)) = LeftCosetSpace.mk Γ x
      rw [map_inv_map]
  have hw (q : CanonicalQuotient F G) :
      (quotientUnitaryWeight Γ ψ hψ (E₂ q) : ℂ) * (quotientUnitaryWeight Γ χ hΓ q : ℂ) = 1 := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change ((ψ (AdelicGroupPoints.map F G G τ.hom x) : Circle) : ℂ) * (χ x : ℂ) = 1
      rw [← Circle.coe_mul, hψχ x, Circle.coe_one]
  have hq := quasiMeasurePreserving_canonicalQuotientIso (F := F) τ.symm.symm
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  apply Lp.ext
  filter_upwards [coeFn_canonicalL2Iso τ.symm.symm (M₂ (canonicalL2Iso τ.symm (M₁ f))),
    hq.ae_eq_comp (quotientCharacterMultiplier_coeFn Γ ψ hψ meas hψc (canonicalL2Iso τ.symm (M₁ f))),
    hq.ae_eq_comp (coeFn_canonicalL2Iso τ.symm (M₁ f)),
    quotientCharacterMultiplier_coeFn Γ χ hΓ meas hχ f,
    Lp.coeFn_smul (k₂ * k₁) f] with q h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply] at h₂ h₃
  rw [h₁, h₂, h₃, hE, h₄, h₅]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (k₂ * k₁ * f q) * hw q

end L2

/-- The regularity clause holds outright; the packet and spectrum equivalences follow from
the transport of relative packets, applied at zero shift to `(τ, e, χ)` and to
`(τ⁻¹, e⁻¹, ψ)` with `ψ(g) = χ(τ⁻¹ g)⁻¹`. -/
theorem parabolicSpectrumPullback_of_relativePacketPullback
    (h : RelativePacketPullbackStatement) : ParabolicSpectrumPullbackStatement := by
  intro F _ _ G M N _ _ _ _ _ _ _ D D' X Y τ e m hp hl
  refine ⟨fun R => regular_cone X Y τ e m hp hl R, ?_⟩
  intro u hu hK χ hχ hΓ
  let a := AdelicGroupPoints.map F G G τ.inv
  let ψ : AdelicGroupPoints F G →* Circle := (χ.comp a.toMonoidHom)⁻¹
  have hψc : Continuous ψ := (hχ.comp a.continuous).inv
  have hψ : ∀ g ∈ canonicalRationalSubgroup F G, ψ g = 1 := fun g hg => by
    change (χ (AdelicGroupPoints.map F G G τ.inv g))⁻¹ = 1
    rw [show χ (AdelicGroupPoints.map F G G τ.inv g) = 1 from
      hΓ _ (RestrictionSplitCentre.map_mem_canonicalRationalSubgroup τ.symm hg), inv_one]
  have hψχ : ∀ g, ψ (AdelicGroupPoints.map F G G τ.hom g) * χ g = 1 := fun g => by
    change (χ (AdelicGroupPoints.map F G G τ.inv (AdelicGroupPoints.map F G G τ.hom g)))⁻¹ *
      χ g = 1
    rw [map_inv_map, inv_mul_cancel]
  have hp' : e.symm.hom ≫ Y.p = X.p ≫ τ.symm.inv := by
    rw [Iso.symm_hom, Iso.symm_inv, Iso.inv_comp_eq, ← Category.assoc, hp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hl' : X.l ≫ e.symm.hom = m.symm.hom ≫ Y.l := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hl, Iso.inv_hom_id_assoc]
  have hu' : X.iU ≫ e.symm.hom = u.symm.hom ≫ Y.iU := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hu, Iso.inv_hom_id_assoc]
  have hK' : ∀ g, AdelicGroupPoints.map F G G τ.symm.inv g ∈ D'.K ↔ g ∈ D.K := fun g => by
    have := hK (AdelicGroupPoints.map F G G τ.hom g)
    rw [map_inv_map] at this
    exact this.symm
  obtain ⟨hA, -, hC⟩ := h X Y τ e hp (fun g hg => (hK g).mpr hg) χ hχ hΓ 0
    (fun v hv => by
      show Y.IsForm (shiftedSection Y.hK τ χ 0 v)
      rw [shiftedSection_zero]
      exact (inducingFormPullback X Y τ e m u hp hl hu hK χ hχ hΓ v).mp hv)
    (fun R => (regular_cone X Y τ e m hp hl R).imp fun _ hS lam => hS lam _)
  obtain ⟨hA', -, hC'⟩ := h Y X τ.symm e.symm hp' (fun g hg => (hK' g).mpr hg) ψ hψc hψ 0
    (fun v hv => by
      show X.IsForm (shiftedSection X.hK τ.symm ψ 0 v)
      rw [shiftedSection_zero]
      exact (inducingFormPullback Y X τ.symm e.symm m.symm u.symm hp' hl' hu' hK' ψ hψc hψ
        v).mp hv)
    (fun R => (regular_cone Y X τ.symm e.symm m.symm hp' hl' R).imp fun _ hS lam => hS lam _)
  have := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.hG
  intro U ρ
  obtain ⟨c, hc, hcf⟩ := twisted_inverse τ χ ψ hχ hψc hΓ hψ hψχ
  refine ⟨fun Θ => ⟨hA Θ, fun hY => ?_⟩, fun f => ⟨hC f, fun hf => ?_⟩,
    fun g f => twisted_covariance D.hG τ χ hχ hΓ g f⟩
  · have := hA' _ hY
    rwa [packetPullback_symm_packetPullback τ χ ψ hψχ] at this
  · have h₁ := hC' (U f) hf
    rw [hcf] at h₁
    have h₂ := Submodule.smul_mem _ c⁻¹ h₁
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h₂

end SpectrumPullback

/-- Regularity cones of inducing parabolics identified through an automorphism compare
uniformly in imaginary shifts, and the twisted pullback identifies their relative packets,
their parabolic spectra and the right actions. -/
theorem parabolicSpectrumPullback : ParabolicSpectrumPullbackStatement :=
  SpectrumPullback.parabolicSpectrumPullback_of_relativePacketPullback relativePacketPullback

end Langlands.TraceFormula.TwistedDiscrete
