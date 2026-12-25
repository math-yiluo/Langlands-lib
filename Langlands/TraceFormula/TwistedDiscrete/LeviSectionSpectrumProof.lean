import Langlands.TraceFormula.TwistedDiscrete.LeviSectionSpectrum
import Langlands.Global.AdelicGoodPositionIwasawaCompactProof
import Langlands.Global.AdelicSquareIntegrableLeviSliceAutomorphy
import Langlands.Global.AdelicIwasawaLeviSliceAutomorphy
import Langlands.Global.AdelicTopEisensteinContinuation
import Langlands.Global.AdelicCharacterParameterPullback
import Langlands.Global.SquareIntegrableFormFiniteProjectionProof

/-! # Levi sections via compact finiteness and finite-dimensional projections -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

set_option maxHeartbeats 3400000
set_option maxRecDepth 4800

open NumberField IsDedekindDomain Opposite Langlands.CompactIwasawa
open Langlands.Global.InfiniteAdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X : InducingParabolic D M)

local notation "Gₐ" => AdelicGroupPoints F G
local notation "Mₐ" => AdelicGroupPoints F M
local notation "red" => X.r.isCompatible.levi.isConnectedReductive
local notation "pG" => X.p
local notation "iU" => X.iU
local notation "ιₐ" => map F M G (X.l ≫ X.p)
local notation "R∞" => CommAlgCat.of F (InfiniteAdeleRing F)
local notation "ι∞" => M.affinePointsTarget (X.l ≫ X.p) R∞
local notation "K∞" => D.K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))

private theorem discrete_of_automorphic [IsAffineHom M.X.hom] (hM : IsConnectedReductive M)
    {K : Subgroup Mₐ} (hK : IsMaximalCompactSubgroup F M K) {N d : ℕ}
    {ρ : MatrixRepresentation M (Fin N)} (hρ : IsClosedSubgroup ρ)
    {hs : SmoothOfRelativeDimension d M.X.hom} {hc : AdelicDifferentialCommutator F M hs}
    {f : Mₐ → ℂ} (hf : IsAutomorphicFunctionOn F M hs hc (rationalSubgroup F M)
      (K.comap (ofInfinite F M).toMonoidHom) ρ f)
    (hz : IsLeftInvariantUnder F M (canonicalSubgroup F M) f)
    {x : Lp ℂ 2 (canonicalMeasure F M)} (hx : ⇑x =ᵐ[canonicalMeasure F M] fun y => f y.out) :
    x ∈ discreteSpectrum F M hM := by
  obtain ⟨hleft, hsm, hfin, ⟨J, hJ, hann⟩, -⟩ := hf
  obtain ⟨L, hL, hlev⟩ := hsm.2.2
  let E := Submodule.span ℂ (Set.range fun m : Mₐ =>
    fun k : K.comap (ofInfinite F M).toMonoidHom => f (m * ofInfinite F M k))
  have hE : FiniteDimensional ℂ E := finiteDimensional_span_infiniteSlices hfin
  have hspace := rationalHarishChandraFiniteness_of_leviCenterRestriction
    parabolicLeviCenterRestriction F M hM ρ hρ hs hc ⟨L, hL⟩ _
      hK.isMaximalCompact_comap_ofInfinite J hJ E hE
  obtain ⟨W, hW, hmem⟩ := exists_finiteDimensional_of_ae_eq (canonicalMeasure F M)
    (fun y => y.out) hspace
  apply Langlands.Analysis.mem_discretePart_of_starProjection_mem _
    (norm_canonicalL2RightAction hM) x W
  intro V _ hV
  obtain ⟨ψ, ha, -, hl, hj, he, heq⟩ := squareIntegrableProjectionAutomorphy F M hM K ρ
    hs hc hK hρ J hJ L hL E hE f hleft hz hsm hlev hann
      (fun m => Submodule.subset_span ⟨m, rfl⟩) x hx V hV
  exact hmem _ ψ (Submodule.subset_span ⟨ha.1, ha.2.1, ha.2.2.2.2, hl, hj, he⟩) heq

private theorem levi_conj_mem_radical (m : Mₐ) {x : Gₐ}
    (hx : x ∈ parabolicUnipotentImage F pG iU) : ιₐ m * x * (ιₐ m)⁻¹ ∈
      parabolicUnipotentImage F pG iU := by
  obtain ⟨v, rfl⟩ := hx
  let A := CommAlgCat.of F (Adeles F)
  let y := map F M X.P X.l m
  let u := map F X.U X.P iU v
  have h : y * u * y⁻¹ ∈ (SubgroupFunctor.range iU).carrier ((algSpec (CommRingCat.of F)).obj (op A)) :=
    X.hUR.1.isNormal _ y u (Subgroup.mem_top _) ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := h
  change map F X.U X.P iU w = y * u * y⁻¹ at hw
  have he := congrArg (map F X.P G pG) hw
  rw [map_mul, map_mul, map_inv] at he
  refine ⟨w, ?_⟩
  change map F X.U G (iU ≫ pG) w = ιₐ m * map F X.U G (iU ≫ pG) v * (ιₐ m)⁻¹
  rw [map_comp_apply_of_hom (p := pG) iU w,
    map_comp_apply_of_hom (p := pG) X.l m, map_comp_apply_of_hom (p := pG) iU v]
  exact he

/-- Use the radical conjugating an infinite Levi compact into the ambient compact.
The argument works without any assumption about the compact pulled back to the Levi. -/
private theorem exists_compact_finite {φ : Gₐ → ℂ} (hφ : X.IsForm φ) :
    ∃ K : Subgroup Mₐ, IsMaximalCompactSubgroup F M K ∧
      ∀ k : D.K, IsInfiniteSubgroupFiniteFunction F M (K.comap (ofInfinite F M).toMonoidHom)
        (translatedLeviRestriction (q := X.p) X.l k.val φ) := by
  let : IsAffineHom M.X.hom := (red).isAffineHom
  let : IsClosedImmersion (𝟙 M : M ⟶ M).hom.hom.left := by
    change IsClosedImmersion (𝟙 M.X.left)
    infer_instance
  obtain ⟨_, K₀, hK₀, _⟩ := goodPositionIwasawaCompact F M M (𝟙 M) red
    (red).isParabolicSubgroup_id
  let : IsIso (subgroupMultiplication X.l X.iU) := X.hMul
  obtain ⟨H, hH, v, hv⟩ := exists_leviCompact_conj_by_radical X.p X.iU X.l D.hG
    X.r.isCompatible.parabolic X.r.isCompatible.levi K∞ D.hmax.isMaximalCompact_comap_ofInfinite
  let L := K₀.comap (ofFinite F M).toMonoidHom
  refine ⟨factorSubgroup F M H L, isMaximalCompactSubgroup_factorSubgroup_iff.mpr
    ⟨hH, hK₀.isMaximalCompact_comap_ofFinite⟩, fun k => ?_⟩
  rw [comap_ofInfinite_factorSubgroup]
  obtain ⟨hleft, -, hfin, -⟩ := hφ.1
  let ψ (m : Mₐ) := φ (ιₐ m * k.val)
  let a : K∞ := ⟨infinite F G k.val, ((D.hmax.mem_iff k.val).mp k.property).1⟩
  let b := finite F G k.val
  have hk : ofFinite F G b * ofInfinite F G a.val = k.val := by
    simp only [a, b, ofFinite_eq_pair, ofInfinite_eq_pair, pair_mul, one_mul, mul_one, pair_projections]
  have hFinite : IsInfiniteSubgroupFiniteFunction F M H ψ := by
    let u := (X.U).affinePointsTarget (iU ≫ pG) R∞ v
    let c (h : H) : K∞ := ⟨u * ι∞ h.val * u⁻¹, hv h.val h.property⟩
    let C (h : H) : K∞ := a⁻¹ * c h * a
    let R : (Gₐ → ℂ) →ₗ[ℂ] (Mₐ → ℂ) := LinearMap.funLeft ℂ ℂ (fun m => ιₐ m * k.val)
    let W := Submodule.span ℂ (Set.range fun j : K∞ => fun g => φ (g * ofInfinite F G j.val))
    let : FiniteDimensional ℂ W := hfin
    have : FiniteDimensional ℂ (W.map R) := Module.Finite.map _ _
    refine Submodule.finiteDimensional_of_le (S₂ := W.map R) (Submodule.span_le.mpr ?_)
    rintro _ ⟨h, rfl⟩
    refine ⟨fun g => φ (g * ofInfinite F G (C h).val), Submodule.subset_span ⟨C h, rfl⟩, ?_⟩
    funext m
    let A := ofInfinite F G a.val
    let B := ofFinite F G b
    let x := ιₐ (m * ofInfinite F M h.val)
    let y := ιₐ m * ofInfinite F G (c h).val
    let uₐ := ofInfinite F G u
    have hu : uₐ ∈ parabolicUnipotentImage F pG iU := ⟨ofInfinite F X.U v, map_ofInfinite (iU ≫ pG) v⟩
    have hy : y = ιₐ m * (uₐ * ιₐ (ofInfinite F M h.val) * uₐ⁻¹) := by
      simp only [y, c, uₐ, map_mul, map_inv, map_ofInfinite]
    have hxy : y * x⁻¹ ∈ parabolicUnipotentImage F pG iU := by
      rw [show y * x⁻¹ = (ιₐ m * uₐ * (ιₐ m)⁻¹) * (x * uₐ⁻¹ * x⁻¹) by
        rw [hy]
        simp only [x, map_mul]
        group]
      exact (parabolicUnipotentImage F pG iU).mul_mem
        (X.levi_conj_mem_radical m hu)
        (X.levi_conj_mem_radical _ ((parabolicUnipotentImage F pG iU).inv_mem hu))
    have he : ιₐ m * k.val * ofInfinite F G (C h).val = y * k.val := by
      rw [← hk]
      change ιₐ m * (B * A) * ofInfinite F G (a.val⁻¹ * (c h).val * a.val) = y * (B * A)
      rw [map_mul, map_mul, map_inv]
      change ιₐ m * (B * A) * (A⁻¹ * ofInfinite F G (c h).val * A) = y * (B * A)
      calc
        _ = ιₐ m * (B * ofInfinite F G (c h).val) * A := by group
        _ = ιₐ m * (ofInfinite F G (c h).val * B) * A := by
          rw [(factors_commute F G (c h).val b).eq]
        _ = y * (B * A) := by simp only [y, mul_assoc]
    change φ (ιₐ m * k.val * ofInfinite F G (C h).val) = φ (x * k.val)
    rw [he, show y * k.val = (y * x⁻¹) * (x * k.val) by group]
    exact hleft _ (Subgroup.mem_sup_left hxy) _
  exact hFinite

/-- Every compact slice of a square-integrable inducing form, after inverse
half-modulus normalization, lies in the discrete spectrum of the Levi. -/
theorem leviSection_mem_discreteSpectrum {φ : Gₐ → ℂ} (hφ : X.IsForm φ) (k : D.K) :
    X.leviSection hφ k ∈ discreteSpectrum F M red := by
  let : IsAffineHom M.X.hom := (red).isAffineHom
  let hs := (red).smoothDimension_spec
  let hc := adelicDifferentialCommutator_of_smooth F M hs
  obtain ⟨K, hmax, hfinite⟩ := X.exists_compact_finite hφ
  let f := translatedLeviRestriction (q := X.p) X.l k.val φ
  have hR := isAutomorphicFunctionOn_translatedLeviRestriction (hsM := hs) (hcM := hc)
    D.hG X.r.isCompatible.parabolic X.hUR X.r.isCompatible.levi D.hmax D.hrho hφ.1 k
  let ρ := D.rho.restrict (X.l ≫ X.p)
  have hρ : IsClosedSubgroup ρ :=
    (X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup).comp
      D.hrho
  have hf : IsAutomorphicFunctionOn F M hs hc (AdelicGroupPoints.rationalSubgroup F M)
      (K.comap (ofInfinite F M).toMonoidHom) ρ f :=
    ⟨hR.1, hR.2.1, hfinite k, hR.2.2.2⟩
  let : IsClosedImmersion (𝟙 M : M ⟶ M).hom.hom.left := by
    change IsClosedImmersion (𝟙 M.X.left)
    infer_instance
  let hId : IsIwasawaCompact (𝟙 M) K := by
    refine ⟨hmax.1, Set.eq_univ_of_forall fun m => ?_⟩
    exact ⟨m, ⟨m, by simp⟩, 1, K.one_mem, mul_one m⟩
  let lam := parameterRestrict X.l (-halfModulusParameter F X.P)
  have hTwist : hId.parameterTwist f lam = fun m => normalizedLeviValue X.p X.l φ m k.val := by
    funext m
    have hH : hId.height m = characterLog F M m := by simpa using hId.height_map m
    change f m * hId.heightPower lam m = _
    rw [IsIwasawaCompact.heightPower, hH]
    change f m * parameterPower F M (parameterRestrict X.l (-halfModulusParameter F X.P)) m = _
    rw [parameterPower_pullback, mul_comm, normalizedLeviValue]
    unfold f
    rw [translatedLeviRestriction_apply, map_comp_apply_of_hom]
  have ha := hId.isAutomorphicFunctionOn_parameterTwist_of_isIso hs hc hmax ρ hρ hf lam
  rw [hTwist] at ha
  exact discrete_of_automorphic red hmax hρ ha
    (fun x hx => normalizedLeviValue_invariant X.p X.l hφ.1.1 hφ.2.1 k.val x
      (Subgroup.mem_sup_left hx)) (X.leviSection_ae hφ k)

theorem leviSectionSpectrum : LeviSectionSpectrumStatement := by
  intro F _ _ G M _ _ _ _ _ D X φ hφ k
  exact X.leviSection_mem_discreteSpectrum hφ k

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
