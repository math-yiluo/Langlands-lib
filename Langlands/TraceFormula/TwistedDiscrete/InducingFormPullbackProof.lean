import Langlands.TraceFormula.TwistedDiscrete.InducingFormPullbackStatement
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.LeviSplitCharacterProof
import Langlands.Global.AdelicRadicalCharacterProof
import Langlands.Global.AdelicAutomorphicLeviPullback
import Langlands.Global.AdelicConstantTermSplitFinitenessReduction
import Langlands.Global.AdelicSquareIntegrablePresentationTransport
import Langlands.Global.AdelicCuspidalProductVanishing
import Langlands.Global.AdelicRepresentationHeightDominationProof
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Automorphic.GroupSchemeCharacterTwistEnveloping
import Langlands.GroupScheme.Rational.IdentityParabolic
import Langlands.Representation.Exponents.ArbitraryParabolicLeviReparametrization
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Pullback of square-integrable automorphic inducing forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj ENNReal Manifold ContDiff Topology

namespace Langlands.TraceFormula.TwistedDiscrete

open GroupScheme Global Global.AdelicGroupPoints Global.RestrictionSplitCentre
  Global.InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions ProperLevi

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace FormPullback

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "AG" => AdelicGroupPoints F G
local notation "IG" => InfiniteAdelicGroupPoints F G
local notation "FG" => FiniteAdelicGroupPoints F G

private theorem character_smooth {d : ℕ} (s : SmoothOfRelativeDimension d G.X.hom)
    (χ : AG →* Circle) (hc : Continuous χ) :
    (fun x => (χ (ofInfinite F G x) : ℂ)) ∈ InfinitePlotSmoothFunctions F G := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G s
  let := smoothLieGroup F G s
  let f := Circle.toUnits.comp (χ.comp (ofInfinite F G).toMonoidHom)
  have hf : Continuous f := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    exact (hc.comp (ofInfinite F G).continuous).subtype_val
  refine (isPlotSmooth_iff_contMDiff F G s (fun x => (f x : ℂ))).mpr ?_
  let : MeasurableSpace IG := borel IG
  let : BorelSpace IG := ⟨rfl⟩
  exact Units.contMDiff_val.comp (LinearLieGroup.finiteDimensionalUnitHomSmooth
    (smoothModel F d) IG ℂ Measure.haar f hf)

private theorem character_level (χ : AG →* Circle) (hc : Continuous χ) :
    ∃ L : OpenSubgroup FG, ∀ x ∈ L, χ (ofFinite F G x) = 1 := by
  let O : Set FG := {x | ‖(χ (ofFinite F G x) : ℂ) - 1‖ < (1 / 2 : ℝ)}
  have ho : IsOpen O := isOpen_lt
    (((hc.comp (ofFinite F G).continuous).subtype_val).sub continuous_const).norm continuous_const
  obtain ⟨L, -, hL⟩ := (finiteAdelicGroupCompactOpenBasis F G).2.mem_iff.mp
    (ho.mem_nhds (show (1 : FG) ∈ O by simp [O, -ofFinite_eq_pair]))
  refine ⟨L, fun x hx => Subtype.ext (complex_eq_one_of_forall_norm_pow_sub_one_lt ?_)⟩
  intro n
  simpa only [O, Set.mem_ofPred_eq, map_pow, Circle.coe_pow] using hL (L.pow_mem hx n)

private theorem twist {d n : ℕ} (s : SmoothOfRelativeDimension d G.X.hom)
    (c : AdelicDifferentialCommutator F G s) {ρ : MatrixRepresentation G (Fin n)}
    {Γ : Subgroup AG} {K : Subgroup IG} (χ : AG →* Circle) (hc : Continuous χ)
    (hΓ : Γ ≤ χ.ker) {v : AG → ℂ} (hv : IsAutomorphicFunctionOn F G s c Γ K ρ v) :
    IsAutomorphicFunctionOn F G s c Γ K ρ (fun g => (χ g : ℂ) * v g) := by
  let w (g : AG) := (χ g : ℂ) * v g
  let ξ (x : IG) := (χ (ofInfinite F G x) : ℂ)
  have hξ : ξ ∈ InfinitePlotSmoothFunctions F G := character_smooth s χ hc
  let T := plotSmoothMultiplication F G ξ hξ
  let S (b : FG) : InfinitePlotSmoothFunctions F G :=
    ⟨functionInfiniteSlice F G v b, hv.2.1.2.1 b⟩
  have hs (b : FG) : functionInfiniteSlice F G w b =
      ((χ (ofFinite F G b) : ℂ) • T (S b)).val := by
    funext x
    change (χ (pair F G x b) : ℂ) * v (pair F G x b) =
      (χ (ofFinite F G b) : ℂ) * ((χ (ofInfinite F G x) : ℂ) * v (pair F G x b))
    rw [← mul_assoc, ← Circle.coe_mul, ← map_mul, ofFinite_eq_pair, ofInfinite_eq_pair,
      pair_mul, one_mul, mul_one]
  refine ⟨?_, ⟨hc.subtype_val.mul hv.2.1.1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx g
    dsimp only
    rw [map_mul, show χ x = 1 from hΓ hx, one_mul, hv.1 x hx g]
  · intro b
    rw [show functionInfiniteSlice F G (fun g => (χ g : ℂ) * v g) b = _ from hs b]
    exact Subtype.property _
  · obtain ⟨L, ho, hL⟩ := hv.2.1.2.2
    obtain ⟨U, hU⟩ := character_level χ hc
    refine ⟨L ⊓ U.toSubgroup, ho.inter U.isOpen, fun x hx g => ?_⟩
    dsimp only
    rw [map_mul, hU x hx.2, mul_one, hL x hx.1 g]
  · let A : (AG → ℂ) →ₗ[ℂ] (AG → ℂ) :=
      { toFun := fun f g => (χ g : ℂ) * f g
        map_add' := fun _ _ => funext fun _ => mul_add _ _ _
        map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
    let W := Submodule.span ℂ (Set.range fun k : K => fun g : AG => v (g * ofInfinite F G k))
    let : FiniteDimensional ℂ W := hv.2.2.1
    apply Submodule.finiteDimensional_of_le (S₂ := W.map A)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    refine ⟨(χ (ofInfinite F G k) : ℂ) • (fun g : AG => v (g * ofInfinite F G k)),
      W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩), funext fun g => ?_⟩
    change (χ g : ℂ) * ((χ (ofInfinite F G k) : ℂ) * _) = _
    dsimp only
    rw [map_mul, Circle.coe_mul, mul_assoc]
  · obtain ⟨J, hJ, kill⟩ := hv.2.2.2.1
    obtain ⟨θ, hθ⟩ := exists_centerShift_plotSmoothMultiplication F G s c ξ hξ
      (by intro x y; simp only [ξ, map_mul, Circle.coe_mul])
      (by simp only [ξ, map_one, Circle.coe_one])
    refine ⟨J.comap θ.toRingHom, ?_, ?_⟩
    · let : Module.Finite ℂ (AdelicEnvelopingCenter F G s ⧸ J) :=
        (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ J)).mp hJ
      exact (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ _)).mpr
        (Langlands.Algebra.quotientFinite_comap θ J)
    intro z hz b h
    have he : (⟨functionInfiniteSlice F G w b, h⟩ : InfinitePlotSmoothFunctions F G) =
        (χ (ofFinite F G b) : ℂ) • T (S b) := Subtype.ext (hs b)
    change plotSmoothCenterAction F G s c z ⟨functionInfiniteSlice F G w b, h⟩ = 0
    have hk : plotSmoothCenterAction F G s c (θ z) (S b) = 0 := kill (θ z) hz b _
    dsimp only [T] at he
    rw [he, map_smul, hθ, hk, map_zero, smul_zero]
  · obtain ⟨C, hC, r, hr⟩ := hv.2.2.2.2
    refine ⟨C, hC, r, fun g => ?_⟩
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact hr g

open RepresentationGrowth in
omit [LocallyOfFiniteType G.X.hom] in
private theorem change_matrix {d n n' : ℕ} (s : SmoothOfRelativeDimension d G.X.hom)
    (c : AdelicDifferentialCommutator F G s) {ρ : MatrixRepresentation G (Fin n)}
    {σ : MatrixRepresentation G (Fin n')} (hρ : IsClosedSubgroup ρ) (hσ : IsClosedSubgroup σ)
    {Γ : Subgroup AG} {K : Subgroup IG} {v : AG → ℂ}
    (hv : IsAutomorphicFunctionOn F G s c Γ K ρ v) :
    IsAutomorphicFunctionOn F G s c Γ K σ v := by
  obtain ⟨a, R, ha, hR, eR⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup ρ hρ s c
  obtain ⟨b, S, hb, hS, eS⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup σ hσ s c
  obtain ⟨hi, hs, hk, hz, hg⟩ := (eR Γ K v).mp hv
  refine (eS Γ K v).mpr ⟨hi, hs, hk, hz, (hasModerateGrowthFunction_iff_hasHeightGrowth hb v).mpr ?_⟩
  obtain ⟨C, r, hC, hr, h⟩ := (hasModerateGrowthFunction_iff_hasHeightGrowth ha v).mp hg
  obtain ⟨B, hB, k, hk⟩ := closedImmersionAdelicHeightDomination F G b a S R hb ha hS
  have hB' : 0 ≤ B := zero_le_one.trans hB
  refine ⟨C * B ^ r, k * r, by positivity, by positivity, fun g => (h g).trans ?_⟩
  have hSg := zero_le_one.trans (one_le_adelicHeight F G S hb g)
  have hRg := zero_le_one.trans (one_le_adelicHeight F G R ha g)
  rw [Real.rpow_mul hSg, Real.rpow_natCast, mul_assoc, ← Real.mul_rpow hB' (pow_nonneg hSg k)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRg (hk g) hr) hC

variable [IsAffineHom G.X.hom] {D D' : InductionData F G}

private theorem pull (τ : G ≅ G) {Γ Δ : Subgroup AG}
    (hΓ : ∀ x ∈ Δ, AdelicGroupPoints.map F G G τ.inv x ∈ Γ)
    (hK : ∀ g, AdelicGroupPoints.map F G G τ.inv g ∈ D.K ↔ g ∈ D'.K)
    {v : AG → ℂ} (hv : IsAutomorphicFunctionOn F G D.hsmooth D.hcalc Γ
      (D.K.comap (ofInfinite F G).toMonoidHom) D.rho v) :
    IsAutomorphicFunctionOn F G D'.hsmooth D'.hcalc Δ
      (D'.K.comap (ofInfinite F G).toMonoidHom) D'.rho
      (fun g => v (AdelicGroupPoints.map F G G τ.inv g)) := by
  have hl : IsRationalLeviSubgroup τ.inv := by
    simpa only [Iso.symm_hom, Category.comp_id] using D.hG.isRationalLeviSubgroup_id.iso_comp τ.symm
  have hu := D.hG.isGeometricUnipotentRadical_kernelUnit
  have hU : parabolicUnipotentImage F (𝟙 G) (kernelUnit G) ≤ Γ := by
    rintro _ ⟨x, rfl⟩
    have hx : x = 1 := CartesianMonoidalCategory.toUnit_unique _ _
    rw [hx, map_one]
    exact Γ.one_mem
  have hK' : ∀ x ∈ D'.K.comap (ofInfinite F G).toMonoidHom,
      G.affinePointsTarget (τ.inv ≫ 𝟙 G) (CommAlgCat.of F (InfiniteAdeleRing F)) x ∈
        D.K.comap (ofInfinite F G).toMonoidHom := by
    intro x hx
    have h := (hK (ofInfinite F G x)).mpr hx
    rw [Category.comp_id]
    rw [map_ofInfinite] at h
    exact h
  have h := automorphicLeviPullback (p := 𝟙 G) τ.inv (kernelUnit G)
    D.hsmooth D.hcalc D'.hsmooth D'.hcalc D.rho D.hG D.hG.isParabolicSubgroup_id hu hl
    (hl.isIso_subgroupMultiplication_of_radical hu) Γ Δ _ _ hU
    (by rw [Category.comp_id]; exact hΓ) hK' 1 (by rw [map_one]; exact Subgroup.one_mem _) v hv
  simp only [Category.comp_id, mul_one] at h
  exact change_matrix _ _ (hl.isClosedSubgroup.comp D.hrho) D'.hrho h

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] in
private theorem inverse_map (τ : G ≅ G) (g : AG) :
    AdelicGroupPoints.map F G G τ.inv (AdelicGroupPoints.map F G G τ.hom g) = g := by
  rw [← map_comp_apply_of_hom, Iso.hom_inv_id]
  exact Category.comp_id g

private theorem compact_transport (τ : G ≅ G)
    (hK : ∀ g, AdelicGroupPoints.map F G G τ.inv g ∈ D.K ↔ g ∈ D'.K)
    (h : IsCompact (D.K : Set AG)) (h' : IsCompact (D'.K : Set AG)) :
    ∃ t : D'.K → D.K, MeasurePreserving t (compactHaarProbability F G D'.K h')
      (compactHaarProbability F G D.K h) ∧
      ∀ k, (t k).val = AdelicGroupPoints.map F G G τ.inv k.val := by
  let t : D'.K ≃ₜ* D.K :=
    { toFun := fun k => ⟨_, (hK k.val).mpr k.property⟩
      invFun := fun k => ⟨AdelicGroupPoints.map F G G τ.hom k.val, (hK _).mp (by
        rw [inverse_map]; exact k.property)⟩
      left_inv := fun k => Subtype.ext (inverse_map τ.symm k.val)
      right_inv := fun k => Subtype.ext (inverse_map τ k.val)
      map_mul' := fun x y => Subtype.ext (map_mul (AdelicGroupPoints.map F G G τ.inv) x.val y.val)
      continuous_toFun := ((AdelicGroupPoints.map F G G τ.inv).continuous.comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := ((AdelicGroupPoints.map F G G τ.hom).continuous.comp
        continuous_subtype_val).subtype_mk _ }
  let μK := compactHaarProbability F G D'.K h'
  let : CompactSpace D.K := isCompact_iff_compactSpace.mp h
  let : (μK.map t).IsHaarMeasure := t.isHaarMeasure_map μK
  let : IsProbabilityMeasure (μK.map t) :=
    (Measure.isProbabilityMeasure_map_iff t.measurable.aemeasurable).mpr inferInstance
  exact ⟨t, ⟨t.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure (μK.map t) _⟩,
    fun _ => rfl⟩

variable {M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]

private theorem quotient_map (X : InducingParabolic D M) (Y : InducingParabolic D' N)
    (τ : G ≅ G) (e : Y.P ≅ X.P) (m : N ≅ M) (u : Y.U ≅ X.U)
    (hp : e.hom ≫ X.p = Y.p ≫ τ.inv) (hl : Y.l ≫ e.hom = m.hom ≫ X.l)
    (hu : Y.iU ≫ e.hom = u.hom ≫ X.iU) :
    parabolicQuotientSubgroup F Y.p Y.iU Y.l ≤
      (parabolicQuotientSubgroup F X.p X.iU X.l).comap
        (AdelicGroupPoints.map F G G τ.inv).toMonoidHom := by
  refine sup_le ?_ ?_
  · rintro _ ⟨x, rfl⟩
    apply Subgroup.mem_sup_left
    refine ⟨AdelicGroupPoints.map F Y.U X.U u.hom x, ?_⟩
    change AdelicGroupPoints.map F X.U G (X.iU ≫ X.p) _ = AdelicGroupPoints.map F G G τ.inv
      (AdelicGroupPoints.map F Y.U G (Y.iU ≫ Y.p) x)
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, ← Category.assoc, ← hu,
      Category.assoc, hp, Category.assoc]
  · rintro _ ⟨x, rfl⟩
    apply Subgroup.mem_sup_right
    refine ⟨N.affinePointsTarget m.hom (CommAlgCat.of F F) x, ?_⟩
    change AdelicGroupPoints.map F M G (X.l ≫ X.p)
      (rational F M (N.affinePointsTarget m.hom (CommAlgCat.of F F) x)) =
      AdelicGroupPoints.map F G G τ.inv (AdelicGroupPoints.map F N G (Y.l ≫ Y.p) (rational F N x))
    have hrat : rational F M (N.affinePointsTarget m.hom (CommAlgCat.of F F) x) =
        AdelicGroupPoints.map F N M m.hom (rational F N x) :=
      DFunLike.congr_fun (rational_naturality F N m.hom) x
    rw [hrat, ← map_comp_apply_of_hom,
      ← map_comp_apply_of_hom, ← Category.assoc, ← hl, Category.assoc, hp, Category.assoc]

private theorem forward
    (X : InducingParabolic D M) (Y : InducingParabolic D' N)
    (τ : G ≅ G) (e : Y.P ≅ X.P) (m : N ≅ M) (u : Y.U ≅ X.U)
    (hp : e.hom ≫ X.p = Y.p ≫ τ.inv) (hl : Y.l ≫ e.hom = m.hom ≫ X.l)
    (hu : Y.iU ≫ e.hom = u.hom ≫ X.iU)
    (hK : ∀ g, AdelicGroupPoints.map F G G τ.inv g ∈ D.K ↔ g ∈ D'.K)
    (χ : AG →* Circle) (hc : Continuous χ)
    (hχ : ∀ g ∈ canonicalRationalSubgroup F G, χ g = 1)
    {v : AG → ℂ} (hv : X.IsForm v) : Y.IsForm (packetPullback τ χ v) := by
  have hΓ : parabolicQuotientSubgroup F X.p X.iU X.l ≤ χ.ker := by
    have h := (adelicRadicalCharacter F G X.P X.U X.p X.iU χ D.hG X.r.isCompatible.parabolic X.hUR hc).2
      (fun {g} hg => hχ g (Subgroup.mem_sup_right hg)) M X.l
    rw [sup_comm, AdelicGroupPoints.rationalSubgroup, MonoidHom.map_range] at h
    exact h
  let f := AdelicGroupPoints.map F G G τ.inv
  let b := AdelicGroupPoints.map F N M m.hom
  let c := AdelicGroupPoints.map F Y.P X.P e.hom
  have hL (a : AdelicGroupPoints F N) :
      AdelicGroupPoints.map F M X.P X.l (b a) = c (AdelicGroupPoints.map F N Y.P Y.l a) := by
    dsimp only [b, c]
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, hl]
  have hP (a : AdelicGroupPoints F Y.P) :
      AdelicGroupPoints.map F X.P G X.p (c a) = f (AdelicGroupPoints.map F Y.P G Y.p a) := by
    dsimp only [c, f]
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, hp]
  have hHalf := (modulusParameterIsomorphism e).2
  refine ⟨pull (Γ := parabolicQuotientSubgroup F X.p X.iU X.l)
    (Δ := parabolicQuotientSubgroup F Y.p Y.iU Y.l) τ (fun _ hx => quotient_map X Y τ e m u hp hl hu hx) hK
    (twist D.hsmooth D.hcalc χ hc hΓ hv.1), ?_, ?_⟩
  · intro a ha g
    have hb := map_mem_canonicalSubgroup m ha
    have h := hv.2.1 (b a) hb (f g)
    have hk : χ (AdelicGroupPoints.map F M G (X.l ≫ X.p) (b a)) = 1 :=
      leviSplitCharacter F G X.P M X.A X.p X.l X.a X.r D.hG X.hA X.hT χ 1
        (fun g hg => hχ g (Subgroup.mem_sup_left hg)) _ hb
    rw [hL, hP, ← parameterPower_pullback, hHalf] at h
    rw [map_comp_apply_of_hom, hL, hP] at hk
    let y := AdelicGroupPoints.map F N Y.P Y.l a
    let x := AdelicGroupPoints.map F Y.P G Y.p y
    change (χ (f (x * g)) : ℂ) * v (f (x * g)) = _ * ((χ (f g) : ℂ) * v (f g))
    rw [map_mul f, map_mul χ, hk, one_mul, h, mul_left_comm]
  · obtain ⟨t, ht, htval⟩ := compact_transport τ hK X.hK.isCompact Y.hK.isCompact
    let old := (compactHaarProbability F G D.K X.hK.isCompact).prod (canonicalMeasure F M)
    let new := (compactHaarProbability F G D'.K Y.hK.isCompact).prod (canonicalMeasure F N)
    let V (z : D.K × CanonicalQuotient F M) : ℝ :=
      ‖normalizedLeviValue X.p X.l v z.2.out z.1.val‖ ^ 2
    let V' (z : D'.K × CanonicalQuotient F N) : ℝ :=
      ‖normalizedLeviValue Y.p Y.l (packetPullback τ χ v) z.2.out z.1.val‖ ^ 2
    have hV : Integrable V old := by
      simpa only [V, old, sq_norm_normalizedLeviValue] using hv.2.2
    obtain ⟨s, -, hs⟩ := map_canonicalMeasure (F := F) m
    let : SFinite (canonicalMeasure F M) :=
      inferInstanceAs (SFinite (Measure.map _ (normOneRationalQuotientHaarMeasure F M)))
    let : SFinite (canonicalMeasure F N) :=
      inferInstanceAs (SFinite (Measure.map _ (normOneRationalQuotientHaarMeasure F N)))
    let move := Prod.map t (canonicalQuotientMap m)
    have hm : MeasurePreserving move new ((s : ℝ≥0∞) • old) := by
      refine ⟨ht.measurable.prodMap (measurable_canonicalQuotientMap m), ?_⟩
      change Measure.map (Prod.map t (canonicalQuotientMap m)) _ = _
      rw [← Measure.map_prod_map _ _ ht.measurable (measurable_canonicalQuotientMap m),
        ht.map_eq, hs, Measure.prod_smul_right]
    have hpoint (z : D'.K × CanonicalQuotient F N) : V (move z) = V' z := by
      have hQ : (move z).2 = LeftCosetSpace.mk (canonicalRationalSubgroup F M) (b z.2.out) := by
        exact congrArg (canonicalQuotientMap m) (Quotient.out_eq z.2).symm
      change ‖normalizedLeviValue X.p X.l v (move z).2.out (t z.1).val‖ ^ 2 =
        ‖normalizedLeviValue Y.p Y.l (packetPullback τ χ v) z.2.out z.1.val‖ ^ 2
      rw [hQ, LeftCosetSpace.out_mk_of_invariant _
        (fun a => normalizedLeviValue X.p X.l v a (t z.1).val)
        (normalizedLeviValue_invariant X.p X.l hv.1.1 hv.2.1 _), htval]
      unfold normalizedLeviValue
      rw [hL, hP, ← parameterPower_pullback, map_neg, hHalf, norm_mul, norm_mul]
      have hn (x : AG) : ‖packetPullback τ χ v x‖ = ‖v (f x)‖ := by
        change ‖(χ (f x) : ℂ) * v (f x)‖ = _
        rw [norm_mul, Circle.norm_coe, one_mul]
      rw [hn, map_mul f]
    have hi : Integrable V' new :=
      (hm.integrable_comp_of_integrable (hV.smul_measure ENNReal.coe_ne_top)).congr
        (Filter.Eventually.of_forall hpoint)
    simpa only [V', new, sq_norm_normalizedLeviValue] using hi

end FormPullback

open FormPullback in
/-- Twisted pullback along the group isomorphism identifies the two spaces of
square-integrable inducing forms for the corresponding compacts. -/
theorem inducingFormPullback : InducingFormPullbackStatement := by
  intro F _ _ G M N _ _ _ _ _ _ _ D D' X Y τ e m u hp hl hu hK χ hc hχ v
  refine ⟨forward X Y τ e m u hp hl hu hK χ hc hχ, fun hv => ?_⟩
  let f := AdelicGroupPoints.map F G G τ.inv
  let ψ := (χ.comp f.toMonoidHom)⁻¹
  have hψ : ∀ g ∈ canonicalRationalSubgroup F G, ψ g = 1 := by
    intro g hg
    change (χ (f g))⁻¹ = 1
    rw [hχ (f g) (map_mem_canonicalRationalSubgroup τ.symm hg), inv_one]
  have hp' : e.inv ≫ Y.p = X.p ≫ τ.hom := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hl' : X.l ≫ e.inv = m.inv ≫ Y.l := by
    rw [Iso.comp_inv_eq, Category.assoc, hl, Iso.inv_hom_id_assoc]
  have hu' : X.iU ≫ e.inv = u.inv ≫ Y.iU := by
    rw [Iso.comp_inv_eq, Category.assoc, hu, Iso.inv_hom_id_assoc]
  have hK' (g : AdelicGroupPoints F G) : AdelicGroupPoints.map F G G τ.hom g ∈ D'.K ↔ g ∈ D.K := by
    rw [← hK, inverse_map]
  have h := forward Y X τ.symm e.symm m.symm u.symm hp' hl' hu' hK' ψ
    (hc.comp f.continuous).inv hψ hv
  have hcomp : packetPullback τ.symm ψ (packetPullback τ χ v) = v := by
    funext g
    let x := AdelicGroupPoints.map F G G τ.hom g
    change ((χ (f x))⁻¹ : Circle) * ((χ (f x) : ℂ) * v (f x)) = v g
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
    exact congrArg v (inverse_map τ g)
  rwa [hcomp] at h

end Langlands.TraceFormula.TwistedDiscrete
