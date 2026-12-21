import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransportNormStatement
import Langlands.Global.AdelicInducedPairingCompactChange
import Langlands.Global.LocalWavePacketMainTermCoordinateChange
import Langlands.Global.AdelicModulusParameterIsomorphism
import Langlands.Global.AdelicIntertwiningLeviQuotient
import Langlands.Global.AdelicWeylParameterEquivalence
import Langlands.Global.AdelicFiniteVolumeProof
import Langlands.Global.LeftCosetSemidirectFiniteVolume
import Langlands.GroupScheme.Rational.ParabolicCharacterLattice
import Langlands.GroupScheme.Rational.IdentityParabolic
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Weighted restriction norms under rational transport -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj ENNReal TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

namespace NormComparison

open InducedInnerProductCoordinates InducedInnerProductGram

variable {F : Type} [Field F] [NumberField F]

section Coordinates

variable {P Q : GroupScheme (Spec (CommRingCat.of F))}

private theorem bijective_iso (j : P ≅ Q) : Function.Bijective (characterRestrict j.hom) := by
  have h (χ : rationalCharacters Q) : characterRestrict j.inv (characterRestrict j.hom χ) = χ := by
    change ((characterRestrict j.inv).comp (characterRestrict j.hom)) χ = χ
    rw [← characterRestrict_comp, j.inv_hom_id, characterRestrict_id]
    rfl
  refine ⟨Function.LeftInverse.injective h, fun χ => ⟨characterRestrict j.inv χ, ?_⟩⟩
  change ((characterRestrict j.hom).comp (characterRestrict j.inv)) χ = χ
  rw [← characterRestrict_comp, j.hom_inv_id, characterRestrict_id]
  rfl

private def pull (p : P ⟶ Q) (hp : Function.Bijective (characterRestrict p)) :=
  (AddEquiv.ofBijective (characterRestrict p) hp).toIntLinearEquiv

private theorem pull_apply (p : P ⟶ Q) (hp : Function.Bijective (characterRestrict p))
    (x : RealCharacterParameter F Q) :
    (pull p hp).baseChange ℤ ℝ _ _ x = realCharacterParameterPullback p x := by
  rfl

private theorem integral_change {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (u : L ≃ₗ[ℤ] L) {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (ℝ ⊗[ℤ] L)) :
    MeasurePreserving (fun x => e.symm (u.baseChange ℤ ℝ _ _ (e x))) volume volume := by
  let A := e.symm.toLinearMap ∘ₗ (u.toLinearMap.baseChange ℝ) ∘ₗ e.toLinearMap
  have hd : |LinearMap.det A| = 1 := by
    unfold A
    rw [show e.toLinearMap = e.symm.symm.toLinearMap from rfl, LinearMap.det_conj,
      LinearMap.det_baseChange, ← LinearEquiv.coe_det]
    rcases Int.units_eq_one_or (LinearEquiv.det u) with h | h <;> simp [h]
  have hn : LinearMap.det A ≠ 0 := abs_ne_zero.mp (hd ▸ one_ne_zero : |LinearMap.det A| ≠ 0)
  change MeasurePreserving A volume volume
  refine ⟨A.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, abs_inv, hd, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- Two integral identifications of the same character lattices induce the same
normalization of volume, also on dual height coordinates. -/
private theorem height_change [Module.Free ℤ (rationalCharacters P)]
    [Module.Finite ℤ (rationalCharacters P)] (p q : P ⟶ Q)
    (hp : Function.Bijective (characterRestrict p)) (hq : Function.Bijective (characterRestrict q))
    {n m : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (d : (Fin m → ℝ) ≃ₗ[ℝ] RealCharacterParameter F Q)
    (hc : MeasurePreserving (fun x => e.symm (realCharacterParameterPullback q (d x))) volume volume) :
    ∃ A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ), MeasurePreserving A volume volume ∧
      ∀ x, parameterCoordinates F Q d (characterLog F Q (map F P Q p x)) =
        A (parameterCoordinates F P e (characterLog F P x)) := by
  let B := (d.trans ((pull p hp).baseChange ℤ ℝ _ _)).trans e.symm
  have hmn : m = n := by simpa using B.finrank_eq
  subst m
  have hB : MeasurePreserving B volume volume := by
    let u := (pull q hq).symm.trans (pull p hp)
    have h := (integral_change u e).comp hc
    have hh : (fun x => e.symm (u.baseChange ℤ ℝ _ _ (e x))) ∘
        (fun x => e.symm (realCharacterParameterPullback q (d x))) = B := by
      funext x
      rw [Function.comp_apply, LinearEquiv.apply_symm_apply, ← pull_apply q hq]
      simp only [u, LinearEquiv.baseChange_trans, LinearEquiv.baseChange_symm,
        LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, B]
    rw [hh] at h
    exact h
  let A := Matrix.toLin' (Matrix.transpose (LinearMap.toMatrix' B.toLinearMap))
  refine ⟨A, ⟨A.continuous_of_finiteDimensional.measurable, ?_⟩, ?_⟩
  · have hn : LinearMap.det B.toLinearMap ≠ 0 := by
      rw [← LinearEquiv.coe_det]
      exact Units.ne_zero _
    have ha : LinearMap.det A = LinearMap.det B.toLinearMap := det_transpose_toLin' B
    have hb : Measure.map B.toLinearMap volume = volume := hB.map_eq
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn] at hb
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (ha.trans_ne hn), ha, hb]
  · intro x
    unfold A
    rw [← parameterCoordinates_trans B e, characterLog_map]
    funext j
    simp only [parameterCoordinates, B, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      pull_apply, realParameterPairing_pullback]

end Coordinates

open PositiveRealTorus LeftCosetSpace InducedPairingCompactChange
open RestrictionSplitCentre hiding rationalSubgroup

variable {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "GA" => AdelicGroupPoints F G

private theorem map_identity {H : GroupScheme (Spec (CommRingCat.of F))}
    (x : AdelicGroupPoints F H) : map F H H (𝟙 H) x = x := by
  change x ≫ 𝟙 H.X = x
  exact Category.comp_id _

private def adelicIso {P Q : GroupScheme (Spec (CommRingCat.of F))} (j : P ≅ Q) :
    AdelicGroupPoints F P ≃ₜ* AdelicGroupPoints F Q where
  toFun := map F P Q j.hom
  invFun := map F Q P j.inv
  left_inv x := by rw [← map_comp_apply_of_hom, j.hom_inv_id, map_identity]
  right_inv x := by rw [← map_comp_apply_of_hom, j.inv_hom_id, map_identity]
  map_mul' := map_mul _
  continuous_toFun := (map F P Q j.hom).continuous
  continuous_invFun := (map F Q P j.inv).continuous

private theorem normOneHaar (hG : IsConnectedReductive G) (j : G ≅ G) :
    MeasurePreserving (normOnePointsIso (F := F) j) Measure.haar Measure.haar := by
  let : IsFiniteMeasure (haarQuotientMeasure (rationalNormOneSubgroup F G)
      (isDiscrete_rationalNormOneSubgroup F G)) := connectedReductiveFiniteVolume F G hG
  have ht := mulEquivHaarChar_eq_one_of_forall_mem_iff _ (isDiscrete_rationalNormOneSubgroup F G)
    (normOnePointsIso j) (normOnePointsIso_rational j)
  refine ⟨(normOnePointsIso j).continuous.measurable, ?_⟩
  simpa only [ht, one_smul] using mulEquivHaarChar_smul_map Measure.haar
    (normOnePointsIso (F := F) j)

set_option maxHeartbeats 1300000 in
/-- The positive central factor has logarithmic coordinates with unimodular
change of variables. On the norm-one factor use the finite covolume of the
principal points. -/
private theorem ambientHaar (hG : IsConnectedReductive G) (j : G ≅ G) :
    MeasurePreserving (adelicIso j) Measure.haar Measure.haar := by
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  have hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  have := canonical_finiteIndex F G hG
  have hs := isSplitComponent_canonicalComponent F G
  obtain ⟨I, hI, ⟨e₀⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨hfree, hfin⟩ := rationalCharacters_free_finite_of_smooth G
  let e := ((Module.finBasis ℤ (rationalCharacters G)).baseChange ℝ).equivFun.symm
  have hid : Function.Bijective (characterRestrict (𝟙 G)) := bijective_iso (Iso.refl G)
  obtain ⟨A, hA, hcoord⟩ := height_change j.hom (𝟙 G) (bijective_iso j) hid e e (by
    simp only [realCharacterParameterPullback_id, LinearMap.id_apply, LinearEquiv.symm_apply_apply]
    exact MeasurePreserving.id _)
  let C := torusCoordinateHomeomorph (𝟙 G) e T i hi I e₀ hG.isRationalLeviSubgroup_id
  let ν₀ := normalizedPositiveHaarMeasure F G T i hi I e₀ hs.1.2
  have := normalizedPositiveHaarMeasure_isHaarMeasure F G T i hi I e₀ hs.1.2
  have := normalizedPositiveHaarMeasure_sigmaFinite F G T i hi I e₀ hs.1.2
  have hC (b : intrinsicSubgroup F T) : C b =
      parameterCoordinates F G e (characterLog F G (positivePointMap F G T i b)) := by
    rw [show C b = _ from torusCoordinateHomeomorph_apply (𝟙 G) e T i hi I e₀
      hG.isRationalLeviSubgroup_id b, map_identity]
  have := positiveIsTopologicalGroup F T I e₀
  have := isAddHaarMeasure_map_of_map_mul ν₀ C
    (torusCoordinateHomeomorph_mul (𝟙 G) e T i hi I e₀ hG.isRationalLeviSubgroup_id)
  have hA' : MeasurePreserving A (Measure.map C ν₀) (Measure.map C ν₀) := by
    rw [Measure.isAddLeftInvariant_eq_smul (Measure.map C ν₀) volume]
    exact ⟨hA.measurable, by rw [Measure.map_smul _ hA.measurable.aemeasurable, hA.map_eq]⟩
  let t := C.symm ∘ A ∘ C
  have ht : MeasurePreserving t ν₀ ν₀ := by
    have hc : MeasurePreserving C ν₀ (Measure.map C ν₀) := ⟨C.continuous.measurable, rfl⟩
    exact (MeasurePreserving.symm C.toMeasurableEquiv hc).comp (hA'.comp hc)
  have hp (b : intrinsicSubgroup F T) : positivePointMap F G T i (t b) =
      map F G G j.hom (positivePointMap F G T i b) := by
    have hb : map F G G j.hom (positivePointMap F G T i b) ∈ imageSubgroup F T G i := by
      rw [← canonicalSubgroup_eq_imageSubgroup F G]
      apply map_mem_canonicalSubgroup j
      rw [canonicalSubgroup_eq_imageSubgroup F G]
      exact ⟨b.val, b.property, rfl⟩
    obtain ⟨b', hb', he⟩ := hb
    have he' : positivePointMap F G T i ⟨b', hb'⟩ =
        map F G G j.hom (positivePointMap F G T i b) := he
    refine (congrArg (positivePointMap F G T i) (C.injective ?_)).trans he'
    rw [hC ⟨b', hb'⟩, he', hcoord, ← hC b]
    exact C.apply_symm_apply _
  refine (measurePreserving_normOneDecomposition F G T i hi I e₀ hs.1.2).of_semiconj
    (ht.prod (normOneHaar hG j)) ?_ (adelicIso j).continuous.measurable
  intro z
  change positivePointMap F G T i (t z.1) * map F G G j.hom z.2.val =
    map F G G j.hom (positivePointMap F G T i z.1 * z.2.val)
  rw [hp, map_mul]

variable {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {D : InductionData F G}
  {X Y : InducingParabolic D M} {σ₀ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}

local notation "MA" => AdelicGroupPoints F M

private theorem parabolic_height (t : X.Transport Y σ₀) :
    ∃ A : (Fin X.n → ℝ) →ₗ[ℝ] (Fin Y.n → ℝ), MeasurePreserving A volume volume ∧
      ∀ x, parameterCoordinates F Y.P Y.e (characterLog F Y.P (map F X.P Y.P t.parabolic.hom x)) =
        A (parameterCoordinates F X.P X.e (characterLog F X.P x)) := by
  obtain ⟨hfree, hfin⟩ := X.r.rationalCharacters_free_finite D.hG
  have hi := X.r.isCompatible.levi.characterRestrict_bijective.injective
  have hr : Function.RightInverse (characterRestrict X.π) (characterRestrict X.l) := by
    intro χ
    change ((characterRestrict X.l).comp (characterRestrict X.π)) χ = χ
    rw [← characterRestrict_comp, X.hπ, characterRestrict_id]
    rfl
  have hπ : Function.Bijective (characterRestrict X.π) :=
    ⟨hr.injective, fun χ => ⟨characterRestrict X.l χ, hi (hr _)⟩⟩
  refine height_change t.parabolic.hom (X.π ≫ 𝟙 M ≫ Y.l) (bijective_iso t.parabolic)
    ?_ X.e Y.e t.compatible.charts
  rw [Category.id_comp, characterRestrict_comp]
  exact hπ.comp Y.r.isCompatible.levi.characterRestrict_bijective

private theorem transport_map {P Q : GroupScheme (Spec (CommRingCat.of F))}
    (t : X.Transport Y σ₀) (j : P ≅ Q) (p : P ⟶ G) (q : Q ⟶ G)
    (h : p ≫ t.ambient.hom = j.hom ≫ q) (x : AdelicGroupPoints F P) :
    σ₀ (map F P G p x) = map F Q G q (map F P Q j.hom x) := by
  rw [← t.adelic, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom, h]

private theorem transport_range {P Q : GroupScheme (Spec (CommRingCat.of F))}
    (t : X.Transport Y σ₀) (j : P ≅ Q) (p : P ⟶ G) (q : Q ⟶ G)
    (h : p ≫ t.ambient.hom = j.hom ≫ q) :
    (map F Q G q).toMonoidHom.range = (map F P G p).toMonoidHom.range.map σ₀.toMonoidHom := by
  ext g
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (adelicIso j).surjective y
    exact ⟨_, ⟨x, rfl⟩, transport_map t j p q h x⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (transport_map t j p q h x).symm⟩

private theorem transport_rational {P Q : GroupScheme (Spec (CommRingCat.of F))}
    (j : P ≅ Q) (x : AdelicGroupPoints F P) :
    map F P Q j.hom x ∈ rationalSubgroup F Q ↔ x ∈ rationalSubgroup F P := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Q.affinePointsTarget j.inv (CommAlgCat.of F F) y, ?_⟩
    rw [← map_rational, hy, ← map_comp_apply_of_hom, j.hom_inv_id, map_identity]
  · rintro ⟨y, rfl⟩
    exact ⟨_, (map_rational j.hom y).symm⟩

private theorem transport_subgroups (t : X.Transport Y σ₀) :
    parabolicUnipotentImage F Y.p Y.iU =
      (parabolicUnipotentImage F X.p X.iU).map σ₀.toMonoidHom ∧
    parabolicQuotientSubgroup F Y.p Y.iU Y.l =
      (parabolicQuotientSubgroup F X.p X.iU X.l).map σ₀.toMonoidHom := by
  have hu := transport_range t t.radical (X.iU ≫ X.p) (Y.iU ≫ Y.p) (by
    rw [Category.assoc, t.mapP, ← Category.assoc, t.mapU, Category.assoc])
  refine ⟨hu, ?_⟩
  unfold parabolicQuotientSubgroup parabolicUnipotentImage
  rw [Subgroup.map_sup, hu]
  congr 1
  have hm := transport_map t t.levi (X.l ≫ X.p) (Y.l ≫ Y.p) (by
    rw [Category.assoc, t.mapP, ← Category.assoc, t.mapM, Category.assoc])
  ext g
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := (adelicIso t.levi).surjective (rational F M y)
    change map F M M t.levi.hom x = rational F M y at hx
    obtain ⟨w, rfl⟩ := (transport_rational t.levi x).mp ⟨y, hx.symm⟩
    refine ⟨_, ⟨w, rfl⟩, ?_⟩
    exact (hm _).trans (congrArg (map F M G (Y.l ≫ Y.p)) hx)
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := (transport_rational t.levi (rational F M x)).mpr ⟨x, rfl⟩
    exact ⟨y, (congrArg (map F M G (Y.l ≫ Y.p)) hy).trans (hm _).symm⟩

private theorem equivariant (t : X.Transport Y σ₀) {v : GA → ℂ}
    (hv : IsSplitComponentEquivariant X.p X.l v) :
    IsSplitComponentEquivariant Y.p Y.l (v ∘ σ₀.symm) := by
  intro a ha g
  let b := map F M M t.levi.inv a
  have hb := map_mem_canonicalSubgroup t.levi.symm ha
  have h : map F X.P Y.P t.parabolic.hom (map F M X.P X.l b) = map F M Y.P Y.l a := by
    unfold b
    rw [← map_comp_apply_of_hom X.l, t.mapM, ← map_comp_apply_of_hom t.levi.inv,
      Iso.inv_hom_id_assoc]
  have he : σ₀.symm (map F Y.P G Y.p (map F M Y.P Y.l a)) =
      map F X.P G X.p (map F M X.P X.l b) := by
    apply σ₀.injective
    rw [σ₀.apply_symm_apply, transport_map t t.parabolic X.p Y.p t.mapP, h]
  have hhalf := parameterPower_pullback t.parabolic.hom (halfModulusParameter F Y.P)
    (map F M X.P X.l b)
  rw [(modulusParameterIsomorphism t.parabolic).2, h] at hhalf
  rw [Function.comp_apply, Function.comp_apply, map_mul, he, hv b hb, hhalf]


open ParabolicIwasawaMeasure InducedInnerProductIntegrable

local notation "Γ(" X ")" => parabolicQuotientSubgroup F (InducingParabolic.p X)
  (InducingParabolic.iU X) (InducingParabolic.l X)
local notation "lev(" X ")" => fun m => map F (InducingParabolic.P X) G (InducingParabolic.p X)
  (map F M (InducingParabolic.P X) (InducingParabolic.l X) m)
local notation "dK(" X ")" => compactHaarProbability F G D.K (IsIwasawaCompact.isCompact (InducingParabolic.hK X))
local notation "dM(" X ")" => discreteQuotientMeasure (rationalSubgroup F M)
  (isDiscrete_rationalSubgroup F M) (InducingParabolic.μM X)

private theorem principal_inv {f : GA → ℝ} (hf : ∀ a ∈ Γ(X), ∀ g, f (a * g) = f g) :
    ∀ a ∈ principalParabolic X.p, ∀ g, f (a * g) = f g := by
  have := X.hMul
  intro a ha
  exact hf _ (mem_parabolicQuotientSubgroup_of_rational_range X.iU X.l X.hUR ha.1 ha.2)

private theorem principal_transport (t : X.Transport Y σ₀) {f : GA → ℝ}
    (hf : ∀ a ∈ Γ(Y), ∀ g, f (a * g) = f g) :
    (∫⁻ z, ENNReal.ofReal (f z.out) ∂principalParabolicMeasure Y.p) =
      ∫⁻ z, ENNReal.ofReal (f (σ₀ z.out)) ∂principalParabolicMeasure X.p := by
  let u := adelicIso t.ambient
  have hu (x : GA) : u x = σ₀ x := t.adelic x
  have hi (x : GA) : u x ∈ principalParabolic Y.p ↔ x ∈ principalParabolic X.p := by
    change map F G G t.ambient.hom x ∈ rationalSubgroup F G ∧
      u x ∈ (map F Y.P G Y.p).toMonoidHom.range ↔ _
    rw [transport_rational, transport_range t t.parabolic X.p Y.p t.mapP, hu]
    exact and_congr Iff.rfl (Subgroup.mem_map_iff_mem (f := σ₀.toMonoidHom) σ₀.injective)
  let E := measurableEquivOfMulEquiv u _ _ hi
  have hE : MeasurePreserving E (principalParabolicMeasure X.p) (principalParabolicMeasure Y.p) :=
    measurePreserving_discreteQuotientMeasure u _ _ hi _ _ _ _ (ambientHaar D.hG t.ambient)
  rw [← hE.map_eq, lintegral_map_equiv _ E]
  apply lintegral_congr
  intro z
  have hz : E z = mk (principalParabolic Y.p) (σ₀ z.out) := by
    rw [← hu]
    exact congrArg E (Quotient.out_eq z).symm
  rw [hz, out_mk_of_invariant _ f (principal_inv hf)]

/-- The integrability equivalence handles the case when both extended integrals
are infinite. In the finite case compare the real integrals. -/
private theorem nonneg_compare {S T : Type} [MeasurableSpace S] [MeasurableSpace T]
    {α : Measure S} {β : Measure T} {f : S → ℝ} {g : T → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y)
    (hi : Integrable (fun x => (f x : ℂ)) α ↔ Integrable (fun y => (g y : ℂ)) β)
    (he : (∫ x, (f x : ℂ) ∂α) = ∫ y, (g y : ℂ) ∂β) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂α) = ∫⁻ y, ENNReal.ofReal (g y) ∂β := by
  have h : Integrable f α ↔ Integrable g β := by
    constructor
    · intro h
      exact (hi.mp h.ofReal).re
    · intro h
      exact (hi.mpr h.ofReal).re
  by_cases hfi : Integrable f α
  · rw [integral_complex_ofReal, integral_complex_ofReal] at he
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf₀),
      ← ofReal_integral_eq_lintegral_ofReal (h.mp hfi) (Filter.Eventually.of_forall hg₀),
      Complex.ofReal_injective he]
  · have hgi := mt h.mpr hfi
    trans ∞
    · exact top_unique (le_of_not_gt fun hu => hfi ⟨hf.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf₀)).mpr hu⟩)
    · exact (top_unique (le_of_not_gt fun hu => hgi ⟨hg.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg₀)).mpr hu⟩)).symm

private def density (X : InducingParabolic D M) (f : GA → ℝ) (k : D.K) (m : MA) : ℝ :=
  inverseModulus X.l m * f (lev(X) m * k.val)

private theorem density_inv {f : GA → ℝ} (hf : ∀ a ∈ Γ(X), ∀ g, f (a * g) = f g)
    (k : D.K) : ∀ a ∈ rationalSubgroup F M, ∀ m, density X f k (a * m) = density X f k m := by
  rintro _ ⟨a, rfl⟩ m
  dsimp only [density]
  rw [inverseModulus_rational_mul, map_mul, map_mul, mul_assoc,
    hf _ (map_map_mem_parabolicQuotientSubgroup X.p X.iU X.l ⟨a, rfl⟩)]

private theorem density_cont (X : InducingParabolic D M) {f : GA → ℝ} (hf : Continuous f) :
    Continuous (fun z : D.K × MA => density X f z.1 z.2) :=
  ((continuous_inverseModulus X.l).comp continuous_snd).mul
    (hf.comp (((map F X.P G X.p).continuous.comp ((map F M X.P X.l).continuous.comp
      continuous_snd)).mul (continuous_subtype_val.comp continuous_fst)))

private theorem positive_iwasawa {f : GA → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hf : ∀ a ∈ Γ(X), ∀ g, f (a * g) = f g) :
    (∫⁻ z, ENNReal.ofReal (f z.out) ∂principalParabolicMeasure X.p) =
      ∫⁻ k, ∫⁻ z, ENNReal.ofReal (density X f k z.out) ∂dM(X) ∂dK(X) := by
  have := X.hMul
  have : SFinite (dM(X)) := InducedInnerProductSesquilinear.sFinite_discreteQuotientMeasure X.μM
  have hcont := InducedInnerProductSesquilinear.continuous_prod_out (rationalSubgroup F M)
    (fun z : D.K × MA => density X f z.1 z.2) (density_cont X hc) (density_inv hf)
  have hmeas := measurable_out_of_invariant _ hc.measurable (principal_inv hf)
  obtain ⟨hi, he⟩ := quotientIwasawa X.p X.iU X.l X.hK.isCompact X.μM X.hUR X.hμM
    (fun g => (f g : ℂ)) (Complex.continuous_ofReal.comp hc)
    (fun a ha g => congrArg Complex.ofReal (hf a ha g))
  rw [← lintegral_prod _ hcont.measurable.ennreal_ofReal.aemeasurable]
  refine nonneg_compare hmeas hcont.measurable (fun _ => hn _)
    (fun _ => mul_nonneg (norm_nonneg _) (hn _)) ?_ ?_
  · simpa only [density, Complex.ofReal_mul] using hi
  · simpa only [density, Complex.ofReal_mul] using he

private def square (X : InducingParabolic D M) (v : GA → ℂ) (g : GA) : ℝ :=
  X.β (X.hK.heightCoordinates X.e g) * ‖v g‖ ^ 2

private theorem square_cont (X : InducingParabolic D M) {v : GA → ℂ} (hc : Continuous v) :
    Continuous (square X v) :=
  (X.hβ.1.comp (X.hK.continuous_heightCoordinates X.e)).mul (hc.norm.pow 2)

private theorem square_nonneg (X : InducingParabolic D M) (v : GA → ℂ) (g : GA) :
    0 ≤ square X v g := mul_nonneg (X.hβ.2.2.1 _) (sq_nonneg _)

private theorem square_inv {v : GA → ℂ} (hv : IsLeftInvariantUnder F G Γ(X) v) :
    ∀ a ∈ Γ(X), ∀ g, square X v (a * g) = square X v g := by
  intro a ha g
  simp only [square, IsIwasawaCompact.heightCoordinates,
    X.hK.height_leftInvariant_parabolic X.iU X.l X.hUR.1.isUnipotent a ha, hv a ha]

private def slice (X : InducingParabolic D M) (B : (Fin X.n → ℝ) → ℝ)
    (v : GA → ℂ) (k : D.K) (m : MA) : ℝ≥0∞ :=
  ENNReal.ofReal (inducedWeight X.l X.e B m) * ‖v (lev(X) m * k.val)‖ₑ ^ 2

private theorem density_slice (X : InducingParabolic D M) (B : (Fin X.n → ℝ) → ℝ)
    (v : GA → ℂ) (k : D.K) (m : MA) (f : GA → ℝ)
    (hf : f (lev(X) m * k.val) =
      B (parameterCoordinates F X.P X.e (characterLog F X.P (map F M X.P X.l m))) *
        ‖v (lev(X) m * k.val)‖ ^ 2) :
    ENNReal.ofReal (density X f k m) = slice X B v k m := by
  unfold density slice inducedWeight inverseModulus
  rw [hf, ← mul_assoc, mul_comm ‖_‖, ENNReal.ofReal_mul' (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem square_slice (X : InducingParabolic D M) (v : GA → ℂ) (k : D.K) (m : MA) :
    ENNReal.ofReal (density X (square X v) k m) = slice X X.β v k m := by
  apply density_slice
  have h := X.hK.height_eq k.property (show lev(X) m * k.val = _ from rfl)
  simp only [square, IsIwasawaCompact.heightCoordinates, h]

private theorem norm_quotient {v : GA → ℂ} (hc : Continuous v)
    (hv : IsLeftInvariantUnder F G Γ(X) v) :
    eLpNorm (inducedRestriction D.K X.p X.l v) 2 X.measure =
      (∫⁻ z, ENNReal.ofReal (square X v z.out) ∂principalParabolicMeasure X.p) ^ ((1:ℝ) / 2) := by
  have hcont : Continuous (inducedRestriction D.K X.p X.l v) := by
    unfold inducedRestriction
    apply LeftCosetSpace.continuous_out_of_invariant _ (fun (k : D.K) m => v (lev(X) m * k.val))
    · exact hc.comp (((map F X.P G X.p).continuous.comp
        ((map F M X.P X.l).continuous.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst))
    · exact fun k _ hx m => form_rational_mul hv hx m k
  let ν := (dK(X)).prod (dM(X))
  let w : D.K × RationalQuotient F M → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (inducedWeight X.l X.e X.β x.2.out)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    ((measurable_inducedWeight_out X.l X.e X.β X.hβ.1).comp measurable_snd)
  have : SFinite (dM(X)) := InducedInnerProductSesquilinear.sFinite_discreteQuotientMeasure X.μM
  change eLpNorm _ 2 (ν.withDensity w) = _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hcont.aestronglyMeasurable, ENNReal.toReal_ofNat,
    positive_iwasawa (square_cont X hc) (square_nonneg X v) (square_inv hv)]
  simp only [ENNReal.rpow_two]
  have hm := hcont.measurable.enorm.pow_const (2 : ℕ)
  rw [lintegral_withDensity_eq_lintegral_mul ν hw hm, lintegral_prod _ (hw.mul hm).aemeasurable]
  exact congrArg (fun r : ℝ≥0∞ => r ^ ((1:ℝ) / 2))
    (lintegral_congr fun k => lintegral_congr fun z => (square_slice X v k z.out).symm)

private theorem cutoff_mass (X : InducingParabolic D M) :
    (∫⁻ y, ENNReal.ofReal (X.β y)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (X.hβ.1.integrable_of_hasCompactSupport X.hβ.2.1)
    (Filter.Eventually.of_forall X.hβ.2.2.1), X.hβ.2.2.2, ENNReal.ofReal_one]

private theorem slice_measurable (X : InducingParabolic D M) {v : GA → ℂ} (hc : Continuous v)
    (k : D.K) {B : (Fin X.n → ℝ) → ℝ} (hB : Continuous B) : Measurable (slice X B v k) :=
  (continuous_inducedWeight X.l X.e B hB).measurable.ennreal_ofReal.mul
    ((hc.comp (((map F X.P G X.p).continuous.comp (map F M X.P X.l).continuous).mul
      continuous_const)).measurable.enorm.pow_const 2)

private theorem slice_inv {v : GA → ℂ} (hv : IsLeftInvariantUnder F G Γ(X) v)
    (k : D.K) (B : (Fin X.n → ℝ) → ℝ) :
    ∀ a ∈ rationalSubgroup F M, ∀ m, slice X B v k (a * m) = slice X B v k m := by
  intro a ha m
  dsimp only [slice]
  rw [inducedWeight_rational_mul X.l X.e B ha, form_rational_mul hv ha]

private theorem slice_factor {v : GA → ℂ} (hv : IsSplitComponentEquivariant X.p X.l v)
    (k : D.K) (B : (Fin X.n → ℝ) → ℝ) (b : intrinsicSubgroup F X.A) (n : normOneSubgroup F M) :
    slice X B v k (positivePointMap F M X.A X.a b * n.val) =
      ENNReal.ofReal (B (parameterCoordinates F X.P X.e (characterLog F X.P
        (map F M X.P X.l (positivePointMap F M X.A X.a b))))) * ‖v (lev(X) n.val * k.val)‖ₑ ^ 2 := by
  have hb : positivePointMap F M X.A X.a b ∈ canonicalSubgroup F M := by
    rw [← imageSubgroup_eq_canonicalSubgroup X.r.isCompatible.splitComponent]
    exact ⟨b.val, b.property, rfl⟩
  dsimp only [slice, inducedWeight]
  rw [characterLog_map_mul_right X.l n.2, parameterPower_map_mul_right _ X.l n.2,
    form_canonical_mul hv hb, ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm,
    enorm_mul, mul_pow]
  exact enorm_aux₂ (enorm_modulus_mul_half_sq _)

set_option maxHeartbeats 1000000 in
/-- At fixed compact coordinate, the norm-one integral does not involve the cutoff.
The split factor is the mass of the cutoff times a fixed Haar scalar. -/
private theorem slice_independent (X : InducingParabolic D M) {v : GA → ℂ} (hc : Continuous v)
    (hv : IsLeftInvariantUnder F G Γ(X) v) (hs : IsSplitComponentEquivariant X.p X.l v)
    (k : D.K) : ∃ c : ℝ≥0∞, ∀ B : (Fin X.n → ℝ) → ℝ, Continuous B →
      (∫⁻ y, ENNReal.ofReal (B y)) = 1 → (∫⁻ q, slice X B v k q.out ∂dM(X)) = c := by
  obtain ⟨I, hIfin, ⟨eA⟩⟩ := X.hA
  let : Fintype I := Fintype.ofFinite I
  have hl := X.r.isCompatible.levi
  have ha := X.r.isCompatible.splitComponent
  obtain ⟨hi, hfi⟩ := characterRestriction F M hl.isConnectedReductive X.A X.a ha
  have := hfi
  let C := torusCoordinateHomeomorph X.l X.e X.A X.a hi I eA hl
  let ν := normalizedPositiveHaarMeasure F M X.A X.a hi I eA ha.1.2
  have := positiveIsTopologicalGroup F X.A I eA
  have := normalizedPositiveHaarMeasure_isHaarMeasure F M X.A X.a hi I eA ha.1.2
  have := isAddHaarMeasure_map_of_map_mul ν C
    (torusCoordinateHomeomorph_mul X.l X.e X.A X.a hi I eA hl)
  let g : normOneSubgroup F M → ℝ≥0∞ := fun n => ‖v (lev(X) n.val * k.val)‖ₑ ^ 2
  let S := fundamentalDomain (rationalNormOneSubgroup F M) (isDiscrete_rationalNormOneSubgroup F M)
  refine ⟨(Measure.haarScalarFactor X.μM Measure.haar : ℝ≥0∞) *
    ((Measure.addHaarScalarFactor (Measure.map C ν) volume : ℝ≥0∞) *
      ∫⁻ n in S, g n ∂Measure.haar), ?_⟩
  intro B hB hm
  have he : (∫⁻ b, ENNReal.ofReal (B (C b)) ∂ν) =
      (Measure.addHaarScalarFactor (Measure.map C ν) volume : ℝ≥0∞) := by
    rw [← lintegral_map hB.measurable.ennreal_ofReal C.continuous.measurable]
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul (Measure.map C ν) volume]
    rw [lintegral_smul_measure, hm, ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← he]
  refine (lintegral_discreteQuotientMeasure (rationalSubgroup F M)
    (isDiscrete_rationalSubgroup F M) X.μM (slice_measurable X hc k hB) (slice_inv hv k B)).trans ?_
  refine setLIntegral_fundamentalDomain_eq X.a hi I eA ha.1.2 X.μM (slice_measurable X hc k hB)
    (fun b => ENNReal.ofReal (B (C b))) (hB.comp C.continuous).measurable.ennreal_ofReal
    (g := g) ?_ ?_ ?_
  · exact (hc.comp (((map F X.P G X.p).continuous.comp ((map F M X.P X.l).continuous.comp
      continuous_subtype_val)).mul continuous_const)).measurable.enorm.pow_const 2
  · intro b n
    rw [show C b = _ from torusCoordinateHomeomorph_apply X.l X.e X.A X.a hi I eA hl b]
    exact slice_factor hs k B b n
  · intro a n
    change ‖v (map F X.P G X.p (map F M X.P X.l (a.val.val * n.val)) * k.val)‖ₑ ^ 2 = _
    rw [form_rational_mul hv ((mem_rationalNormOneSubgroup_iff _).mp a.2)]

private theorem transport_slice (t : X.Transport Y σ₀) {v : GA → ℂ} (hc : Continuous v)
    (hv : IsLeftInvariantUnder F G Γ(X) v) (hs : IsSplitComponentEquivariant X.p X.l v)
    (k : D.K) :
    (∫⁻ q, ENNReal.ofReal (density X (square Y (v ∘ σ₀.symm) ∘ σ₀) k q.out) ∂dM(X)) =
      ∫⁻ q, ENNReal.ofReal (density X (square X v) k q.out) ∂dM(X) := by
  obtain ⟨A, hA, hcoord⟩ := parabolic_height t
  let u := Y.hK.heightCoordinates Y.e (σ₀ k.val)
  let B := fun y => Y.β (A y + u)
  have hB : Continuous B := Y.hβ.1.comp
    (A.continuous_of_finiteDimensional.add continuous_const)
  have hm : (∫⁻ y, ENNReal.ofReal (B y)) = 1 :=
    (((measurePreserving_add_right volume u).comp hA).lintegral_comp
      Y.hβ.1.measurable.ennreal_ofReal).trans (cutoff_mass Y)
  obtain ⟨c, he⟩ := slice_independent X hc hv hs k
  trans c
  · rw [← he B hB hm]
    refine lintegral_congr fun q => density_slice X B v k q.out _ ?_
    dsimp only [Function.comp_apply, square, B, u]
    rw [σ₀.symm_apply_apply, map_mul, transport_map t t.parabolic X.p Y.p t.mapP,
      Y.hK.heightCoordinates_map_mul, hcoord]
  · rw [← he X.β X.hβ.1 (cutoff_mass X)]
    exact lintegral_congr fun q => (square_slice X v k q.out).symm

private theorem norm_transport (t : X.Transport Y σ₀) {v : GA → ℂ} (hc : Continuous v)
    (hv : IsLeftInvariantUnder F G Γ(X) v) (hs : IsSplitComponentEquivariant X.p X.l v) :
    eLpNorm (inducedRestriction D.K Y.p Y.l (v ∘ σ₀.symm)) 2 Y.measure =
      eLpNorm (inducedRestriction D.K X.p X.l v) 2 X.measure := by
  have hσ : Continuous σ₀ := by
    rw [show ⇑σ₀ = ⇑(adelicIso t.ambient) from funext fun x => (t.adelic x).symm]
    exact (adelicIso t.ambient).continuous
  have hσ' : Continuous σ₀.symm := by
    have he : ⇑σ₀.symm = ⇑(adelicIso t.ambient).symm := by
      funext x
      apply σ₀.injective
      rw [σ₀.apply_symm_apply, ← t.adelic]
      exact ((adelicIso t.ambient).apply_symm_apply x).symm
    rw [he]
    exact (adelicIso t.ambient).symm.continuous
  have hY : IsLeftInvariantUnder F G Γ(Y) (v ∘ σ₀.symm) := by
    intro a ha g
    rw [(transport_subgroups t).2] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    change v (σ₀.symm (σ₀ b * g)) = _
    rw [map_mul, σ₀.symm_apply_apply, hv _ hb]
    rfl
  have hf : ∀ a ∈ Γ(X), ∀ g, (square Y (v ∘ σ₀.symm) ∘ σ₀) (a * g) =
      (square Y (v ∘ σ₀.symm) ∘ σ₀) g := by
    intro a ha g
    have ha' : σ₀ a ∈ Γ(Y) := by
      rw [(transport_subgroups t).2]
      exact ⟨a, ha, rfl⟩
    simp only [Function.comp_apply, map_mul, square_inv hY _ ha']
  rw [norm_quotient (hc.comp hσ') hY, norm_quotient hc hv,
    principal_transport t (square_inv hY)]
  have hfirst := positive_iwasawa ((square_cont Y (hc.comp hσ')).comp hσ)
    (fun g => square_nonneg Y (v ∘ σ₀.symm) (σ₀ g)) hf
  simp only [Function.comp_apply] at hfirst
  rw [hfirst, positive_iwasawa (square_cont X hc) (square_nonneg X v) (square_inv hv)]
  exact congrArg (fun r : ℝ≥0∞ => r ^ ((1:ℝ) / 2)) (lintegral_congr (transport_slice t hc hv hs))

end NormComparison

open NormComparison

/-- Rational transport preserves the normalized transformation law and the extended
weighted restriction norm, with independent normalized cutoffs on the two sides. -/
theorem inducedTransportNorm : InducedTransportNormStatement := by
  intro F _ _ G _ _ _ D M _ _ X Y σ₀ t
  obtain ⟨hu, hq⟩ := transport_subgroups t
  refine ⟨hu, hq, ?_⟩
  intro v hc hv hs
  exact ⟨equivariant t hs, norm_transport t hc hv hs⟩

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
