import Langlands.TraceFormula.Ordinary.CentralLift
import Langlands.Global.AdelicPositiveDecompositionProof
import Langlands.Global.AdelicGroupHaarMeasure

/-! # The central fibres of the adelic height and projection of norm-one tests -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary.CentralFibre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "ℓ" => ContinuousMonoidHom.toMonoidHom (characterLogHom F G)

variable (Z₀ : Subgroup (AdelicGroupPoints F G))

/-- The subgroup of adelic points whose height belongs to the image of `Z₀`. -/
def domain (Z₀ : Subgroup A) : Subgroup A := (Z₀.map ℓ).comap ℓ

theorem mem_domain (x : A) : x ∈ domain Z₀ ↔ ∃ z : Z₀, z.val * x ∈ H := by
  rw [← characterLogHom_ker]
  change (∃ y, y ∈ Z₀ ∧ ℓ y = ℓ x) ↔ ∃ z : Z₀, ℓ (z.val * x) = 1
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨⟨y⁻¹, Z₀.inv_mem hy⟩, by change ℓ (y⁻¹ * x) = 1; rw [map_mul, map_inv, he, inv_mul_cancel]⟩
  · rintro ⟨z, hz⟩
    rw [map_mul] at hz
    exact ⟨z.val⁻¹, Z₀.inv_mem z.property, by rw [map_inv, inv_eq_of_mul_eq_one_right hz]⟩

/-- For an adelic image of a connected reductive subgroup this gives the image
of the real character dual in the definition of the height condition. -/
theorem mem_domain_map {B : GroupScheme (Spec (CommRingCat.of F))}
    (hB : IsConnectedReductive B) (i : B ⟶ G) (x : A) :
    x ∈ domain (AdelicGroupPoints.map F B G i).toMonoidHom.range ↔
      characterLog F G x ∈ LinearMap.range (realCharacterDualMap F B G i) := by
  have := hB.isAffineHom
  let : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  obtain ⟨T, j, hj⟩ := (splitComponentStatement F B hB).1
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hB hj
  let := characterRestrictionFiniteIndexStatement F B hB T j hj
  obtain ⟨I, hI, ⟨e⟩⟩ := hj.1.1.1
  let : Fintype I := Fintype.ofFinite I
  have hsurj := PositiveRealTorus.characterLog_surjective F B T j hinj I e
  change (∃ y, (∃ z, AdelicGroupPoints.map F B G i z = y) ∧
    characterLog F G y = characterLog F G x) ↔ _
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, he⟩
    exact ⟨characterLog F B z, (characterLog_map F B G i z).symm.trans he⟩
  · rintro ⟨l, hl⟩
    obtain ⟨z, rfl⟩ := hsurj l
    exact ⟨_, ⟨z, rfl⟩, (characterLog_map F B G i z).trans hl⟩

/-- The subgroup of `H` acting on every nonempty central fibre. -/
def kernel (Z₀ : Subgroup A) : Subgroup H := Z₀.comap (normOneSubgroup F G).subtype

def inclusion : kernel Z₀ →* Z₀ where
  toFun z := ⟨z.val.val, z.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def ofNormOne : H →* domain Z₀ where
  toFun x := ⟨x.val, (mem_domain Z₀ x.val).mpr ⟨1, by simp⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def ofCentral : Z₀ →* domain Z₀ where
  toFun z := ⟨z.val, (mem_domain Z₀ z.val).mpr ⟨z⁻¹, by simp⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A point of the torsor of central translations that kill the given height. -/
def shift (x : domain Z₀) : Z₀ := ((mem_domain Z₀ _).mp x.property).choose

theorem shift_mem (x : domain Z₀) : (shift Z₀ x).val * x.val ∈ H :=
  ((mem_domain Z₀ _).mp x.property).choose_spec

variable [IsAffine G.X.left] (dz : Measure (kernel Z₀)) (ζ : Z₀ →* Circle)

/-- The integral on `Z(𝔸)_x`, using the translate of Haar measure on the kernel. -/
def project (f : C_c(H, ℂ)) (x : domain Z₀) : ℂ :=
  (ζ (shift Z₀ x) : ℂ) * CentralLift.project dz (ζ.comp (inclusion Z₀)) f
    ⟨_, shift_mem Z₀ x⟩

variable [Measure.IsMulRightInvariant dz]

theorem project_eq (f : C_c(H, ℂ)) (x : domain Z₀) (z : Z₀) (hz : z.val * x.val ∈ H) :
    project Z₀ dz ζ f x = (ζ z : ℂ) * CentralLift.project dz (ζ.comp (inclusion Z₀)) f
      ⟨z.val * x.val, hz⟩ := by
  let t : H := ⟨z.val * x.val, hz⟩
  let s := shift Z₀ x
  have hw : s.val * z.val⁻¹ ∈ H := by
    have h := (normOneSubgroup F G).mul_mem (shift_mem Z₀ x) ((normOneSubgroup F G).inv_mem hz)
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using h
  let w : kernel Z₀ := ⟨⟨_, hw⟩, Z₀.mul_mem s.property (Z₀.inv_mem z.property)⟩
  have he : (⟨_, shift_mem Z₀ x⟩ : H) = w.val * t := by
    apply Subtype.ext
    change s.val * x.val = s.val * z.val⁻¹ * (z.val * x.val)
    rw [mul_assoc, inv_mul_cancel_left]
  have hw' : (ζ.comp (inclusion Z₀)) w = ζ s * (ζ z)⁻¹ := by
    change ζ (s * z⁻¹) = _
    rw [map_mul, map_inv]
  unfold project
  rw [he, CentralLift.project_mul, hw', Circle.coe_mul, Circle.coe_inv]
  change (ζ s : ℂ) * (((ζ s : ℂ) * (ζ z : ℂ)⁻¹)⁻¹ * _) = _
  field_simp
  rfl

/-- Coordinates `u ↦ u z` on the fibre give Arthur's integral including its character. -/
theorem project_integral (f : C_c(H, ℂ)) (x : domain Z₀) (z : Z₀) (hz : z.val * x.val ∈ H) :
    project Z₀ dz ζ f x = ∫ u : kernel Z₀,
      f (u.val * ⟨z.val * x.val, hz⟩) * (ζ (inclusion Z₀ u * z) : ℂ) ∂dz := by
  rw [project_eq Z₀ dz ζ f x z hz, CentralLift.project, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [MonoidHom.comp_apply, map_mul, Circle.coe_mul]
  ring

@[simp] theorem project_normOne (f : C_c(H, ℂ)) (x : H) :
    project Z₀ dz ζ f (ofNormOne Z₀ x) = CentralLift.project dz (ζ.comp (inclusion Z₀)) f x := by
  have hx : (1 : Z₀).val * (ofNormOne Z₀ x).val ∈ H := by simp [ofNormOne]
  rw [project_eq Z₀ dz ζ f _ 1 hx, map_one, Circle.coe_one, one_mul]
  congr 1
  exact Subtype.ext (one_mul x.val)

theorem project_mul (f : C_c(H, ℂ)) (a : Z₀) (x : domain Z₀) :
    project Z₀ dz ζ f (ofCentral Z₀ a * x) = (ζ a : ℂ)⁻¹ * project Z₀ dz ζ f x := by
  have he : (shift Z₀ x * a⁻¹).val * (ofCentral Z₀ a * x).val = (shift Z₀ x).val * x.val := by
    change (shift Z₀ x).val * a.val⁻¹ * (a.val * x.val) = _
    rw [mul_assoc, inv_mul_cancel_left]
  rw [project_eq Z₀ dz ζ f _ (shift Z₀ x * a⁻¹) (by rw [he]; exact shift_mem Z₀ x),
    map_mul, map_inv, Circle.coe_mul, Circle.coe_inv, mul_comm _ ((ζ a : ℂ)⁻¹), mul_assoc]
  unfold project
  congr 3
  exact Subtype.ext he

theorem project_eq_iff (f g : C_c(H, ℂ)) :
    project Z₀ dz ζ f = project Z₀ dz ζ g ↔ CentralLift.project dz (ζ.comp (inclusion Z₀)) f =
      CentralLift.project dz (ζ.comp (inclusion Z₀)) g := by
  constructor
  · intro he
    funext x
    simpa only [project_normOne] using congrFun he (ofNormOne Z₀ x)
  · intro he
    funext x
    rw [project, project, he]

/-- The support lies in the product of the central subgroup with the image of
the original compact support. -/
theorem compact_mod (f : C_c(H, ℂ)) :
    ∃ C : Set (domain Z₀), IsCompact C ∧ ∀ x, project Z₀ dz ζ f x ≠ 0 →
      ∃ z : Z₀, ofCentral Z₀ z * x ∈ C := by
  have hc : Continuous (ofNormOne Z₀) := continuous_subtype_val.subtype_mk _
  refine ⟨ofNormOne Z₀ '' tsupport f, f.hasCompactSupport.image hc, ?_⟩
  intro x hx
  let t : H := ⟨_, shift_mem Z₀ x⟩
  obtain ⟨u, hu⟩ : ∃ u : kernel Z₀, f (u.val * t) ≠ 0 := by
    by_contra! he
    apply hx
    rw [project_integral Z₀ dz ζ f x _ (shift_mem Z₀ x)]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u =>
      mul_eq_zero_of_left (he u) (ζ (inclusion Z₀ u * shift Z₀ x) : ℂ))
  refine ⟨inclusion Z₀ u * shift Z₀ x, u.val * t, subset_tsupport _ hu, ?_⟩
  exact Subtype.ext (mul_assoc u.val.val (shift Z₀ x).val x.val).symm

variable [IsFiniteMeasureOnCompacts dz]

omit [Measure.IsMulRightInvariant dz] in
/-- Absolute integrability in every translated coordinate system on the fibre. -/
theorem integrable_fibre (hZ : IsClosed (Z₀ : Set A)) (hc : Continuous ζ)
    (f : C_c(H, ℂ)) (t : H) (z : Z₀) :
    Integrable (fun u : kernel Z₀ => f (u.val * t) * (ζ (inclusion Z₀ u * z) : ℂ)) dz := by
  have hi : Continuous (inclusion Z₀) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hK : IsClosed (kernel Z₀ : Set H) := hZ.preimage continuous_subtype_val
  have hs : HasCompactSupport (fun u : kernel Z₀ => f (u.val * t)) :=
    (f.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight t)).comp_isClosedEmbedding
      hK.isClosedEmbedding_subtypeVal
  have hf : Continuous (fun u : kernel Z₀ => f (u.val * t)) :=
    f.continuous.comp (continuous_subtype_val.mul continuous_const)
  have hζ : Continuous (fun u : kernel Z₀ => (ζ (inclusion Z₀ u * z) : ℂ)) :=
    continuous_subtype_val.comp (hc.comp (hi.mul continuous_const))
  exact (hf.mul hζ).integrable_of_hasCompactSupport hs.mul_right

/-- Projection as a linear map on norm-one tests. -/
def projection (hZ : IsClosed (Z₀ : Set A)) (hc : Continuous ζ) :
    C_c(H, ℂ) →ₗ[ℂ] (domain Z₀ → ℂ) where
  toFun := project Z₀ dz ζ
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, project_integral Z₀ dz ζ _ x _ (shift_mem Z₀ x),
      CompactlySupportedContinuousMap.add_apply, add_mul]
    exact integral_add (integrable_fibre Z₀ dz ζ hZ hc f _ _) (integrable_fibre Z₀ dz ζ hZ hc g _ _)
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, project_integral Z₀ dz ζ _ x _ (shift_mem Z₀ x),
      CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul _ _

end Langlands.TraceFormula.Ordinary.CentralFibre
