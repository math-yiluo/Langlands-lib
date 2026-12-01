import Langlands.TraceFormula.MatchingAdelicCentralizers
import Langlands.Global.AdelicSplitCenterQuotient

/-! # The norm-one projection on an adelic centralizer -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] (r : RationalGroupPoints F G)

local notation "H" => normOneSubgroup F G
local notation "C" => Subgroup.centralizer (Set.singleton (rational F G r))
local notation "C₁" => twistedCentralizer (MonoidHom.id (normOneSubgroup F G)) (rationalNormOne F G r)

/-- Include the centralizer in the norm-one group into the full adelic centralizer. -/
def normOneCentralizerInclusion : C₁ →ₜ* C := by
  let f : C₁ →* AdelicGroupPoints F G := (H).subtype.comp (C₁).subtype
  have hmem (x : C₁) : f x ∈ C := by
    let z : H := x.val
    have hx : z ∈ C₁ := x.property
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at hx
    exact Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val hx)
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  exact { toMonoidHom := f.codRestrict C hmem
          continuous_toFun := hf.subtype_mk _ }

/-- Rational points of the centralizer, viewed in the norm-one group. -/
def principalNormOneCentralizer : Subgroup.centralizer {r} →* C₁ where
  toFun x := ⟨rationalNormOne F G x.val, by
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul]
    exact congrArg (rationalNormOne F G) (Subgroup.mem_centralizer_singleton_iff.mp x.property)⟩
  map_one' := Subtype.ext (map_one (rationalNormOne F G))
  map_mul' x y := Subtype.ext (map_mul (rationalNormOne F G) x.val y.val)

/-- The rational subgroup in the norm-one centralizer is the image of its rational points. -/
theorem range_principalNormOneCentralizer :
    (principalNormOneCentralizer r).range = (rationalNormOneSubgroup F G).subgroupOf C₁ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · rintro ⟨y, hy⟩
    let z : H := x.val
    change rationalNormOne F G y = z at hy
    have hx : z ∈ C₁ := x.property
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff, ← hy, ← map_mul, ← map_mul] at hx
    have he : y * r = r * y := rational_injective F G (congrArg Subtype.val hx)
    exact ⟨⟨y, Subgroup.mem_centralizer_singleton_iff.mpr he⟩, Subtype.ext hy⟩

variable (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)

/-- The centralizer projection used to remove the positive split component. -/
def normOneCentralizerProjection : C →ₜ* C₁ := by
  let p := normOneProjection F G T i hi I e hc
  have hmem (x : C) : p x.val ∈ C₁ := by
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
    have hx := congrArg p (Subgroup.mem_centralizer_singleton_iff.mp x.property)
    rw [map_mul, map_mul] at hx
    change p x.val * rationalNormOne F G r = rationalNormOne F G r * p x.val
    simpa only [p, normOneProjection_rational] using hx
  exact { toMonoidHom := (p.toMonoidHom.comp (C).subtype).codRestrict C₁ hmem
          continuous_toFun := (p.continuous.comp continuous_subtype_val).subtype_mk _ }

@[simp]
theorem normOneCentralizerProjection_inclusion (x : C₁) :
    normOneCentralizerProjection r T i hi I e hc (normOneCentralizerInclusion r x) = x := by
  apply Subtype.ext
  exact normOneProjection_normOne F G T i hi I e hc x.val

omit [IsAffine G.X.left] in
@[simp]
theorem normOneCentralizerInclusion_principal (x : Subgroup.centralizer {r}) :
    normOneCentralizerInclusion r (principalNormOneCentralizer r x) = principalCentralizer r x := rfl

@[simp]
theorem normOneCentralizerProjection_principal (x : Subgroup.centralizer {r}) :
    normOneCentralizerProjection r T i hi I e hc (principalCentralizer r x) =
      principalNormOneCentralizer r x := by
  apply Subtype.ext
  exact normOneProjection_rational F G T i hi I e hc x.val

/-- The kernel of the centralizer projection is exactly its positive subgroup. -/
theorem normOneCentralizerProjection_ker :
    (normOneCentralizerProjection r T i hi I e hc).toMonoidHom.ker =
      (imageSubgroup F T G i).subgroupOf C := by
  ext x
  constructor
  · intro hx
    let E := normOneDecompositionMulEquiv F G T i hi I e hc
    let z := E.symm x.val
    have h1 : z.2 = 1 := congrArg Subtype.val hx
    have hz : positivePointMap F G T i z.1 * z.2.val = x.val := E.apply_symm_apply x.val
    rw [h1, Subgroup.coe_one, mul_one] at hz
    exact ⟨z.1.val, z.1.property, hz⟩
  · rintro ⟨a, ha, hax⟩
    apply Subtype.ext
    change normOneProjection F G T i hi I e hc x.val = 1
    change positivePointMap F G T i ⟨a, ha⟩ = x.val at hax
    rw [← hax, normOneProjection_positivePointMap]

section Canonical

open Langlands.Global.RestrictionSplitCentre

variable [LocallyOfFiniteType G.X.hom]

/-- The projection of a full centralizer onto its norm-one factor, with its
principal point formula and canonical positive kernel. -/
structure CanonicalCentralizerProjection where
  projection : C →ₜ* C₁
  after_inclusion : Function.LeftInverse projection (normOneCentralizerInclusion r)
  principal (x : Subgroup.centralizer {r}) :
    projection (principalCentralizer r x) = principalNormOneCentralizer r x
  ker_eq : projection.toMonoidHom.ker = (canonicalSubgroup F G).subgroupOf C

/-- Choose the normalizing projection using the canonical split component. -/
def canonicalCentralizerProjection (hG : IsConnectedReductive G) :
    CanonicalCentralizerProjection r := by
  let T₀ := canonicalTorus F G
  let i₀ := canonicalComponent F G
  have hs := isSplitComponent_canonicalComponent F G
  let J := hs.1.1.1.choose
  let : Finite J := hs.1.1.1.choose_spec.1
  let t := hs.1.1.1.choose_spec.2.some
  let := Fintype.ofFinite J
  have := canonical_finiteIndex F G hG
  let h := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  refine ⟨normOneCentralizerProjection r T₀ i₀ h J t hs.1.2,
    normOneCentralizerProjection_inclusion r T₀ i₀ h J t hs.1.2,
    normOneCentralizerProjection_principal r T₀ i₀ h J t hs.1.2, ?_⟩
  rw [normOneCentralizerProjection_ker, canonicalSubgroup_eq_imageSubgroup F G]

end Canonical

end Langlands.TraceFormula
