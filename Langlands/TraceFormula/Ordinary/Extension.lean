import Langlands.TraceFormula.Ordinary.Global
import Langlands.TraceFormula.Ordinary.Places
import Langlands.TraceFormula.Ordinary.CentralFibre

/-! # Extension of central tests to the adelic height domain -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary.CentralFibre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (V : Finset (Place F)) (Z₀ : Subgroup (AdelicGroupPoints F G))

local notation "A" => AdelicGroupPoints F G
local notation "P" => PlacesPoints F G V
local notation "W" => awaySubgroup F G V
local notation "ℓV" => placesHeight F G V
local notation "ℓW" => awayHeight F G V

/-- Allowed heights as an additive subgroup of the real character dual. -/
def heights : AddSubgroup (RealCharacterDual F G) :=
  AddSubgroup.toSubgroup.symm (Z₀.map (characterLogHom F G).toMonoidHom)

/-- The height domain on the factors in `V`. -/
abbrev localDomain := heightSubgroup ℓV (heights Z₀)

/-- The height domain in the product coordinates. -/
abbrev productDomain := heightSubgroup ((ℓV).coprod ℓW) (heights Z₀)

theorem mem_productDomain (p : P × W) :
    p ∈ productDomain V Z₀ ↔ placesDecomposition F G V p ∈ domain Z₀ := by
  change ((ℓV).coprod ℓW) p ∈ Z₀.map (characterLogHom F G).toMonoidHom ↔
    characterLogHom F G (placesDecomposition F G V p) ∈ Z₀.map (characterLogHom F G).toMonoidHom
  rw [characterLogHom_placesDecomposition]

/-- The adelic product isomorphism restricted to the height domains. -/
def productEquiv : productDomain V Z₀ ≃ₜ* domain Z₀ where
  toFun p := ⟨placesDecomposition F G V p.val, (mem_productDomain V Z₀ p.val).mp p.property⟩
  invFun x := ⟨(placesDecomposition F G V).symm x.val, by
    rw [mem_productDomain, ContinuousMulEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv p := Subtype.ext ((placesDecomposition F G V).symm_apply_apply p.val)
  right_inv x := Subtype.ext ((placesDecomposition F G V).apply_symm_apply x.val)
  map_mul' p q := Subtype.ext (map_mul (placesDecomposition F G V) p.val q.val)
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact (placesDecomposition F G V).continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact (placesDecomposition F G V).symm.continuous.comp continuous_subtype_val

/-- The central subgroup supported in `V`, in local coordinates. -/
def localCenter : Subgroup P := Z₀.comap (ofPlaces F G V).toMonoidHom

/-- The part of the central subgroup supported off `V`. -/
def awayCenter : Subgroup W := Z₀.comap (W).subtype

def localInclusion : localCenter V Z₀ →* Z₀ where
  toFun z := ⟨ofPlaces F G V z.val, z.property⟩
  map_one' := Subtype.ext (map_one (ofPlaces F G V))
  map_mul' a b := Subtype.ext (map_mul (ofPlaces F G V) a.val b.val)

def awayInclusion : awayCenter V Z₀ →* Z₀ where
  toFun z := ⟨z.val.val, z.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem localCenter_le : localCenter V Z₀ ≤ localDomain V Z₀ :=
  fun x hx => ⟨ofPlaces F G V x, hx, rfl⟩

omit [IsAffine G.X.left] in
theorem awayCenter_mem (z : W) (hz : z ∈ awayCenter V Z₀) :
    Multiplicative.toAdd (ℓW z) ∈ heights Z₀ := ⟨z.val, hz, rfl⟩

omit [IsAffine G.X.left] in
theorem awayCenter_central (hZ : Z₀ ≤ Subgroup.center A) :
    awayCenter V Z₀ ≤ Subgroup.center W := by
  intro z hz
  exact Subgroup.mem_center_iff.mpr fun x =>
    Subtype.ext (Subgroup.mem_center_iff.mp (hZ hz) x.val)

variable (K : Subgroup (awaySubgroup F G V)) (ζ : Z₀ →* Circle)

/-- Extension by the central unit away from `V`, evaluated on actual adeles. -/
def extend : (localDomain V Z₀ → ℂ) →ₗ[ℂ] (domain Z₀ → ℂ) where
  toFun f x := adelicExtension ℓV ℓW (heights Z₀) K (awayCenter V Z₀)
    (ζ.comp (awayInclusion V Z₀)) f ((productEquiv V Z₀).symm x)
  map_add' f g := by funext x; rw [map_add]; rfl
  map_smul' c f := by funext x; rw [map_smul]; rfl

theorem extend_apply (f : localDomain V Z₀ → ℂ) (x : domain Z₀) :
    extend V Z₀ K ζ f x = extendByZero (localDomain V Z₀) f (atPlaces F G V x.val) *
      awayUnit K (awayCenter V Z₀) (ζ.comp (awayInclusion V Z₀)) (awayPart F G V x.val) := rfl

theorem extend_product (f : localDomain V Z₀ → ℂ) (p : productDomain V Z₀) :
    extend V Z₀ K ζ f (productEquiv V Z₀ p) = adelicExtension ℓV ℓW (heights Z₀) K
      (awayCenter V Z₀) (ζ.comp (awayInclusion V Z₀)) f p := by
  change adelicExtension _ _ _ _ _ _ _ ((productEquiv V Z₀).symm _) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem extend_injective (hK : IsCompact (K : Set W))
    (hζ : ∀ z : awayCenter V Z₀, z.val ∈ K → ζ (awayInclusion V Z₀ z) = 1) :
    Function.Injective (extend V Z₀ K ζ) := by
  intro f g he
  apply adelicExtension_injective (HV := ℓV) (HW := ℓW) (K := K)
    (ζ := ζ.comp (awayInclusion V Z₀)) (fun _ hk => awayHeight_eq_one_of_compact F G V K hK hk)
    (awayCenter_mem V Z₀) hζ
  funext p
  rw [← extend_product, ← extend_product, he]

theorem continuous_extend (hK : IsCompact (K : Set W))
    (hζ : ∀ z : awayCenter V Z₀, z.val ∈ K → ζ (awayInclusion V Z₀ z) = 1)
    (hZ : Z₀ ≤ Subgroup.center A) (ho : IsOpen (K : Set W))
    {f : localDomain V Z₀ → ℂ} (hf : Continuous f) : Continuous (extend V Z₀ K ζ f) :=
  (continuous_adelicExtension (K := K) (ζ := ζ.comp (awayInclusion V Z₀))
    (awayCenter_central V Z₀ hZ) (fun _ hk => awayHeight_eq_one_of_compact F G V K hK hk)
    (awayCenter_mem V Z₀) hζ ho hf).comp (productEquiv V Z₀).symm.continuous

omit [IsAffine G.X.left] in
theorem center_le_domain : Z₀ ≤ domain Z₀ := fun z hz => ⟨z, hz, rfl⟩

theorem hasCompactSupportModulo_extend (hK : IsCompact (K : Set W))
    (hZ : Z₀ ≤ Subgroup.center A) (hc : IsClosed (Z₀ : Set A))
    {f : localDomain V Z₀ → ℂ}
    (hf : HasCompactSupportModulo ((localCenter V Z₀).subgroupOf (localDomain V Z₀)) f) :
    HasCompactSupportModulo (Z₀.subgroupOf (domain Z₀)) (extend V Z₀ K ζ f) := by
  have ha := hf.adelicExtension (ζ := ζ.comp (awayInclusion V Z₀))
    (awayCenter_central V Z₀ hZ) (fun _ hk => awayHeight_eq_one_of_compact F G V K hK hk)
    (awayCenter_mem V Z₀) hK (hc.preimage continuous_subtype_val)
    (hc.preimage (ofPlaces F G V).continuous) (localCenter_le V Z₀)
  obtain ⟨C, hC, hs⟩ := ha
  let e := productEquiv V Z₀
  refine ⟨e '' C, hC.image e.continuous, ?_⟩
  intro x hx
  obtain ⟨z, hz, y, hy, he⟩ := hs (tsupport_comp_subset_preimage _ e.symm.continuous hx)
  refine Set.mem_mul.mpr ⟨e z, ?_, e y, ⟨y, hy, rfl⟩, ?_⟩
  · change ofPlaces F G V z.val.1 * z.val.2.val ∈ Z₀
    exact Z₀.mul_mem hz.1 hz.2
  · change z * y = e.symm x at he
    rw [← map_mul, he, ContinuousMulEquiv.apply_symm_apply]

/-- For a subgroup obtained from an adelic morphism, keeping the components
in `V` preserves the image. -/
theorem ofPlaces_atPlaces_mem_map {B : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine B.X.left] (i : B ⟶ G) {x : A}
    (hx : x ∈ (AdelicGroupPoints.map F B G i).toMonoidHom.range) :
    ofPlaces F G V (atPlaces F G V x) ∈ (AdelicGroupPoints.map F B G i).toMonoidHom.range := by
  obtain ⟨b, rfl⟩ := hx
  refine ⟨ofPlaces F B V (atPlaces F B V b), ?_⟩
  apply ext_atPlace F G
  intro v
  change atPlace F G v (AdelicGroupPoints.map F B G i _) =
    atPlace F G v (ofPlaces F G V (atPlaces F G V (AdelicGroupPoints.map F B G i b)))
  rw [atPlace_map]
  by_cases hv : v ∈ V
  · rw [atPlace_ofPlaces F B V ⟨v, hv⟩, atPlace_ofPlaces F G V ⟨v, hv⟩]
    exact (atPlace_map F B i v b).symm
  · rw [atPlace_ofPlaces_of_notMem F B V hv, atPlace_ofPlaces_of_notMem F G V hv, map_one]

theorem isEquivariant_extend
    (hζ : ∀ z : awayCenter V Z₀, z.val ∈ K → ζ (awayInclusion V Z₀ z) = 1)
    (hZ : Z₀ ≤ Subgroup.center A)
    (hs : ∀ x ∈ Z₀, ofPlaces F G V (atPlaces F G V x) ∈ Z₀)
    {f : localDomain V Z₀ → ℂ}
    (hf : IsEquivariant ((localCenter V Z₀).subgroupOf (localDomain V Z₀))
      (restrictCharacter (localCenter_le V Z₀) (ζ.comp (localInclusion V Z₀))) f) :
    IsEquivariant (Z₀.subgroupOf (domain Z₀)) (restrictCharacter (center_le_domain Z₀) ζ)
      (extend V Z₀ K ζ f) := by
  have ha := hf.adelicExtension (K := K) (ζ := ζ.comp (awayInclusion V Z₀))
    (awayCenter_central V Z₀ hZ) hζ (awayCenter_mem V Z₀) (localCenter_le V Z₀)
  intro z x
  let e := productEquiv V Z₀
  let b : ((localCenter V Z₀).prod (awayCenter V Z₀)).subgroupOf (productDomain V Z₀) :=
    ⟨e.symm z.val, hs _ z.property, Z₀.mul_mem (Z₀.inv_mem (hs _ z.property)) z.property⟩
  have hmul : localInclusion V Z₀ ⟨b.val.val.1, b.property.1⟩ *
      awayInclusion V Z₀ ⟨b.val.val.2, b.property.2⟩ = (⟨z.val.val, z.property⟩ : Z₀) :=
    Subtype.ext (congrArg (fun t : domain Z₀ => t.val) (e.apply_symm_apply z.val))
  have hb := ha b (e.symm x)
  rw [restrictCharacter_apply, prodCharacter_apply, MonoidHom.comp_apply,
    MonoidHom.comp_apply, ← map_mul ζ, hmul] at hb
  change adelicExtension _ _ _ _ _ _ _ (e.symm (z.val * x)) = _
  rw [map_mul]
  exact hb

theorem extend_mem (hK : IsCompact (K : Set W)) (ho : IsOpen (K : Set W))
    (hζ : ∀ z : awayCenter V Z₀, z.val ∈ K → ζ (awayInclusion V Z₀ z) = 1)
    (hZ : Z₀ ≤ Subgroup.center A) (hc : IsClosed (Z₀ : Set A))
    (hs : ∀ x ∈ Z₀, ofPlaces F G V (atPlaces F G V x) ∈ Z₀)
    {f : localDomain V Z₀ → ℂ}
    (hf : f ∈ continuousTestSubmodule ((localCenter V Z₀).subgroupOf (localDomain V Z₀))
      (restrictCharacter (localCenter_le V Z₀) (ζ.comp (localInclusion V Z₀)))) :
    extend V Z₀ K ζ f ∈ continuousTestSubmodule (Z₀.subgroupOf (domain Z₀))
      (restrictCharacter (center_le_domain Z₀) ζ) :=
  ⟨continuous_extend V Z₀ K ζ hK hζ hZ ho hf.1,
   isEquivariant_extend V Z₀ K ζ hζ hZ hs hf.2.1,
   hasCompactSupportModulo_extend V Z₀ K ζ hK hZ hc hf.2.2⟩

end Langlands.TraceFormula.Ordinary.CentralFibre
