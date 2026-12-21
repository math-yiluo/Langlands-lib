import Langlands.Global.AdelicLocalInclusion
import Langlands.Global.AdelicCharacterLog

/-! # Splitting off a finite set of places and its height -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) (V : Finset (Place F))

/-- The product of point groups at the specified places. -/
abbrev PlacesPoints := ∀ v : V, PlaceGroupPoints F G v.val

local notation "A" => AdelicGroupPoints F G
local notation "P" => PlacesPoints F G V

/-- Projection to the factors at the places in `V`. -/
def atPlaces : A →ₜ* P where
  toFun x v := atPlace F G v.val x
  map_one' := funext fun v => map_one (atPlace F G v.val)
  map_mul' x y := funext fun v => map_mul (atPlace F G v.val) x y
  continuous_toFun := continuous_pi fun v => (atPlace F G v.val).continuous

/-- The adelic points trivial at all places in `V`. -/
def awaySubgroup : Subgroup A := (atPlaces F G V).toMonoidHom.ker

theorem mem_awaySubgroup {x : A} :
    x ∈ awaySubgroup F G V ↔ ∀ v ∈ V, atPlace F G v x = 1 := by
  change atPlaces F G V x = 1 ↔ _
  exact ⟨fun h v hv => congrFun h ⟨v, hv⟩, fun h => funext fun v => h v.val v.property⟩

variable [IsAffine G.X.left]

theorem isClosed_awaySubgroup : IsClosed (awaySubgroup F G V : Set A) :=
  isClosed_eq (atPlaces F G V).continuous continuous_const

private theorem exists_section_places :
    ∃ s : P → A, Continuous s ∧
      (∀ x, ∀ v : V, atPlace F G v.val (s x) = x v) ∧
      (∀ x, ∀ v ∉ V, atPlace F G v (s x) = 1) := by
  induction V using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, continuous_const, ?_, fun _ v _ => map_one _⟩
    intro x v
    exact (Finset.notMem_empty _ v.property).elim
  | @insert a S ha ih =>
    obtain ⟨s, hs, he, ho⟩ := ih
    let i : ↥(insert a S) := ⟨a, Finset.mem_insert_self _ _⟩
    let r (x : ∀ v : ↥(insert a S), PlaceGroupPoints F G v.val) (v : S) :=
      x ⟨v.val, Finset.mem_insert_of_mem v.property⟩
    have hr : Continuous r := continuous_pi fun _ => continuous_apply _
    refine ⟨fun x => ofPlace F G a (x i) * s (r x),
      ((continuous_ofPlace F G a).comp (continuous_apply i)).mul (hs.comp hr), ?_, ?_⟩
    · rintro x ⟨v, hv⟩
      change atPlace F G v _ = _
      rw [map_mul]
      by_cases h : v = a
      · subst v
        rw [atPlace_ofPlace_same, ho _ _ ha, mul_one]
      · rw [atPlace_ofPlace_of_ne F G a v h, one_mul]
        exact he (r x) ⟨v, (Finset.mem_insert.mp hv).resolve_left h⟩
    · intro x v hv
      rw [Finset.mem_insert, not_or] at hv
      rw [map_mul, atPlace_ofPlace_of_ne F G a v hv.1, ho _ _ hv.2, one_mul]

/-- A tuple of local points inserted with identity at every other place. -/
def ofPlaces : P →ₜ* A where
  toFun := (exists_section_places F G V).choose
  continuous_toFun := (exists_section_places F G V).choose_spec.1
  map_one' := by
    obtain ⟨he, ho⟩ := (exists_section_places F G V).choose_spec.2
    apply ext_atPlace F G
    intro v
    rw [map_one]
    by_cases hv : v ∈ V
    · exact he _ ⟨v, hv⟩
    · exact ho _ v hv
  map_mul' x y := by
    obtain ⟨he, ho⟩ := (exists_section_places F G V).choose_spec.2
    apply ext_atPlace F G
    intro v
    rw [map_mul (atPlace F G v)]
    by_cases hv : v ∈ V
    · change atPlace F G (⟨v, hv⟩ : V).val _ = _
      rw [he, he x ⟨v, hv⟩, he y ⟨v, hv⟩]
      rfl
    · rw [ho _ v hv, ho _ v hv, ho _ v hv, one_mul]

@[simp] theorem atPlace_ofPlaces (v : V) (x : P) :
    atPlace F G v.val (ofPlaces F G V x) = x v :=
  (exists_section_places F G V).choose_spec.2.1 x v

theorem atPlace_ofPlaces_of_notMem {v : Place F} (hv : v ∉ V) (x : P) :
    atPlace F G v (ofPlaces F G V x) = 1 :=
  (exists_section_places F G V).choose_spec.2.2 x v hv

@[simp] theorem atPlaces_ofPlaces (x : P) : atPlaces F G V (ofPlaces F G V x) = x :=
  funext fun v => atPlace_ofPlaces F G V v x

theorem ofPlaces_commute (x : P) (w : awaySubgroup F G V) :
    Commute (ofPlaces F G V x) w.val := by
  apply ext_atPlace F G
  intro v
  rw [map_mul, map_mul]
  by_cases hv : v ∈ V
  · rw [(mem_awaySubgroup F G V).mp w.property v hv, one_mul, mul_one]
  · rw [atPlace_ofPlaces_of_notMem F G V hv, one_mul, mul_one]

/-- Remove the components in `V` from an adelic point. -/
def awayPart (x : A) : awaySubgroup F G V :=
  ⟨(ofPlaces F G V (atPlaces F G V x))⁻¹ * x, by
    change atPlaces F G V _ = 1
    rw [map_mul, map_inv, atPlaces_ofPlaces, inv_mul_cancel]⟩

theorem atPlace_awayPart_of_notMem {v : Place F} (hv : v ∉ V) (x : A) :
    atPlace F G v (awayPart F G V x).val = atPlace F G v x := by
  change atPlace F G v ((ofPlaces F G V (atPlaces F G V x))⁻¹ * x) = _
  rw [map_mul, map_inv, atPlace_ofPlaces_of_notMem F G V hv, inv_one, one_mul]

theorem awayPart_mono {S : Finset (Place F)} (h : V ⊆ S) (x : A) :
    awayPart F G S (awayPart F G V x).val = awayPart F G S x := by
  apply Subtype.ext
  apply ext_atPlace F G
  intro v
  by_cases hv : v ∈ S
  · rw [(mem_awaySubgroup F G S).mp (awayPart F G S _).property v hv,
      (mem_awaySubgroup F G S).mp (awayPart F G S _).property v hv]
  · rw [atPlace_awayPart_of_notMem F G S hv, atPlace_awayPart_of_notMem F G S hv,
      atPlace_awayPart_of_notMem F G V (fun hv' => hv (h hv'))]

/-- The topological group decomposition underlying extension by the unit away from `V`. -/
def placesDecomposition : (P × awaySubgroup F G V) ≃ₜ* A where
  toFun p := ofPlaces F G V p.1 * p.2.val
  invFun x := (atPlaces F G V x, awayPart F G V x)
  left_inv p := by
    have h : atPlaces F G V (ofPlaces F G V p.1 * p.2.val) = p.1 := by
      rw [map_mul, atPlaces_ofPlaces, show atPlaces F G V p.2.val = 1 from p.2.property, mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    change (ofPlaces F G V (atPlaces F G V (ofPlaces F G V p.1 * p.2.val)))⁻¹ *
      (ofPlaces F G V p.1 * p.2.val) = p.2.val
    rw [h, inv_mul_cancel_left]
  right_inv x := mul_inv_cancel_left _ _
  map_mul' p q := by
    change ofPlaces F G V (p.1 * q.1) * (p.2.val * q.2.val) =
      (ofPlaces F G V p.1 * p.2.val) * (ofPlaces F G V q.1 * q.2.val)
    rw [map_mul]
    exact (ofPlaces_commute F G V q.1 p.2).mul_mul_mul_comm _ _
  continuous_toFun := ((ofPlaces F G V).continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    apply (atPlaces F G V).continuous.prodMk
    apply continuous_induced_rng.2
    exact (((ofPlaces F G V).continuous.comp (atPlaces F G V).continuous).inv.mul continuous_id)

@[simp] theorem atPlaces_placesDecomposition (p : P × awaySubgroup F G V) :
    atPlaces F G V (placesDecomposition F G V p) = p.1 :=
  congrArg Prod.fst ((placesDecomposition F G V).symm_apply_apply p)

@[simp] theorem awayPart_placesDecomposition (p : P × awaySubgroup F G V) :
    awayPart F G V (placesDecomposition F G V p) = p.2 :=
  congrArg Prod.snd ((placesDecomposition F G V).symm_apply_apply p)

theorem atPlace_placesDecomposition_of_notMem {v : Place F} (hv : v ∉ V)
    (p : P × awaySubgroup F G V) :
    atPlace F G v (placesDecomposition F G V p) = atPlace F G v p.2.val := by
  change atPlace F G v (ofPlaces F G V p.1 * p.2.val) = _
  rw [map_mul, atPlace_ofPlaces_of_notMem F G V hv, one_mul]

/-- Restrict the global character logarithm to the product over `V`. -/
def placesHeight : P →* Multiplicative (RealCharacterDual F G) :=
  (characterLogHom F G).toMonoidHom.comp (ofPlaces F G V).toMonoidHom

/-- Restrict the same height to the complementary subgroup. -/
def awayHeight : awaySubgroup F G V →* Multiplicative (RealCharacterDual F G) :=
  (characterLogHom F G).toMonoidHom.comp (awaySubgroup F G V).subtype

theorem continuous_placesHeight : Continuous (placesHeight F G V) :=
  (characterLogHom F G).continuous.comp (ofPlaces F G V).continuous

omit [IsAffine G.X.left] in
theorem continuous_awayHeight : Continuous (awayHeight F G V) :=
  (characterLogHom F G).continuous.comp continuous_subtype_val

theorem characterLogHom_placesDecomposition (p : P × awaySubgroup F G V) :
    characterLogHom F G (placesDecomposition F G V p) =
      (placesHeight F G V).coprod (awayHeight F G V) p :=
  map_mul (characterLogHom F G) (ofPlaces F G V p.1) p.2.val

theorem placesDecomposition_mem_normOne (p : P × awaySubgroup F G V) :
    placesDecomposition F G V p ∈ normOneSubgroup F G ↔
      (placesHeight F G V).coprod (awayHeight F G V) p = 1 := by
  rw [← characterLogHom_placesDecomposition, ← characterLogHom_ker]
  rfl

omit [IsAffine G.X.left] in
theorem awayHeight_eq_one_of_compact (K : Subgroup (awaySubgroup F G V))
    (hK : IsCompact (K : Set (awaySubgroup F G V))) {w : awaySubgroup F G V} (hw : w ∈ K) :
    awayHeight F G V w = 1 :=
  characterLog_eq_zero_on_compactSubgroup F G (K.map (awaySubgroup F G V).subtype)
    (hK.image continuous_subtype_val) ⟨w, hw, rfl⟩

end Langlands.TraceFormula.Ordinary
