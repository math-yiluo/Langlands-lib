import Langlands.TraceFormula.Ordinary.Nonarchimedean

/-! # Global test functions: height subgroups, `u^V`, the adelic extension and enlargement

Arthur, *A stable trace formula I*, §1, pp. 13–15. For a finite set `V` of places, the
adelic group is split as `G_V × G^V`. The height `H_G` is modelled by homomorphisms
`H_V : G_V →* Multiplicative a` and `H^V : G^V →* Multiplicative a` to an additive group `a`
(in the applications `a = a_G`), and the image of `a_Z → a_G` by an additive subgroup `L`.

* `heightSubgroup H L`: Arthur's `Γ^H = {x ∈ Γ : H_G(x) ∈ image(a_H → a_G)}`; in particular
  `G_V^Z = heightSubgroup H_V L` and `G(A)^Z = heightSubgroup (H_V.coprod H^V) L`.
* `awayUnit K Z ζ`: Arthur's `u^V` on `G^V`, supported on `K^V Z^V` with
  `u^V(k z) = ζ(z)⁻¹`.
* `adelicExtension`: `f ↦ ḟ = f u^V`, from functions on `G_V^Z` to functions on `G(A)^Z`.
  The same map with `G^V` replaced by `G^V_S` is the enlargement `H(G, V, ζ) → H(G, S, ζ)`
  for `V ⊆ S`; `adelicExtension_adelicExtension` is its compatibility with the adelic
  extension and its transitivity.
-/

noncomputable section

open scoped Pointwise Topology
open Function

namespace Langlands.TraceFormula.Ordinary

universe u v w x

open Hecke (SmoothUnitaryCharacter CentralCharacterTest)
open HarishChandraSchwartz (CompactOpenSubgroup IsBiInvariant)

/-! ### Height subgroups -/

section Height

variable {G : Type u} [Group G] {a : Type v} [AddCommGroup a]

/-- Arthur's `Γ^H` for `Γ = G`: the points `x` whose height `H x` lies in `L` (in the
applications `L` is the image of `a_H → a_G`). -/
def heightSubgroup (H : G →* Multiplicative a) (L : AddSubgroup a) : Subgroup G :=
  (AddSubgroup.toSubgroup L).comap H

theorem mem_heightSubgroup {H : G →* Multiplicative a} {L : AddSubgroup a} {x : G} :
    x ∈ heightSubgroup H L ↔ Multiplicative.toAdd (H x) ∈ L :=
  Iff.rfl

@[simp] theorem heightSubgroup_top (H : G →* Multiplicative a) : heightSubgroup H ⊤ = ⊤ := by
  ext x
  simp [mem_heightSubgroup]

/-- For `L = 0` (the case `Z = 1`), `Γ^1` is the kernel of the height. -/
theorem heightSubgroup_bot (H : G →* Multiplicative a) : heightSubgroup H ⊥ = H.ker := by
  ext x
  simp [mem_heightSubgroup, MonoidHom.mem_ker, toAdd_eq_zero]

theorem heightSubgroup_mono (H : G →* Multiplicative a) {L L' : AddSubgroup a} (h : L ≤ L') :
    heightSubgroup H L ≤ heightSubgroup H L' :=
  fun _ hx => h hx

theorem isClosed_heightSubgroup [TopologicalSpace G] [TopologicalSpace a]
    {H : G →* Multiplicative a} {L : AddSubgroup a}
    (hH : Continuous fun x => Multiplicative.toAdd (H x)) (hL : IsClosed (L : Set a)) :
    IsClosed (heightSubgroup H L : Set G) :=
  hL.preimage hH

variable {G' : Type w} [Group G'] {H : G →* Multiplicative a} {H' : G' →* Multiplicative a}
  {L : AddSubgroup a}

theorem mk_mem_heightSubgroup_coprod {y : G} {w : G'} (hy : y ∈ heightSubgroup H L)
    (hw : Multiplicative.toAdd (H' w) ∈ L) : (y, w) ∈ heightSubgroup (H.coprod H') L := by
  rw [mem_heightSubgroup, MonoidHom.coprod_apply, toAdd_mul]
  exact L.add_mem hy hw

theorem fst_mem_heightSubgroup_of_coprod {y : G} {w : G'}
    (h : (y, w) ∈ heightSubgroup (H.coprod H') L) (hw : Multiplicative.toAdd (H' w) ∈ L) :
    y ∈ heightSubgroup H L := by
  rw [mem_heightSubgroup, MonoidHom.coprod_apply, toAdd_mul] at h
  rw [mem_heightSubgroup]
  simpa using L.sub_mem h hw

theorem prod_le_heightSubgroup {Z : Subgroup G} {Z' : Subgroup G'}
    (hZ : Z ≤ heightSubgroup H L) (hZ' : ∀ z ∈ Z', Multiplicative.toAdd (H' z) ∈ L) :
    Z.prod Z' ≤ heightSubgroup (H.coprod H') L :=
  fun z hz => mk_mem_heightSubgroup_coprod (y := z.1) (w := z.2) (hZ hz.1) (hZ' _ hz.2)

end Height

/-! ### Restriction to subgroups and extension by zero -/

section Restriction

variable {G : Type u} [Group G]

/-- The restriction of a character of `Z` to `Z`, viewed as a subgroup of a subgroup
`S ⊇ Z`. -/
def restrictCharacter {Z S : Subgroup G} (h : Z ≤ S) (ζ : Z →* Circle) :
    Z.subgroupOf S →* Circle :=
  ζ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom

@[simp] theorem restrictCharacter_apply {Z S : Subgroup G} (h : Z ≤ S) (ζ : Z →* Circle)
    (z : Z.subgroupOf S) : restrictCharacter h ζ z = ζ ⟨(z : S), z.2⟩ :=
  rfl

/-- The restriction of a `ζ⁻¹`-equivariant function to a subgroup `S ⊇ Z` is equivariant for
the restricted character. -/
theorem IsEquivariant.restrict {Z S : Subgroup G} (h : Z ≤ S) {ζ : Z →* Circle} {F : G → ℂ}
    (hF : IsEquivariant Z ζ F) :
    IsEquivariant (Z.subgroupOf S) (restrictCharacter h ζ) (fun x : S => F x) :=
  fun z x => hF ⟨(z : S), z.2⟩ x

open Classical in
/-- Extension by zero of a function on a subgroup `S` to the whole group. -/
def extendByZero (S : Subgroup G) : (S → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun f x := if h : x ∈ S then f ⟨x, h⟩ else 0
  map_add' f g := by
    ext x
    by_cases h : x ∈ S <;> simp [h]
  map_smul' c f := by
    ext x
    by_cases h : x ∈ S <;> simp [h]

theorem extendByZero_of_mem {S : Subgroup G} (f : S → ℂ) {x : G} (h : x ∈ S) :
    extendByZero S f x = f ⟨x, h⟩ :=
  dite_eq_left h

theorem extendByZero_of_notMem {S : Subgroup G} (f : S → ℂ) {x : G} (h : x ∉ S) :
    extendByZero S f x = 0 :=
  dite_eq_right h

@[simp] theorem extendByZero_coe {S : Subgroup G} (f : S → ℂ) (x : S) :
    extendByZero S f x = f x :=
  extendByZero_of_mem f x.2

/-- The extension by zero of a function on `S ⊇ Z` that is equivariant for the restricted
character is `ζ⁻¹`-equivariant on `G`. -/
theorem IsEquivariant.extendByZero {Z S : Subgroup G} (h : Z ≤ S) {ζ : Z →* Circle}
    {f : S → ℂ} (hf : IsEquivariant (Z.subgroupOf S) (restrictCharacter h ζ) f) :
    IsEquivariant Z ζ (extendByZero S f) := by
  intro z x
  by_cases hx : x ∈ S
  · have hzx : z.val * x ∈ S := S.mul_mem (h z.2) hx
    rw [extendByZero_of_mem f hzx, extendByZero_of_mem f hx]
    exact hf ⟨⟨z.val, h z.2⟩, z.2⟩ ⟨x, hx⟩
  · have hzx : z.val * x ∉ S := fun hm => hx (by
      simpa using S.mul_mem (S.inv_mem (h z.2)) hm)
    rw [extendByZero_of_notMem f hzx, extendByZero_of_notMem f hx, mul_zero]

end Restriction

/-! ### The function `u^V` -/

section AwayUnit

variable {G : Type u} [Group G]

open Classical in
/-- Arthur's `u^V` (A stable trace formula I, p. 14) for a subgroup `K` (in the applications
the maximal compact subgroup `K^V`) and a central subgroup `Z` with character `ζ`: the function
with support `K Z` such that `u(k z) = ζ(z)⁻¹`. It is well defined when `ζ` is trivial on
`K ∩ Z` (`awayUnit_mul`). -/
def awayUnit (K Z : Subgroup G) (ζ : Z →* Circle) : G → ℂ := fun x =>
  if h : ∃ z : Z, x * (z : G)⁻¹ ∈ K then ((ζ h.choose : Circle) : ℂ)⁻¹ else 0

variable {K Z : Subgroup G} {ζ : Z →* Circle}

theorem awayUnit_mul (hζ : ∀ z : Z, (z : G) ∈ K → ζ z = 1) {k : G} (hk : k ∈ K) (z : Z) :
    awayUnit K Z ζ (k * z) = (ζ z : ℂ)⁻¹ := by
  have h : ∃ z' : Z, k * (z : G) * (z' : G)⁻¹ ∈ K := ⟨z, by simpa using hk⟩
  rw [awayUnit, dite_eq_left h]
  have hmem := h.choose_spec
  set z' := h.choose
  have hK : ((z * z'⁻¹ : Z) : G) ∈ K := by
    have e : ((z * z'⁻¹ : Z) : G) = k⁻¹ * (k * z * (z' : G)⁻¹) := by
      simp [mul_assoc]
    rw [e]
    exact K.mul_mem (K.inv_mem hk) hmem
  have h1 := hζ _ hK
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  rw [h1]

theorem awayUnit_eq_zero {x : G} (hx : x ∉ (K : Set G) * Z) : awayUnit K Z ζ x = 0 := by
  have h : ¬ ∃ z : Z, x * (z : G)⁻¹ ∈ K := by
    rintro ⟨z, hz⟩
    exact hx ⟨_, hz, z, z.2, by simp⟩
  rw [awayUnit, dite_eq_right h]

theorem mem_mul_of_awayUnit_ne_zero {x : G} (hx : awayUnit K Z ζ x ≠ 0) :
    x ∈ (K : Set G) * Z :=
  by_contra fun h => hx (awayUnit_eq_zero h)

/-- The support of `u^V` is `K Z`. -/
theorem support_awayUnit (hζ : ∀ z : Z, (z : G) ∈ K → ζ z = 1) :
    support (awayUnit K Z ζ) = (K : Set G) * Z := by
  ext x
  refine ⟨mem_mul_of_awayUnit_ne_zero, fun hx => ?_⟩
  obtain ⟨k, hk, z, hz, rfl⟩ := Set.mem_mul.mp hx
  rw [mem_support, show awayUnit K Z ζ (k * z) = (ζ ⟨z, hz⟩ : ℂ)⁻¹ from
    awayUnit_mul hζ hk ⟨z, hz⟩]
  exact inv_ne_zero (Circle.coe_ne_zero _)

/-- `u^V` is `ζ⁻¹`-equivariant. -/
theorem isEquivariant_awayUnit (hZ : Z ≤ Subgroup.center G)
    (hζ : ∀ z : Z, (z : G) ∈ K → ζ z = 1) : IsEquivariant Z ζ (awayUnit K Z ζ) := by
  intro z x
  by_cases hx : x ∈ (K : Set G) * Z
  · obtain ⟨k, hk, w, hw, rfl⟩ := Set.mem_mul.mp hx
    have hc : z.val * (k * w) = k * ((z * ⟨w, hw⟩ : Z) : G) := by
      have e := Subgroup.mem_center_iff.mp (hZ z.2) k
      simp only [Subgroup.coe_mul]
      rw [← mul_assoc, ← e, mul_assoc]
    rw [hc, awayUnit_mul hζ hk, show awayUnit K Z ζ (k * w) = (ζ ⟨w, hw⟩ : ℂ)⁻¹ from
      awayUnit_mul hζ hk ⟨w, hw⟩, map_mul, Circle.coe_mul, mul_inv]
  · have hzx : z.val * x ∉ (K : Set G) * Z := by
      intro hm
      obtain ⟨k, hk, w, hw, h⟩ := Set.mem_mul.mp hm
      apply hx
      refine ⟨k, hk, (z : G)⁻¹ * w, Z.mul_mem (Z.inv_mem z.2) hw, ?_⟩
      have e := Subgroup.mem_center_iff.mp (hZ (Z.inv_mem z.2)) k
      show k * ((z : G)⁻¹ * w) = x
      rw [← mul_assoc, e, mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [awayUnit_eq_zero hx, awayUnit_eq_zero hzx, mul_zero]

/-- `u^V` is bi-invariant under `K`: it has level `K`. -/
theorem isBiInvariant_awayUnit (hZ : Z ≤ Subgroup.center G)
    (hζ : ∀ z : Z, (z : G) ∈ K → ζ z = 1) : IsBiInvariant K (awayUnit K Z ζ) := by
  intro h₁ h₁K h₂ h₂K x
  by_cases hx : x ∈ (K : Set G) * Z
  · obtain ⟨k, hk, w, hw, rfl⟩ := Set.mem_mul.mp hx
    have e : h₁ * (k * w) * h₂ = (h₁ * k * h₂) * w := by
      have hc := Subgroup.mem_center_iff.mp (hZ hw) h₂
      simp only [mul_assoc, hc]
    rw [e, show awayUnit K Z ζ (h₁ * k * h₂ * w) = (ζ ⟨w, hw⟩ : ℂ)⁻¹ from
      awayUnit_mul hζ (K.mul_mem (K.mul_mem h₁K hk) h₂K) ⟨w, hw⟩,
      show awayUnit K Z ζ (k * w) = (ζ ⟨w, hw⟩ : ℂ)⁻¹ from awayUnit_mul hζ hk ⟨w, hw⟩]
  · have hx' : h₁ * x * h₂ ∉ (K : Set G) * Z := by
      intro hm
      obtain ⟨k, hk, w, hw, h⟩ := Set.mem_mul.mp hm
      apply hx
      refine ⟨h₁⁻¹ * k * h₂⁻¹, K.mul_mem (K.mul_mem (K.inv_mem h₁K) hk) (K.inv_mem h₂K), w, hw,
        ?_⟩
      have hc := Subgroup.mem_center_iff.mp (hZ hw) h₂⁻¹
      calc h₁⁻¹ * k * h₂⁻¹ * w = h₁⁻¹ * (k * w) * h₂⁻¹ := by simp only [mul_assoc, hc]
        _ = x := by rw [h]; group
    rw [awayUnit_eq_zero hx, awayUnit_eq_zero hx']

/-- If `ζ` is trivial on `K ∩ Z` for an open subgroup `K`, then `ζ` is locally constant:
Arthur's character `ζ^V` is automatically smooth. -/
theorem isLocallyConstant_of_trivialOn [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsOpen (K : Set G)) (hζ : ∀ z : Z, (z : G) ∈ K → ζ z = 1) :
    IsLocallyConstant ζ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z₀
  have hopen : IsOpen {z : Z | (z₀ : G)⁻¹ * z ∈ K} :=
    hK.preimage (continuous_const.mul continuous_subtype_val)
  filter_upwards [hopen.mem_nhds (by simp)] with z hz
  have h1 := hζ (z₀⁻¹ * z) hz
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1.symm

/-- For an open subgroup `K`, `u^V` is locally constant. -/
theorem isLocallyConstant_awayUnit [TopologicalSpace G] [IsTopologicalGroup G]
    (hZ : Z ≤ Subgroup.center G) (hζ : ∀ z : Z, (z : G) ∈ K → ζ z = 1)
    (hK : IsOpen (K : Set G)) : IsLocallyConstant (awayUnit K Z ζ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hopen : IsOpen {y : G | x⁻¹ * y ∈ K} :=
    hK.preimage (continuous_const.mul continuous_id)
  filter_upwards [hopen.mem_nhds (by simp)] with y hy
  have e := isBiInvariant_awayUnit hZ hζ 1 K.one_mem (x⁻¹ * y) hy x
  simpa using e

/-- The character `ζ` with its local constancy from `isLocallyConstant_of_trivialOn`. -/
def smoothCharacterOfTrivialOn [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsOpen (K : Set G)) (hζ : ∀ z : Z, (z : G) ∈ K → ζ z = 1) :
    SmoothUnitaryCharacter Z where
  toMonoidHom := ζ
  locallyConstant := isLocallyConstant_of_trivialOn hK hζ

/-- For a compact open `K`, `u^V` is a test function in `H(G^V, ζ^V)`: locally constant,
`ζ⁻¹`-equivariant, compactly supported modulo `Z`. -/
theorem awayUnit_mem_centralCharacterTest [TopologicalSpace G] [IsTopologicalGroup G]
    [Z.Normal] (K : CompactOpenSubgroup G) (ω : SmoothUnitaryCharacter Z)
    (hZ : Z ≤ Subgroup.center G) (hω : ∀ z : Z, (z : G) ∈ K.toSubgroup → ω.toMonoidHom z = 1) :
    awayUnit K.toSubgroup Z ω.toMonoidHom ∈ CentralCharacterTest.submodule Z ω := by
  have hloc : IsLocallyConstant (awayUnit K.toSubgroup Z ω.toMonoidHom) :=
    (isBiInvariant_awayUnit hZ hω).isLocallyConstant
  have heq := isEquivariant_awayUnit hZ hω
  refine ⟨hloc, ?_, heq⟩
  have hclosed := (CentralCharacterTest.isClopen_quotientSupport_of_equivariant hloc heq).isClosed
  refine IsCompact.of_isClosed_subset (K.2.image (QuotientGroup.continuous_mk (N := Z)))
    hclosed ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [support_awayUnit hω] at hx
  obtain ⟨k, hk, w, hw, rfl⟩ := Set.mem_mul.mp hx
  exact ⟨k, hk, (QuotientGroup.mk_mul_of_mem k hw).symm⟩

/-- `u^V` for a product: if `K = K₁ × K₂`, `Z = Z₁ × Z₂` and `ζ = ζ₁ × ζ₂`, then
`u = u₁ ⊗ u₂` (Arthur's `u^V = u^V_S u^S` for `V ⊆ S`). -/
theorem awayUnit_prod {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂]
    {K₁ Z₁ : Subgroup G₁} {K₂ Z₂ : Subgroup G₂} {ζ₁ : Z₁ →* Circle} {ζ₂ : Z₂ →* Circle}
    (hζ₁ : ∀ z : Z₁, (z : G₁) ∈ K₁ → ζ₁ z = 1) (hζ₂ : ∀ z : Z₂, (z : G₂) ∈ K₂ → ζ₂ z = 1)
    (x : G₁ × G₂) :
    awayUnit (K₁.prod K₂) (Z₁.prod Z₂) (prodCharacter ζ₁ ζ₂) x =
      awayUnit K₁ Z₁ ζ₁ x.1 * awayUnit K₂ Z₂ ζ₂ x.2 := by
  have hζ : ∀ z : Z₁.prod Z₂, (z : G₁ × G₂) ∈ K₁.prod K₂ → prodCharacter ζ₁ ζ₂ z = 1 := by
    intro z hz
    rw [prodCharacter_apply, hζ₁ _ hz.1, hζ₂ _ hz.2, mul_one]
  by_cases h₁ : x.1 ∈ (K₁ : Set G₁) * Z₁
  · by_cases h₂ : x.2 ∈ (K₂ : Set G₂) * Z₂
    · obtain ⟨k₁, hk₁, z₁, hz₁, e₁⟩ := Set.mem_mul.mp h₁
      obtain ⟨k₂, hk₂, z₂, hz₂, e₂⟩ := Set.mem_mul.mp h₂
      have e : x = (k₁, k₂) * ((⟨(z₁, z₂), hz₁, hz₂⟩ : Z₁.prod Z₂) : G₁ × G₂) :=
        Prod.ext e₁.symm e₂.symm
      rw [e, awayUnit_mul hζ ⟨hk₁, hk₂⟩, prodCharacter_apply]
      simp only [Prod.fst_mul, Prod.snd_mul]
      rw [show awayUnit K₁ Z₁ ζ₁ (k₁ * z₁) = (ζ₁ ⟨z₁, hz₁⟩ : ℂ)⁻¹ from
          awayUnit_mul hζ₁ hk₁ ⟨z₁, hz₁⟩,
        show awayUnit K₂ Z₂ ζ₂ (k₂ * z₂) = (ζ₂ ⟨z₂, hz₂⟩ : ℂ)⁻¹ from
          awayUnit_mul hζ₂ hk₂ ⟨z₂, hz₂⟩, Circle.coe_mul, mul_inv]
    · rw [awayUnit_eq_zero (x := x.2) h₂, mul_zero, awayUnit_eq_zero]
      intro hm
      obtain ⟨k, hk, z, hz, rfl⟩ := Set.mem_mul.mp hm
      exact h₂ (Set.mem_mul.mpr ⟨k.2, hk.2, z.2, hz.2, rfl⟩)
  · rw [awayUnit_eq_zero (x := x.1) h₁, zero_mul, awayUnit_eq_zero]
    intro hm
    obtain ⟨k, hk, z, hz, rfl⟩ := Set.mem_mul.mp hm
    exact h₁ (Set.mem_mul.mpr ⟨k.1, hk.1, z.1, hz.1, rfl⟩)

/-- For `Z = 1`, `u^V` is the characteristic function of `K`. -/
theorem awayUnit_bot (ζ : (⊥ : Subgroup G) →* Circle) :
    awayUnit K ⊥ ζ = (K : Set G).indicator 1 := by
  ext x
  have hζ : ∀ z : (⊥ : Subgroup G), (z : G) ∈ K → ζ z = 1 := fun z _ => by
    rw [Subsingleton.elim z 1, map_one]
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, ← mul_one x,
      show (1 : G) = (((1 : (⊥ : Subgroup G))) : G) from rfl, awayUnit_mul hζ hx, map_one]
    simp
  · rw [Set.indicator_of_notMem hx, awayUnit_eq_zero]
    intro hm
    obtain ⟨k, hk, z, hz, rfl⟩ := Set.mem_mul.mp hm
    rw [Subgroup.mem_bot.mp hz, mul_one] at hx
    exact hx hk

end AwayUnit

/-! ### The adelic extension `ḟ = f u^V` -/

section Extension

variable {GV : Type u} [Group GV] {GW : Type v} [Group GW] {a : Type w} [AddCommGroup a]
  (HV : GV →* Multiplicative a) (HW : GW →* Multiplicative a) (L : AddSubgroup a)
  (K Z : Subgroup GW) (ζ : Z →* Circle)

/-- Arthur's adelic extension `f ↦ ḟ = f u^V` (A stable trace formula I, p. 14) from functions
on `G_V^Z = heightSubgroup H_V L` to functions on `G(A)^Z = heightSubgroup (H_V.coprod H^V) L`
inside `G_V × G^V`: `ḟ(x_V, x^V) = f(x_V) u^V(x^V)`. Where `u^V(x^V) ≠ 0` the component `x_V`
lies in `G_V^Z` (`fst_mem_heightSubgroup`); elsewhere the value is `0`. -/
def adelicExtension :
    (heightSubgroup HV L → ℂ) →ₗ[ℂ] (heightSubgroup (HV.coprod HW) L → ℂ) where
  toFun f x := extendByZero (heightSubgroup HV L) f (x : GV × GW).1 *
    awayUnit K Z ζ (x : GV × GW).2
  map_add' f g := by
    ext x
    simp only [map_add, Pi.add_apply, add_mul]
  map_smul' c f := by
    ext x
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]

variable {HV HW L K Z ζ}

theorem adelicExtension_apply' (f : heightSubgroup HV L → ℂ)
    (x : heightSubgroup (HV.coprod HW) L) :
    adelicExtension HV HW L K Z ζ f x =
      extendByZero (heightSubgroup HV L) f (x : GV × GW).1 * awayUnit K Z ζ (x : GV × GW).2 :=
  rfl

/-- The heights of `K Z` lie in `L` when `H^V` is trivial on `K` and maps `Z` into `L`. -/
theorem toAdd_mem_of_mem_mul (hK : ∀ k ∈ K, HW k = 1)
    (hZL : ∀ z ∈ Z, Multiplicative.toAdd (HW z) ∈ L) {w : GW} (hw : w ∈ (K : Set GW) * Z) :
    Multiplicative.toAdd (HW w) ∈ L := by
  obtain ⟨k, hk, z, hz, rfl⟩ := hw
  rw [map_mul, hK k hk, one_mul]
  exact hZL z hz

/-- If `x ∈ G(A)^Z` and `x^V ∈ K^V Z^V`, then `x_V ∈ G_V^Z`. -/
theorem fst_mem_heightSubgroup (hK : ∀ k ∈ K, HW k = 1)
    (hZL : ∀ z ∈ Z, Multiplicative.toAdd (HW z) ∈ L) {x : GV × GW}
    (hx : x ∈ heightSubgroup (HV.coprod HW) L) (hx₂ : x.2 ∈ (K : Set GW) * Z) :
    x.1 ∈ heightSubgroup HV L :=
  fst_mem_heightSubgroup_of_coprod (w := x.2) hx (toAdd_mem_of_mem_mul hK hZL hx₂)

/-- Conversely `(y, k z) ∈ G(A)^Z` for `y ∈ G_V^Z`, `k ∈ K^V`, `z ∈ Z^V`. -/
theorem mk_mem_heightSubgroup (hK : ∀ k ∈ K, HW k = 1)
    (hZL : ∀ z ∈ Z, Multiplicative.toAdd (HW z) ∈ L) {y : GV} (hy : y ∈ heightSubgroup HV L)
    {w : GW} (hw : w ∈ (K : Set GW) * Z) : (y, w) ∈ heightSubgroup (HV.coprod HW) L :=
  mk_mem_heightSubgroup_coprod hy (toAdd_mem_of_mem_mul hK hZL hw)

/-- The value `ḟ(y, k z) = ζ(z)⁻¹ f(y)`: along each slice `G_V^Z × {k z}`, `ḟ` is a multiple
of `f`. -/
theorem adelicExtension_apply (hζ : ∀ z : Z, (z : GW) ∈ K → ζ z = 1)
    (f : heightSubgroup HV L → ℂ) {y : GV} (hy : y ∈ heightSubgroup HV L) {k : GW}
    (hk : k ∈ K) (z : Z) (hx : (y, k * (z : GW)) ∈ heightSubgroup (HV.coprod HW) L) :
    adelicExtension HV HW L K Z ζ f ⟨(y, k * z), hx⟩ = (ζ z : ℂ)⁻¹ * f ⟨y, hy⟩ := by
  rw [adelicExtension_apply', extendByZero_of_mem f hy, awayUnit_mul hζ hk, mul_comm]

/-- `ḟ` extends `f`: `ḟ(y, 1) = f(y)`. -/
theorem adelicExtension_apply_one (hζ : ∀ z : Z, (z : GW) ∈ K → ζ z = 1)
    (f : heightSubgroup HV L → ℂ) {y : GV} (hy : y ∈ heightSubgroup HV L)
    (hx : (y, (1 : GW)) ∈ heightSubgroup (HV.coprod HW) L) :
    adelicExtension HV HW L K Z ζ f ⟨(y, 1), hx⟩ = f ⟨y, hy⟩ := by
  have e := adelicExtension_apply (K := K) (HW := HW) hζ f hy K.one_mem 1
    (by simpa using hx)
  simp only [OneMemClass.coe_one, mul_one, map_one, Circle.coe_one, inv_one, one_mul] at e
  exact e

theorem adelicExtension_eq_zero (f : heightSubgroup HV L → ℂ)
    {x : heightSubgroup (HV.coprod HW) L} (hx : (x : GV × GW).2 ∉ (K : Set GW) * Z) :
    adelicExtension HV HW L K Z ζ f x = 0 := by
  rw [adelicExtension_apply', awayUnit_eq_zero hx, mul_zero]

/-- The adelic extension is injective. -/
theorem adelicExtension_injective (hK : ∀ k ∈ K, HW k = 1)
    (hZL : ∀ z ∈ Z, Multiplicative.toAdd (HW z) ∈ L)
    (hζ : ∀ z : Z, (z : GW) ∈ K → ζ z = 1) :
    Function.Injective (adelicExtension HV HW L K Z ζ) := by
  intro f g hfg
  ext y
  have hx : ((y : GV), (1 : GW)) ∈ heightSubgroup (HV.coprod HW) L :=
    mk_mem_heightSubgroup hK hZL y.2 ⟨1, K.one_mem, 1, Z.one_mem, one_mul 1⟩
  have := congrFun hfg ⟨_, hx⟩
  rwa [adelicExtension_apply_one hζ f y.2, adelicExtension_apply_one hζ g y.2] at this

/-- The character law: if `f` is `ζ_V⁻¹`-equivariant on `G_V^Z`, then `ḟ` is
`(ζ_V × ζ^V)⁻¹`-equivariant under `Z(A) = Z_V × Z^V`. -/
theorem IsEquivariant.adelicExtension (hZ : Z ≤ Subgroup.center GW)
    (hζ : ∀ z : Z, (z : GW) ∈ K → ζ z = 1) (hZL : ∀ z ∈ Z, Multiplicative.toAdd (HW z) ∈ L)
    {ZV : Subgroup GV} {ζV : ZV →* Circle} (hZV : ZV ≤ heightSubgroup HV L)
    {f : heightSubgroup HV L → ℂ}
    (hf : IsEquivariant (ZV.subgroupOf (heightSubgroup HV L)) (restrictCharacter hZV ζV) f) :
    IsEquivariant ((ZV.prod Z).subgroupOf (heightSubgroup (HV.coprod HW) L))
      (restrictCharacter (prod_le_heightSubgroup hZV hZL) (prodCharacter ζV ζ))
      (adelicExtension HV HW L K Z ζ f) :=
  ((hf.extendByZero hZV).tensor (isEquivariant_awayUnit hZ hζ)).restrict
    (prod_le_heightSubgroup hZV hZL)

/-- The level: `ḟ` is invariant under left and right translation by `K^V`. -/
theorem adelicExtension_mul_level (hZ : Z ≤ Subgroup.center GW)
    (hK : ∀ k ∈ K, HW k = 1) (hζ : ∀ z : Z, (z : GW) ∈ K → ζ z = 1)
    (f : heightSubgroup HV L → ℂ) {k₁ k₂ : GW} (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K)
    (x : heightSubgroup (HV.coprod HW) L) :
    adelicExtension HV HW L K Z ζ f
        (⟨(1, k₁), mk_mem_heightSubgroup_coprod (one_mem _) (by simp [hK k₁ hk₁])⟩ * x *
          ⟨(1, k₂), mk_mem_heightSubgroup_coprod (one_mem _) (by simp [hK k₂ hk₂])⟩) =
      adelicExtension HV HW L K Z ζ f x := by
  simp only [adelicExtension_apply', Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, one_mul,
    mul_one]
  rw [isBiInvariant_awayUnit hZ hζ k₁ hk₁ k₂ hk₂]

end Extension

/-! ### Support modulo the centre and continuity -/

section Topology

variable {GV : Type u} [Group GV] [TopologicalSpace GV] [IsTopologicalGroup GV]
  {GW : Type v} [Group GW] [TopologicalSpace GW] [IsTopologicalGroup GW]
  {a : Type w} [AddCommGroup a]
  {HV : GV →* Multiplicative a} {HW : GW →* Multiplicative a} {L : AddSubgroup a}
  {K Z : Subgroup GW} {ζ : Z →* Circle}

/-- The support: if `f` has compact support modulo `Z_V` on `G_V^Z`, and `K^V` is compact,
then `ḟ` has compact support modulo `Z(A) = Z_V × Z^V` on `G(A)^Z`. -/
theorem HasCompactSupportModulo.adelicExtension (hZ : Z ≤ Subgroup.center GW)
    (hK : ∀ k ∈ K, HW k = 1) (hZL : ∀ z ∈ Z, Multiplicative.toAdd (HW z) ∈ L)
    (hKc : IsCompact (K : Set GW)) (hZc : IsClosed (Z : Set GW))
    {ZV : Subgroup GV} (hZVc : IsClosed (ZV : Set GV)) (hZV : ZV ≤ heightSubgroup HV L)
    {f : heightSubgroup HV L → ℂ}
    (hf : HasCompactSupportModulo (ZV.subgroupOf (heightSubgroup HV L)) f) :
    HasCompactSupportModulo ((ZV.prod Z).subgroupOf (heightSubgroup (HV.coprod HW) L))
      (adelicExtension HV HW L K Z ζ f) := by
  obtain ⟨C, hC, hfC⟩ := hf
  let μ : heightSubgroup HV L × K → heightSubgroup (HV.coprod HW) L := fun p =>
    ⟨((p.1 : GV), (p.2 : GW)), mk_mem_heightSubgroup hK hZL p.1.2
      (Set.mem_mul.mpr ⟨p.2, p.2.2, 1, Z.one_mem, mul_one _⟩)⟩
  have hμ : Continuous μ :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hcomp : IsCompact (μ '' (C ×ˢ Set.univ)) := (hC.prod isCompact_univ).image hμ
  refine ⟨μ '' (C ×ˢ Set.univ), hcomp, ?_⟩
  refine closure_minimal ?_ (IsClosed.mul_right_of_isCompact
    ((hZVc.prod hZc).preimage continuous_subtype_val) hcomp)
  intro x hx
  have hu : awayUnit K Z ζ (x : GV × GW).2 ≠ 0 := fun h =>
    hx (by rw [adelicExtension_apply', h, mul_zero])
  have hx₂ := mem_mul_of_awayUnit_ne_zero hu
  have hx₁ := fst_mem_heightSubgroup hK hZL x.2 hx₂
  have hfx : f ⟨_, hx₁⟩ ≠ 0 := fun h =>
    hx (by rw [adelicExtension_apply', extendByZero_of_mem f hx₁, h, zero_mul])
  obtain ⟨zv, hzv, c, hc, hzc⟩ := Set.mem_mul.mp (hfC (subset_tsupport f hfx))
  obtain ⟨k, hk, z, hz, hkz⟩ := Set.mem_mul.mp hx₂
  have hzv' : ((zv : GV)) ∈ ZV := hzv
  refine Set.mem_mul.mpr ⟨⟨((zv : GV), z), prod_le_heightSubgroup hZV hZL ⟨hzv', hz⟩⟩,
    ⟨hzv', hz⟩, μ (c, ⟨k, hk⟩), ⟨(c, ⟨k, hk⟩), ⟨hc, trivial⟩, rfl⟩, ?_⟩
  have e₁ := congrArg Subtype.val hzc
  have e₂ := Subgroup.mem_center_iff.mp (hZ hz) k
  apply Subtype.ext
  apply Prod.ext
  · simpa [μ] using e₁
  · simp only [Subgroup.coe_mul, Prod.snd_mul, μ]
    rw [← e₂, hkz]

omit [IsTopologicalGroup GV] in
/-- Continuity: if `K^V` is open and `f` is continuous on `G_V^Z`, then `ḟ` is continuous on
`G(A)^Z`. Near a point with `x^V ∈ K^V Z^V`, `ḟ` is a constant multiple of `f`; elsewhere it
vanishes on an open set. -/
theorem continuous_adelicExtension (hZ : Z ≤ Subgroup.center GW) (hK : ∀ k ∈ K, HW k = 1)
    (hZL : ∀ z ∈ Z, Multiplicative.toAdd (HW z) ∈ L)
    (hζ : ∀ z : Z, (z : GW) ∈ K → ζ z = 1) (hKo : IsOpen (K : Set GW))
    {f : heightSubgroup HV L → ℂ} (hf : Continuous f) :
    Continuous (adelicExtension HV HW L K Z ζ f) := by
  have hu := isLocallyConstant_awayUnit hZ hζ hKo
  have hsupp : IsClopen (support (awayUnit K Z ζ)) := (hu.isClopen_fiber 0).compl
  let W : Set (heightSubgroup (HV.coprod HW) L) :=
    {x | (x : GV × GW).2 ∈ support (awayUnit K Z ζ)}
  have hval : Continuous fun x : heightSubgroup (HV.coprod HW) L => (x : GV × GW).2 :=
    continuous_snd.comp continuous_subtype_val
  have hW : IsClopen W := hsupp.preimage hval
  have hmem (y : W) : ((y : heightSubgroup (HV.coprod HW) L) : GV × GW).1 ∈
      heightSubgroup HV L :=
    fst_mem_heightSubgroup hK hZL y.1.2 (by rw [← support_awayUnit hζ]; exact y.2)
  have hon : ContinuousOn (Ordinary.adelicExtension HV HW L K Z ζ f) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : W.domRestrict (Ordinary.adelicExtension HV HW L K Z ζ f) = fun y =>
        f ⟨_, hmem y⟩ * awayUnit K Z ζ ((y : heightSubgroup (HV.coprod HW) L) : GV × GW).2 := by
      funext y
      rw [Set.domRestrict_apply, adelicExtension_apply', extendByZero_of_mem f (hmem y)]
    rw [e]
    refine (hf.comp ?_).mul (hu.continuous.comp (hval.comp continuous_subtype_val))
    exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hoff : ContinuousOn (Ordinary.adelicExtension HV HW L K Z ζ f) Wᶜ :=
    (continuousOn_const (c := (0 : ℂ))).congr fun y hy =>
      adelicExtension_eq_zero f (by rw [← support_awayUnit hζ]; exact hy)
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ W
  · exact hon.continuousAt (hW.isOpen.mem_nhds hx)
  · exact hoff.continuousAt (hW.compl.isOpen.mem_nhds hx)

end Topology

/-! ### The continuous test spaces and the extension between them -/

section ContinuousTest

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The continuous `ζ⁻¹`-equivariant functions with compact support modulo `Z`: the ambient
space `C_c(G, ζ)` of the smooth test spaces `H(G, ζ)`. -/
def continuousTestSubmodule (Z : Subgroup G) (ζ : Z →* Circle) : Submodule ℂ (G → ℂ) where
  carrier := {f | Continuous f ∧ IsEquivariant Z ζ f ∧ HasCompactSupportModulo Z f}
  zero_mem' := ⟨continuous_const, isEquivariant_zero, hasCompactSupportModulo_zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.1.smul c, hf.2.2.smul c⟩

theorem mem_continuousTestSubmodule {Z : Subgroup G} {ζ : Z →* Circle} {f : G → ℂ} :
    f ∈ continuousTestSubmodule Z ζ ↔
      Continuous f ∧ IsEquivariant Z ζ f ∧ HasCompactSupportModulo Z f :=
  Iff.rfl

end ContinuousTest

section ContinuousExtension

variable {GV : Type u} [Group GV] [TopologicalSpace GV] [IsTopologicalGroup GV]
  {GW : Type v} [Group GW] [TopologicalSpace GW] [IsTopologicalGroup GW]
  {a : Type w} [AddCommGroup a]
  {HV : GV →* Multiplicative a} {HW : GW →* Multiplicative a} {L : AddSubgroup a}
  {K Z : Subgroup GW} {ζ : Z →* Circle} {ZV : Subgroup GV} {ζV : ZV →* Circle}

/-- The adelic extension `f ↦ f u^V` maps `C_c(G_V^Z, ζ_V)` into `C_c(G(A)^Z, ζ)`, for a compact
open `K^V`, a closed central `Z^V` with heights in `L`, `ζ^V` trivial on `K^V ∩ Z^V`, and a closed
`Z_V ⊆ G_V^Z`. With `G^V` replaced by `G^V_S` it is the enlargement
`C_c(G_V^Z, ζ_V) → C_c(G_S^Z, ζ_S)`. -/
theorem adelicExtension_mem_continuousTestSubmodule (hZ : Z ≤ Subgroup.center GW)
    (hK : ∀ k ∈ K, HW k = 1) (hZL : ∀ z ∈ Z, Multiplicative.toAdd (HW z) ∈ L)
    (hζ : ∀ z : Z, (z : GW) ∈ K → ζ z = 1) (hKc : IsCompact (K : Set GW))
    (hKo : IsOpen (K : Set GW)) (hZc : IsClosed (Z : Set GW)) (hZVc : IsClosed (ZV : Set GV))
    (hZV : ZV ≤ heightSubgroup HV L) {f : heightSubgroup HV L → ℂ}
    (hf : f ∈ continuousTestSubmodule (ZV.subgroupOf (heightSubgroup HV L))
      (restrictCharacter hZV ζV)) :
    adelicExtension HV HW L K Z ζ f ∈
      continuousTestSubmodule ((ZV.prod Z).subgroupOf (heightSubgroup (HV.coprod HW) L))
        (restrictCharacter (prod_le_heightSubgroup hZV hZL) (prodCharacter ζV ζ)) :=
  ⟨continuous_adelicExtension hZ hK hZL hζ hKo hf.1, hf.2.1.adelicExtension hZ hζ hZL hZV,
    hf.2.2.adelicExtension hZ hK hZL hKc hZc hZVc hZV⟩

end ContinuousExtension

/-! ### Enlargement `V ⊆ S` and transitivity -/

section Enlargement

variable {GV : Type u} [Group GV] {G₁ : Type v} [Group G₁] {G₂ : Type x} [Group G₂]
  {a : Type w} [AddCommGroup a]
  {HV : GV →* Multiplicative a} {H₁ : G₁ →* Multiplicative a} {H₂ : G₂ →* Multiplicative a}
  {L : AddSubgroup a} {K₁ Z₁ : Subgroup G₁} {ζ₁ : Z₁ →* Circle}
  {K₂ Z₂ : Subgroup G₂} {ζ₂ : Z₂ →* Circle}

theorem prodAssoc_mem_heightSubgroup {x : (GV × G₁) × G₂}
    (hx : x ∈ heightSubgroup ((HV.coprod H₁).coprod H₂) L) :
    MulEquiv.prodAssoc x ∈ heightSubgroup (HV.coprod (H₁.coprod H₂)) L := by
  rw [mem_heightSubgroup] at hx ⊢
  simpa [MulEquiv.prodAssoc, MonoidHom.coprod_apply, mul_assoc] using hx

/-- Compatibility of the enlargement with the adelic extension, and transitivity. With
`G_S = G_V × G^V_S` and `G^V = G^V_S × G^S`, the enlargement `f ↦ f u^V_S` followed by
`f_S ↦ f_S u^S` is the adelic extension `f ↦ f u^V` for `u^V = u^V_S ⊗ u^S`, up to the
reassociation `(G_V × G^V_S) × G^S ≃ G_V × (G^V_S × G^S)`. Read with `G^S` replaced by
`G^S_{S'}`, this is the transitivity of the enlargements for `V ⊆ S ⊆ S'`. -/
theorem adelicExtension_adelicExtension (hK₂ : ∀ k ∈ K₂, H₂ k = 1)
    (hZL₂ : ∀ z ∈ Z₂, Multiplicative.toAdd (H₂ z) ∈ L)
    (hζ₁ : ∀ z : Z₁, (z : G₁) ∈ K₁ → ζ₁ z = 1) (hζ₂ : ∀ z : Z₂, (z : G₂) ∈ K₂ → ζ₂ z = 1)
    (f : heightSubgroup HV L → ℂ) (x : heightSubgroup ((HV.coprod H₁).coprod H₂) L) :
    adelicExtension (HV.coprod H₁) H₂ L K₂ Z₂ ζ₂ (adelicExtension HV H₁ L K₁ Z₁ ζ₁ f) x =
      adelicExtension HV (H₁.coprod H₂) L (K₁.prod K₂) (Z₁.prod Z₂) (prodCharacter ζ₁ ζ₂) f
        ⟨MulEquiv.prodAssoc (x : (GV × G₁) × G₂), prodAssoc_mem_heightSubgroup x.2⟩ := by
  rw [adelicExtension_apply', adelicExtension_apply', awayUnit_prod hζ₁ hζ₂]
  simp only [MulEquiv.prodAssoc, MulEquiv.coe_mk, Equiv.prodAssoc_apply]
  by_cases h₂ : (x : (GV × G₁) × G₂).2 ∈ (K₂ : Set G₂) * Z₂
  · have h := fst_mem_heightSubgroup hK₂ hZL₂ x.2 h₂
    rw [extendByZero_of_mem _ h, adelicExtension_apply', mul_assoc]
  · rw [awayUnit_eq_zero (x := (x : (GV × G₁) × G₂).2) h₂, mul_zero, mul_zero, mul_zero]

end Enlargement

end Langlands.TraceFormula.Ordinary
