import Langlands.TraceFormula.Ordinary.Global

/-! # Products, components and convolution of central-character test functions

Constructions on Arthur's test spaces with a central character (Arthur, *A stable trace
formula I*, §1, pp. 13–15; *A stable trace formula III*, §6, p. 74).

* Components: for a `K`-group `G = ⊔ᵢ Gᵢ`, functions on the disjoint union are families of
  functions on the components (`sigmaFunEquiv`), and the test space is the product of the
  component test spaces (`componentSubmodule`, `componentEquiv`). Continuity, equivariance and
  compact support modulo the centre hold componentwise; for finitely many components one
  compact set serves all of them (`exists_isCompact_componentSupport`).
* Tensor products: `f₁ ⊗ f₂` and Arthur's `f₁ ⊗ conj(f₂)` on `G × G` for the character
  `ζ × ζ⁻¹`, in the continuous test spaces (`tensor_mem_continuousTestSubmodule`,
  `tensorConj_mem_continuousTestSubmodule`), in the nonarchimedean Hecke spaces
  (`heckeTensor`, `heckeTensorConj`) and in the Harish-Chandra Schwartz spaces with the
  product weights (`tensor_mem_centralSchwartz`, `nu_tensor_le`); finite tensor products
  `⊗ᵥ fᵥ` on `∏ᵥ Gᵥ` (`piTensor_mem_continuousTestSubmodule`).
* Quotients and convolution: `Z`-invariant functions on `G` induce functions on `G ⧸ Z`
  (`onQuotient`); the products `f₁ conj(f₂)` and the convolution integrands
  `f₁(y) f₂(y⁻¹x)` are `Z`-invariant; `convolution μ f₁ f₂` is the integral over `G ⧸ Z`
  and is again `ζ⁻¹`-equivariant.
-/

noncomputable section

open scoped ENNReal NNReal Topology Pointwise
open Function MeasureTheory

namespace Langlands.TraceFormula.Ordinary

universe u v w

open Hecke (SmoothUnitaryCharacter CentralCharacterTest)
open HarishChandraSchwartz (CompactOpenSubgroup nu IsBiInvariant weight)

section Components

variable {ι : Type w} {G : ι → Type u}

/-- Functions on a disjoint union `⊔ᵢ Gᵢ` are the families of functions on the components. -/
def sigmaFunEquiv : ((Σ i, G i) → ℂ) ≃ₗ[ℂ] (∀ i, G i → ℂ) :=
  LinearEquiv.piCurry ℂ (fun _ _ => ℂ)

@[simp] theorem sigmaFunEquiv_apply (f : (Σ i, G i) → ℂ) (i : ι) (x : G i) :
    sigmaFunEquiv f i x = f ⟨i, x⟩ :=
  rfl

@[simp] theorem sigmaFunEquiv_symm_apply (f : ∀ i, G i → ℂ) (x : Σ i, G i) :
    sigmaFunEquiv.symm f x = f x.1 x.2 :=
  rfl

/-- The functions on `⊔ᵢ Gᵢ` whose restriction to each component `Gᵢ` lies in `S i`. -/
def componentSubmodule (S : ∀ i, Submodule ℂ (G i → ℂ)) : Submodule ℂ ((Σ i, G i) → ℂ) :=
  (Submodule.pi Set.univ S).comap sigmaFunEquiv.toLinearMap

theorem mem_componentSubmodule {S : ∀ i, Submodule ℂ (G i → ℂ)} {f : (Σ i, G i) → ℂ} :
    f ∈ componentSubmodule S ↔ ∀ i, (fun x => f ⟨i, x⟩) ∈ S i := by
  simp only [componentSubmodule, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ,
    true_implies]
  rfl

/-- The test space of a `K`-group is the product of the test spaces of its components. -/
def componentEquiv (S : ∀ i, Submodule ℂ (G i → ℂ)) :
    componentSubmodule S ≃ₗ[ℂ] (∀ i, S i) where
  toFun f i := ⟨fun x => f.1 ⟨i, x⟩, mem_componentSubmodule.mp f.2 i⟩
  invFun f := ⟨fun x => (f x.1).1 x.2, mem_componentSubmodule.mpr fun i => (f i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem componentEquiv_apply (S : ∀ i, Submodule ℂ (G i → ℂ))
    (f : componentSubmodule S) (i : ι) (x : G i) :
    (componentEquiv S f i : G i → ℂ) x = f.1 ⟨i, x⟩ :=
  rfl

variable [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {Z : ∀ i, Subgroup (G i)} {ζ : ∀ i, Z i →* Circle}

/-- A function on `⊔ᵢ Gᵢ` is a continuous test function on every component exactly when it
is continuous and, on every component, `ζᵢ⁻¹`-equivariant with compact support modulo `Zᵢ`. -/
theorem mem_componentSubmodule_continuousTestSubmodule {f : (Σ i, G i) → ℂ} :
    f ∈ componentSubmodule (fun i => continuousTestSubmodule (Z i) (ζ i)) ↔
      Continuous f ∧ (∀ i, IsEquivariant (Z i) (ζ i) (fun x => f ⟨i, x⟩)) ∧
        ∀ i, HasCompactSupportModulo (Z i) (fun x => f ⟨i, x⟩) := by
  rw [mem_componentSubmodule, continuous_sigma_iff]
  simp only [mem_continuousTestSubmodule]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩,
    fun h i => ⟨h.1 i, h.2.1 i, h.2.2 i⟩⟩

/-- For finitely many components, one compact subset `C` of `⊔ᵢ Gᵢ` bounds the supports of
all components modulo the centres: `tsupport (f|Gᵢ) ⊆ Zᵢ (C ∩ Gᵢ)`. -/
theorem exists_isCompact_componentSupport [Finite ι] {f : (Σ i, G i) → ℂ}
    (hf : ∀ i, HasCompactSupportModulo (Z i) (fun x => f ⟨i, x⟩)) :
    ∃ C : Set (Σ i, G i), IsCompact C ∧
      ∀ i, tsupport (fun x => f ⟨i, x⟩) ⊆ (Z i : Set (G i)) * (Sigma.mk i ⁻¹' C) := by
  choose C hC hfC using hf
  refine ⟨⋃ i, Sigma.mk i '' C i, isCompact_iUnion fun i => (hC i).image continuous_sigmaMk,
    fun i => (hfC i).trans (Set.mul_subset_mul_left fun x hx => ?_)⟩
  exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩

omit [∀ i, TopologicalSpace (G i)] in
/-- Arthur's central torus acts diagonally on a `K`-group: if a group `A` maps to every `Zᵢ`
by `φᵢ` with `ζᵢ ∘ φᵢ = ζ_A`, a function that is `ζᵢ⁻¹`-equivariant on every component
satisfies `f(φ(a) x) = ζ_A(a)⁻¹ f(x)` on `⊔ᵢ Gᵢ`. -/
theorem IsEquivariant.sigma {A : Type v} [Group A] (φ : ∀ i, A →* G i) (hφ : ∀ i a, φ i a ∈ Z i)
    (ζA : A →* Circle) (hζ : ∀ i a, ζ i ⟨φ i a, hφ i a⟩ = ζA a) {f : (Σ i, G i) → ℂ}
    (hf : ∀ i, IsEquivariant (Z i) (ζ i) (fun x => f ⟨i, x⟩)) (a : A) (x : Σ i, G i) :
    f ⟨x.1, φ x.1 a * x.2⟩ = (ζA a : ℂ)⁻¹ * f x := by
  have h := hf x.1 ⟨φ x.1 a, hφ x.1 a⟩ x.2
  rw [hζ] at h
  exact h

end Components

section Tensor

variable {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂]
  {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}

omit [Group G₁] [Group G₂] in
/-- The nonzero set of `f₁ ⊗ f₂` is the product of the nonzero sets. -/
theorem support_tensor (f₁ : G₁ → ℂ) (f₂ : G₂ → ℂ) :
    support (fun x : G₁ × G₂ => f₁ x.1 * f₂ x.2) = support f₁ ×ˢ support f₂ := by
  ext x
  simp only [mem_support, Set.mem_prod, ne_eq, mul_eq_zero, not_or]

theorem prod_mul_prod_subset (C₁ : Set G₁) (C₂ : Set G₂) :
    ((Z₁ : Set G₁) * C₁) ×ˢ ((Z₂ : Set G₂) * C₂) ⊆
      ((Z₁.prod Z₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂)) * (C₁ ×ˢ C₂) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨z₁, hz₁, c₁, hc₁, hx⟩ := Set.mem_mul.mp hx
  obtain ⟨z₂, hz₂, c₂, hc₂, hy⟩ := Set.mem_mul.mp hy
  exact Set.mem_mul.mpr ⟨(z₁, z₂), ⟨hz₁, hz₂⟩, (c₁, c₂), ⟨hc₁, hc₂⟩, Prod.ext hx hy⟩

variable [TopologicalSpace G₁] [TopologicalSpace G₂]

omit [Group G₁] [Group G₂] in
theorem tsupport_tensor_subset (f₁ : G₁ → ℂ) (f₂ : G₂ → ℂ) :
    tsupport (fun x : G₁ × G₂ => f₁ x.1 * f₂ x.2) ⊆ tsupport f₁ ×ˢ tsupport f₂ := by
  refine closure_minimal ?_ ((isClosed_tsupport f₁).prod (isClosed_tsupport f₂))
  rw [support_tensor]
  exact Set.prod_mono (subset_tsupport f₁) (subset_tsupport f₂)

/-- `f₁ ⊗ f₂` has compact support modulo `Z₁ × Z₂`. -/
theorem HasCompactSupportModulo.tensor {f₁ : G₁ → ℂ} {f₂ : G₂ → ℂ}
    (h₁ : HasCompactSupportModulo Z₁ f₁) (h₂ : HasCompactSupportModulo Z₂ f₂) :
    HasCompactSupportModulo (Z₁.prod Z₂) (fun x => f₁ x.1 * f₂ x.2) := by
  obtain ⟨C₁, hC₁, hf₁⟩ := h₁
  obtain ⟨C₂, hC₂, hf₂⟩ := h₂
  exact ⟨C₁ ×ˢ C₂, hC₁.prod hC₂, (tsupport_tensor_subset f₁ f₂).trans
    ((Set.prod_mono hf₁ hf₂).trans (prod_mul_prod_subset C₁ C₂))⟩

/-- The tensor product of continuous test functions is a continuous test function on
`G₁ × G₂` for the character `ζ₁ × ζ₂`. -/
theorem tensor_mem_continuousTestSubmodule {ζ₁ : Z₁ →* Circle} {ζ₂ : Z₂ →* Circle}
    {f₁ : G₁ → ℂ} {f₂ : G₂ → ℂ} (h₁ : f₁ ∈ continuousTestSubmodule Z₁ ζ₁)
    (h₂ : f₂ ∈ continuousTestSubmodule Z₂ ζ₂) :
    (fun x : G₁ × G₂ => f₁ x.1 * f₂ x.2) ∈
      continuousTestSubmodule (Z₁.prod Z₂) (prodCharacter ζ₁ ζ₂) :=
  ⟨(h₁.1.comp continuous_fst).mul (h₂.1.comp continuous_snd), h₁.2.1.tensor h₂.2.1,
    h₁.2.2.tensor h₂.2.2⟩

/-- The complex conjugate of a continuous `ζ⁻¹`-equivariant test function is a continuous
`ζ`-equivariant test function. -/
theorem conj_mem_continuousTestSubmodule {Z : Subgroup G₁} {ζ : Z →* Circle} {f : G₁ → ℂ}
    (h : f ∈ continuousTestSubmodule Z ζ) :
    (fun x => (starRingEnd ℂ) (f x)) ∈ continuousTestSubmodule Z ζ⁻¹ :=
  ⟨Complex.continuous_conj.comp h.1, h.2.1.conj,
    h.2.2.mono (closure_mono fun x hx => by simpa using hx)⟩

/-- Arthur's `f₁ ⊗ conj(f₂)` on `G × G` (A stable trace formula III, §6, p. 74) is a
continuous test function for `Z × Z` and the character `ζ × ζ⁻¹`. -/
theorem tensorConj_mem_continuousTestSubmodule {Z : Subgroup G₁} {ζ : Z →* Circle}
    {f₁ f₂ : G₁ → ℂ} (h₁ : f₁ ∈ continuousTestSubmodule Z ζ)
    (h₂ : f₂ ∈ continuousTestSubmodule Z ζ) :
    (fun x : G₁ × G₁ => f₁ x.1 * (starRingEnd ℂ) (f₂ x.2)) ∈
      continuousTestSubmodule (Z.prod Z) (prodCharacter ζ ζ⁻¹) :=
  tensor_mem_continuousTestSubmodule h₁ (conj_mem_continuousTestSubmodule h₂)

end Tensor

section PiTensor

variable {ι : Type w} [Fintype ι] {H : ι → Type u} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] {Y : ∀ i, Subgroup (H i)}

omit [∀ i, Group (H i)] in
theorem tsupport_piTensor_subset (f : ∀ i, H i → ℂ) :
    tsupport (fun x : ∀ i, H i => ∏ i, f i (x i)) ⊆ Set.univ.pi fun i => tsupport (f i) := by
  refine closure_minimal (fun x hx i _ => subset_tsupport (f i) ?_)
    (isClosed_set_pi fun i _ => isClosed_tsupport (f i))
  exact (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i)

omit [Fintype ι] [∀ i, TopologicalSpace (H i)] in
theorem pi_mul_subset (C : ∀ i, Set (H i)) :
    (Set.univ.pi fun i => (Y i : Set (H i)) * C i) ⊆
      ((Subgroup.pi Set.univ Y : Subgroup (∀ i, H i)) : Set (∀ i, H i)) * Set.univ.pi C := by
  intro x hx
  choose z hz c hc hzc using fun i => Set.mem_mul.mp (hx i (Set.mem_univ i))
  exact Set.mem_mul.mpr ⟨z, fun i _ => hz i, c, fun i _ => hc i, funext hzc⟩

/-- `⊗ᵢ fᵢ` has compact support modulo `∏ᵢ Yᵢ`. -/
theorem HasCompactSupportModulo.piTensor {f : ∀ i, H i → ℂ}
    (hf : ∀ i, HasCompactSupportModulo (Y i) (f i)) :
    HasCompactSupportModulo (Subgroup.pi Set.univ Y) (fun x => ∏ i, f i (x i)) := by
  choose C hC hfC using hf
  exact ⟨Set.univ.pi C, isCompact_univ_pi hC, (tsupport_piTensor_subset f).trans
    ((Set.pi_mono fun i _ => hfC i).trans (pi_mul_subset C))⟩

/-- The finite tensor product `⊗ᵥ fᵥ` of continuous test functions is a continuous test
function on `∏ᵥ Gᵥ` for the character `∏ᵥ ζᵥ` (Arthur's `ζ_V` on `G_V`). -/
theorem piTensor_mem_continuousTestSubmodule {ζ : ∀ i, Y i →* Circle} {f : ∀ i, H i → ℂ}
    (hf : ∀ i, f i ∈ continuousTestSubmodule (Y i) (ζ i)) :
    (fun x : ∀ i, H i => ∏ i, f i (x i)) ∈
      continuousTestSubmodule (Subgroup.pi Set.univ Y) (piCharacter ζ) :=
  ⟨continuous_finsetProd _ fun i _ => (hf i).1.comp (continuous_apply i),
    IsEquivariant.piTensor fun i => (hf i).2.1,
    HasCompactSupportModulo.piTensor fun i => (hf i).2.2⟩

end PiTensor

section HeckeTensor

variable {G₁ : Type u} [Group G₁] [TopologicalSpace G₁] {G₂ : Type v} [Group G₂]
  [TopologicalSpace G₂] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}

/-- The locally constant unitary character `ω₁ × ω₂` of `Z₁ × Z₂`. -/
def smoothProdCharacter (ω₁ : SmoothUnitaryCharacter Z₁) (ω₂ : SmoothUnitaryCharacter Z₂) :
    SmoothUnitaryCharacter (Z₁.prod Z₂) where
  toMonoidHom := prodCharacter ω₁.toMonoidHom ω₂.toMonoidHom
  locallyConstant := by
    have h₁ : IsLocallyConstant fun z : Z₁.prod Z₂ => ω₁.toMonoidHom ⟨z.val.1, z.2.1⟩ :=
      ω₁.locallyConstant.comp_continuous
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    have h₂ : IsLocallyConstant fun z : Z₁.prod Z₂ => ω₂.toMonoidHom ⟨z.val.2, z.2.2⟩ :=
      ω₂.locallyConstant.comp_continuous
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact IsLocallyConstant.comp₂ h₁ h₂ (· * ·)

@[simp] theorem smoothProdCharacter_toMonoidHom (ω₁ : SmoothUnitaryCharacter Z₁)
    (ω₂ : SmoothUnitaryCharacter Z₂) :
    (smoothProdCharacter ω₁ ω₂).toMonoidHom = prodCharacter ω₁.toMonoidHom ω₂.toMonoidHom :=
  rfl

/-- The inverse `ω⁻¹` of a locally constant unitary character. -/
def smoothInvCharacter (ω : SmoothUnitaryCharacter Z₁) : SmoothUnitaryCharacter Z₁ where
  toMonoidHom := ω.toMonoidHom⁻¹
  locallyConstant := ω.locallyConstant.comp (·⁻¹)

@[simp] theorem smoothInvCharacter_toMonoidHom (ω : SmoothUnitaryCharacter Z₁) :
    (smoothInvCharacter ω).toMonoidHom = ω.toMonoidHom⁻¹ :=
  rfl

omit [TopologicalSpace G₁] in
/-- The image in `G ⧸ Z` of a set contained in `Z C` is contained in the image of `C`. -/
theorem quotientSupport_subset_image {Z : Subgroup G₁} [Z.Normal] {f : G₁ → ℂ} {C : Set G₁}
    (h : support f ⊆ (Z : Set G₁) * C) :
    CentralCharacterTest.quotientSupport Z f ⊆ (QuotientGroup.mk : G₁ → G₁ ⧸ Z) '' C := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, c, hc, rfl⟩ := Set.mem_mul.mp (h hx)
  refine ⟨c, hc, QuotientGroup.eq.mpr ?_⟩
  simpa [mul_assoc] using ‹Z.Normal›.conj_mem z hz c⁻¹

variable [IsTopologicalGroup G₁] [LocallyCompactSpace G₁] [IsTopologicalGroup G₂]
  [LocallyCompactSpace G₂] [Z₁.Normal] [Z₂.Normal]

/-- The tensor product of nonarchimedean Hecke functions is a Hecke function on `G₁ × G₂`
for the character `ω₁ × ω₂`. -/
theorem tensor_mem_centralCharacterTest {ω₁ : SmoothUnitaryCharacter Z₁}
    {ω₂ : SmoothUnitaryCharacter Z₂} (f₁ : CentralCharacterTest Z₁ ω₁)
    (f₂ : CentralCharacterTest Z₂ ω₂) :
    (fun x : G₁ × G₂ => f₁ x.1 * f₂ x.2) ∈
      CentralCharacterTest.submodule (Z₁.prod Z₂) (smoothProdCharacter ω₁ ω₂) := by
  have hl : IsLocallyConstant fun x : G₁ × G₂ => f₁ x.1 * f₂ x.2 :=
    IsLocallyConstant.comp₂ (f₁.locallyConstant.comp_continuous continuous_fst)
      (f₂.locallyConstant.comp_continuous continuous_snd) (· * ·)
  have he : IsEquivariant (Z₁.prod Z₂) (prodCharacter ω₁.toMonoidHom ω₂.toMonoidHom)
      (fun x : G₁ × G₂ => f₁ x.1 * f₂ x.2) :=
    IsEquivariant.tensor (f₁ := fun x => f₁ x) (f₂ := fun x => f₂ x) f₁.equivariant f₂.equivariant
  obtain ⟨C₁, hC₁, hf₁⟩ := CentralCharacterTestSupport.exists_support_subset f₁
  obtain ⟨C₂, hC₂, hf₂⟩ := CentralCharacterTestSupport.exists_support_subset f₂
  refine ⟨hl, ?_, he⟩
  refine ((hC₁.prod hC₂).image QuotientGroup.continuous_mk).of_isClosed_subset
    (CentralCharacterTest.isClopen_quotientSupport_of_equivariant
      (ω := smoothProdCharacter ω₁ ω₂) hl he).isClosed
    (quotientSupport_subset_image ?_)
  rw [support_tensor]
  exact (Set.prod_mono hf₁ hf₂).trans (prod_mul_prod_subset C₁ C₂)

/-- `f₁ ⊗ f₂` as a Hecke function on `G₁ × G₂`. -/
def heckeTensor {ω₁ : SmoothUnitaryCharacter Z₁} {ω₂ : SmoothUnitaryCharacter Z₂}
    (f₁ : CentralCharacterTest Z₁ ω₁) (f₂ : CentralCharacterTest Z₂ ω₂) :
    CentralCharacterTest (Z₁.prod Z₂) (smoothProdCharacter ω₁ ω₂) :=
  ⟨fun x => f₁ x.1 * f₂ x.2, tensor_mem_centralCharacterTest f₁ f₂⟩

@[simp] theorem heckeTensor_apply {ω₁ : SmoothUnitaryCharacter Z₁}
    {ω₂ : SmoothUnitaryCharacter Z₂} (f₁ : CentralCharacterTest Z₁ ω₁)
    (f₂ : CentralCharacterTest Z₂ ω₂) (x : G₁ × G₂) :
    heckeTensor f₁ f₂ x = f₁ x.1 * f₂ x.2 :=
  rfl

omit [IsTopologicalGroup G₁] [LocallyCompactSpace G₁] in
/-- The complex conjugate of a Hecke function for `ω` is a Hecke function for `ω⁻¹`. -/
def heckeConj {ω : SmoothUnitaryCharacter Z₁} (f : CentralCharacterTest Z₁ ω) :
    CentralCharacterTest Z₁ (smoothInvCharacter ω) :=
  ⟨fun x => (starRingEnd ℂ) (f x), f.locallyConstant.comp _, by
    have hs : support (fun x => (starRingEnd ℂ) (f x)) = support (f : G₁ → ℂ) := by
      ext x
      simp
    change IsCompact (QuotientGroup.mk '' support fun x => (starRingEnd ℂ) (f x))
    rw [hs]
    exact f.isCompact_quotientSupport,
    IsEquivariant.conj (f := fun x => f x) f.equivariant⟩

omit [IsTopologicalGroup G₁] [LocallyCompactSpace G₁] in
@[simp] theorem heckeConj_apply {ω : SmoothUnitaryCharacter Z₁}
    (f : CentralCharacterTest Z₁ ω) (x : G₁) :
    heckeConj f x = (starRingEnd ℂ) (f x) :=
  rfl

/-- Arthur's `f₁ ⊗ conj(f₂)` on `G × G` as a Hecke function for `Z × Z` and `ω × ω⁻¹`. -/
def heckeTensorConj {ω : SmoothUnitaryCharacter Z₁} (f₁ f₂ : CentralCharacterTest Z₁ ω) :
    CentralCharacterTest (Z₁.prod Z₁) (smoothProdCharacter ω (smoothInvCharacter ω)) :=
  heckeTensor f₁ (heckeConj f₂)

@[simp] theorem heckeTensorConj_apply {ω : SmoothUnitaryCharacter Z₁}
    (f₁ f₂ : CentralCharacterTest Z₁ ω) (x : G₁ × G₁) :
    heckeTensorConj f₁ f₂ x = f₁ x.1 * (starRingEnd ℂ) (f₂ x.2) :=
  rfl

end HeckeTensor

section SchwartzTensor

variable {G₁ : Type u} [Group G₁] [TopologicalSpace G₁] {G₂ : Type v} [Group G₂]
  [TopologicalSpace G₂]

/-- The product `K₁ × K₂` of compact open subgroups. -/
def compactOpenProd (K₁ : CompactOpenSubgroup G₁) (K₂ : CompactOpenSubgroup G₂) :
    CompactOpenSubgroup (G₁ × G₂) :=
  ⟨K₁.1.prod K₂.1, by
    rw [OpenSubgroup.coe_prod]
    exact K₁.2.prod K₂.2⟩

theorem compactOpenProd_toSubgroup (K₁ : CompactOpenSubgroup G₁)
    (K₂ : CompactOpenSubgroup G₂) :
    (compactOpenProd K₁ K₂).toSubgroup = K₁.toSubgroup.prod K₂.toSubgroup :=
  rfl

omit [TopologicalSpace G₁] [TopologicalSpace G₂] in
theorem isBiInvariant_tensor {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} {f₁ : G₁ → ℂ}
    {f₂ : G₂ → ℂ} (h₁ : IsBiInvariant H₁ f₁) (h₂ : IsBiInvariant H₂ f₂) :
    IsBiInvariant (H₁.prod H₂) (fun x : G₁ × G₂ => f₁ x.1 * f₂ x.2) := by
  intro a ha b hb g
  simp only [Prod.fst_mul, Prod.snd_mul]
  rw [h₁ a.1 ha.1 b.1 hb.1 g.1, h₂ a.2 ha.2 b.2 hb.2 g.2]

/-- The real inequality behind the product weights: for `a, b ≥ 0`,
`(1 + a + b)^r ≤ (1 + a)^{r⁺} (1 + b)^{r⁺}` with `r⁺ = max r 0`. -/
theorem one_add_add_rpow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℝ) :
    (1 + (a + b)) ^ r ≤ (1 + a) ^ max r 0 * (1 + b) ^ max r 0 := by
  rcases le_total r 0 with hr | hr
  · rw [max_eq_right hr, Real.rpow_zero, Real.rpow_zero, mul_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hr
  · rw [max_eq_left hr, ← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by nlinarith) hr

omit [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂] in
/-- The Harish-Chandra weight of `G₁ × G₂` for `Ξ₁ ⊗ Ξ₂` and `σ₁ + σ₂` is bounded by the
product of the weights of the factors. -/
theorem weight_prod_le {Ξ₁ σ₁ : G₁ → ℝ} {Ξ₂ σ₂ : G₂ → ℝ} (hΞ₁ : ∀ g, 0 < Ξ₁ g)
    (hΞ₂ : ∀ g, 0 < Ξ₂ g) (hσ₁ : ∀ g, 0 ≤ σ₁ g) (hσ₂ : ∀ g, 0 ≤ σ₂ g) (r : ℝ)
    (x : G₁ × G₂) :
    weight (fun x : G₁ × G₂ => Ξ₁ x.1 * Ξ₂ x.2) (fun x => σ₁ x.1 + σ₂ x.2) r x ≤
      weight Ξ₁ σ₁ (max r 0) x.1 * weight Ξ₂ σ₂ (max r 0) x.2 := by
  simp only [weight]
  have h₁ : 0 ≤ (Ξ₁ x.1)⁻¹ * (1 + σ₁ x.1) ^ max r 0 :=
    mul_nonneg (inv_nonneg.mpr (hΞ₁ _).le) (Real.rpow_nonneg (by linarith [hσ₁ x.1]) _)
  rw [← ENNReal.ofReal_mul h₁]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (Ξ₁ x.1 * Ξ₂ x.2)⁻¹ = (Ξ₁ x.1)⁻¹ * (Ξ₂ x.2)⁻¹ := mul_inv _ _
  rw [e]
  have hi : 0 ≤ (Ξ₁ x.1)⁻¹ * (Ξ₂ x.2)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr (hΞ₁ _).le) (inv_nonneg.mpr (hΞ₂ _).le)
  calc (Ξ₁ x.1)⁻¹ * (Ξ₂ x.2)⁻¹ * (1 + (σ₁ x.1 + σ₂ x.2)) ^ r
      ≤ (Ξ₁ x.1)⁻¹ * (Ξ₂ x.2)⁻¹ * ((1 + σ₁ x.1) ^ max r 0 * (1 + σ₂ x.2) ^ max r 0) :=
        mul_le_mul_of_nonneg_left (one_add_add_rpow_le (hσ₁ _) (hσ₂ _) r) hi
    _ = (Ξ₁ x.1)⁻¹ * (1 + σ₁ x.1) ^ max r 0 * ((Ξ₂ x.2)⁻¹ * (1 + σ₂ x.2) ^ max r 0) := by
        ring

omit [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂] in
/-- The seminorm estimate `ν_r(f₁ ⊗ f₂) ≤ ν_{r⁺}(f₁) ν_{r⁺}(f₂)` for the product weights. -/
theorem nu_tensor_le {Ξ₁ σ₁ : G₁ → ℝ} {Ξ₂ σ₂ : G₂ → ℝ} (hΞ₁ : ∀ g, 0 < Ξ₁ g)
    (hΞ₂ : ∀ g, 0 < Ξ₂ g) (hσ₁ : ∀ g, 0 ≤ σ₁ g) (hσ₂ : ∀ g, 0 ≤ σ₂ g) (r : ℝ)
    (f₁ : G₁ → ℂ) (f₂ : G₂ → ℂ) :
    nu (fun x : G₁ × G₂ => Ξ₁ x.1 * Ξ₂ x.2) (fun x => σ₁ x.1 + σ₂ x.2) r
        (fun x => f₁ x.1 * f₂ x.2) ≤
      nu Ξ₁ σ₁ (max r 0) f₁ * nu Ξ₂ σ₂ (max r 0) f₂ := by
  refine iSup_le fun x => ?_
  calc ‖f₁ x.1 * f₂ x.2‖ₑ *
        weight (fun x : G₁ × G₂ => Ξ₁ x.1 * Ξ₂ x.2) (fun x => σ₁ x.1 + σ₂ x.2) r x
      ≤ ‖f₁ x.1‖ₑ * ‖f₂ x.2‖ₑ *
          (weight Ξ₁ σ₁ (max r 0) x.1 * weight Ξ₂ σ₂ (max r 0) x.2) := by
        rw [enorm_mul]
        gcongr
        exact weight_prod_le hΞ₁ hΞ₂ hσ₁ hσ₂ r x
    _ = (‖f₁ x.1‖ₑ * weight Ξ₁ σ₁ (max r 0) x.1) *
          (‖f₂ x.2‖ₑ * weight Ξ₂ σ₂ (max r 0) x.2) := by
        ring
    _ ≤ nu Ξ₁ σ₁ (max r 0) f₁ * nu Ξ₂ σ₂ (max r 0) f₂ :=
        mul_le_mul' (HarishChandraSchwartz.enorm_mul_weight_le_nu f₁ x.1)
          (HarishChandraSchwartz.enorm_mul_weight_le_nu f₂ x.2)

omit [TopologicalSpace G₁] [TopologicalSpace G₂] in
/-- `f₁ ⊗ f₂` lies in the level `C_{H₁ × H₂}(G₁ × G₂, ζ₁ × ζ₂)` for the weights `Ξ₁ ⊗ Ξ₂`,
`σ₁ + σ₂`. -/
theorem tensor_mem_levelSubmodule {Ξ₁ σ₁ : G₁ → ℝ} {Ξ₂ σ₂ : G₂ → ℝ} (hΞ₁ : ∀ g, 0 < Ξ₁ g)
    (hΞ₂ : ∀ g, 0 < Ξ₂ g) (hσ₁ : ∀ g, 0 ≤ σ₁ g) (hσ₂ : ∀ g, 0 ≤ σ₂ g)
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂} {ζ₁ : Z₁ →* Circle} {ζ₂ : Z₂ →* Circle}
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} {f₁ : G₁ → ℂ} {f₂ : G₂ → ℂ}
    (h₁ : f₁ ∈ CentralSchwartz.levelSubmodule Ξ₁ σ₁ Z₁ ζ₁ H₁)
    (h₂ : f₂ ∈ CentralSchwartz.levelSubmodule Ξ₂ σ₂ Z₂ ζ₂ H₂) :
    (fun x : G₁ × G₂ => f₁ x.1 * f₂ x.2) ∈
      CentralSchwartz.levelSubmodule (fun x : G₁ × G₂ => Ξ₁ x.1 * Ξ₂ x.2)
        (fun x => σ₁ x.1 + σ₂ x.2) (Z₁.prod Z₂) (prodCharacter ζ₁ ζ₂) (H₁.prod H₂) := by
  rw [CentralSchwartz.mem_levelSubmodule_iff] at h₁ h₂ ⊢
  refine ⟨isBiInvariant_tensor h₁.1 h₂.1, fun r => ?_, h₁.2.2.tensor h₂.2.2⟩
  exact lt_of_le_of_lt (nu_tensor_le hΞ₁ hΞ₂ hσ₁ hσ₂ r f₁ f₂)
    (ENNReal.mul_lt_top (h₁.2.1 _) (h₂.2.1 _))

/-- `f₁ ⊗ f₂` of Harish-Chandra Schwartz functions is a Schwartz function on `G₁ × G₂` for
the weights `Ξ₁ ⊗ Ξ₂`, `σ₁ + σ₂` and the character `ζ₁ × ζ₂`. -/
theorem tensor_mem_centralSchwartz [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
    [Nonempty (CompactOpenSubgroup G₁)] [Nonempty (CompactOpenSubgroup G₂)]
    {Ξ₁ σ₁ : G₁ → ℝ} {Ξ₂ σ₂ : G₂ → ℝ} (hΞ₁ : ∀ g, 0 < Ξ₁ g)
    (hΞ₂ : ∀ g, 0 < Ξ₂ g) (hσ₁ : ∀ g, 0 ≤ σ₁ g) (hσ₂ : ∀ g, 0 ≤ σ₂ g)
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂} {ζ₁ : Z₁ →* Circle} {ζ₂ : Z₂ →* Circle}
    {f₁ : G₁ → ℂ} {f₂ : G₂ → ℂ} (h₁ : f₁ ∈ CentralSchwartz.submodule Ξ₁ σ₁ Z₁ ζ₁)
    (h₂ : f₂ ∈ CentralSchwartz.submodule Ξ₂ σ₂ Z₂ ζ₂) :
    (fun x : G₁ × G₂ => f₁ x.1 * f₂ x.2) ∈
      CentralSchwartz.submodule (fun x : G₁ × G₂ => Ξ₁ x.1 * Ξ₂ x.2)
        (fun x => σ₁ x.1 + σ₂ x.2) (Z₁.prod Z₂) (prodCharacter ζ₁ ζ₂) := by
  obtain ⟨K₁, hK₁⟩ := CentralSchwartz.mem_submodule_iff.mp h₁
  obtain ⟨K₂, hK₂⟩ := CentralSchwartz.mem_submodule_iff.mp h₂
  exact CentralSchwartz.levelSubmodule_le_submodule _ _ _ _ (compactOpenProd K₁ K₂)
    (tensor_mem_levelSubmodule hΞ₁ hΞ₂ hσ₁ hσ₂ hK₁ hK₂)

/-- Arthur's `f₁ ⊗ conj(f₂)` of Schwartz functions on `G × G`, for `Z × Z`, `ζ × ζ⁻¹` and the
weights `Ξ ⊗ Ξ`, `σ + σ`. -/
theorem tensorConj_mem_centralSchwartz [IsTopologicalGroup G₁]
    [Nonempty (CompactOpenSubgroup G₁)] {Ξ σ : G₁ → ℝ} (hΞ : ∀ g, 0 < Ξ g)
    (hσ : ∀ g, 0 ≤ σ g) {Z : Subgroup G₁} {ζ : Z →* Circle} {f₁ f₂ : G₁ → ℂ}
    (h₁ : f₁ ∈ CentralSchwartz.submodule Ξ σ Z ζ) (h₂ : f₂ ∈ CentralSchwartz.submodule Ξ σ Z ζ) :
    (fun x : G₁ × G₁ => f₁ x.1 * (starRingEnd ℂ) (f₂ x.2)) ∈
      CentralSchwartz.submodule (fun x : G₁ × G₁ => Ξ x.1 * Ξ x.2)
        (fun x => σ x.1 + σ x.2) (Z.prod Z) (prodCharacter ζ ζ⁻¹) := by
  refine tensor_mem_centralSchwartz (f₂ := fun x => (starRingEnd ℂ) (f₂ x)) (Z₂ := Z) (ζ₂ := ζ⁻¹)
    hΞ hΞ hσ hσ h₁ ?_
  obtain ⟨K, hK⟩ := CentralSchwartz.mem_submodule_iff.mp h₂
  rw [CentralSchwartz.mem_levelSubmodule_iff] at hK
  refine CentralSchwartz.levelSubmodule_le_submodule _ _ _ _ K ?_
  rw [CentralSchwartz.mem_levelSubmodule_iff]
  refine ⟨fun a ha b hb g => by simp only [hK.1 a ha b hb g], fun r => ?_, hK.2.2.conj⟩
  have e : nu Ξ σ r (fun x => (starRingEnd ℂ) (f₂ x)) = nu Ξ σ r f₂ := by
    have hc (z : ℂ) : ‖(starRingEnd ℂ) z‖ₑ = ‖z‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
    simp only [nu, hc]
  rw [e]
  exact hK.2.1 r

end SchwartzTensor

section Quotient

variable {G : Type u} [Group G] {Z : Subgroup G}

/-- The function induced on `G ⧸ Z` by evaluation at a chosen representative of each coset.
For a `Z`-invariant function (`IsEquivariant Z 1`) it does not depend on the choice
(`onQuotient_mk`). -/
def onQuotient (φ : G → ℂ) (q : G ⧸ Z) : ℂ :=
  φ q.out

theorem IsEquivariant.one_apply {φ : G → ℂ} (hφ : IsEquivariant Z 1 φ) (z : Z) (x : G) :
    φ (z.val * x) = φ x := by
  rw [hφ z x, MonoidHom.one_apply, Circle.coe_one, inv_one, one_mul]

theorem onQuotient_mk [Z.Normal] {φ : G → ℂ} (hφ : IsEquivariant Z 1 φ) (x : G) :
    onQuotient φ (x : G ⧸ Z) = φ x := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Z x
  have e : x * h.val = (x * h.val * x⁻¹) * x := by group
  rw [onQuotient, hh, e]
  exact hφ.one_apply ⟨_, ‹Z.Normal›.conj_mem _ h.2 x⟩ x

/-- `f₁ conj(f₂)` is `Z`-invariant for `ζ⁻¹`-equivariant `f₁`, `f₂`: the integrand of the inner
product on `G ⧸ Z`. -/
theorem IsEquivariant.mul_conj {ζ : Z →* Circle} {f₁ f₂ : G → ℂ} (h₁ : IsEquivariant Z ζ f₁)
    (h₂ : IsEquivariant Z ζ f₂) :
    IsEquivariant Z 1 (fun x => f₁ x * (starRingEnd ℂ) (f₂ x)) := by
  intro z x
  have e₂ := h₂.conj z x
  simp only at e₂ ⊢
  rw [h₁ z x, e₂, MonoidHom.inv_apply, Circle.coe_inv, inv_inv, MonoidHom.one_apply,
    Circle.coe_one, inv_one, one_mul, mul_mul_mul_comm, inv_mul_cancel₀ (Circle.coe_ne_zero _),
    one_mul]

/-- For central `Z`, the convolution integrand `y ↦ f₁(y) f₂(y⁻¹ x)` of `ζ⁻¹`-equivariant
functions is `Z`-invariant. -/
theorem IsEquivariant.convolution_integrand (hZ : Z ≤ Subgroup.center G) {ζ : Z →* Circle}
    {f₁ f₂ : G → ℂ} (h₁ : IsEquivariant Z ζ f₁) (h₂ : IsEquivariant Z ζ f₂) (x : G) :
    IsEquivariant Z 1 (fun y => f₁ y * f₂ (y⁻¹ * x)) := by
  intro z y
  have hc : y⁻¹ * z.val⁻¹ = (z⁻¹).val * y⁻¹ :=
    Subgroup.mem_center_iff.mp (hZ (z⁻¹).2) y⁻¹
  simp only
  rw [mul_inv_rev, hc, mul_assoc, h₁ z y, h₂ z⁻¹ (y⁻¹ * x), map_inv, Circle.coe_inv, inv_inv,
    MonoidHom.one_apply, Circle.coe_one, inv_one, one_mul, mul_mul_mul_comm,
    inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]

/-- For central `Z`, the convolution integrand at `z x` is `ζ(z)⁻¹` times the integrand at
`x`. -/
theorem IsEquivariant.convolution_integrand_mul (hZ : Z ≤ Subgroup.center G) {ζ : Z →* Circle}
    {f₂ : G → ℂ} (h₂ : IsEquivariant Z ζ f₂) (f₁ : G → ℂ) (z : Z) (x y : G) :
    f₁ y * f₂ (y⁻¹ * (z.val * x)) = (ζ z : ℂ)⁻¹ * (f₁ y * f₂ (y⁻¹ * x)) := by
  have hc : y⁻¹ * z.val = z.val * y⁻¹ := Subgroup.mem_center_iff.mp (hZ z.2) y⁻¹
  rw [← mul_assoc, hc, mul_assoc, h₂ z (y⁻¹ * x), mul_left_comm]

variable [MeasurableSpace (G ⧸ Z)]

/-- The convolution `(f₁ * f₂)(x) = ∫_{G/Z} f₁(y) f₂(y⁻¹ x) dy` over a measure `μ` on
`G ⧸ Z`, with `y` running through the chosen coset representatives. -/
def convolution (μ : Measure (G ⧸ Z)) (f₁ f₂ : G → ℂ) (x : G) : ℂ :=
  ∫ q, onQuotient (fun y => f₁ y * f₂ (y⁻¹ * x)) q ∂μ

/-- For central `Z`, the convolution with a `ζ⁻¹`-equivariant function is `ζ⁻¹`-equivariant. -/
theorem IsEquivariant.convolution (hZ : Z ≤ Subgroup.center G) {ζ : Z →* Circle}
    {f₂ : G → ℂ} (h₂ : IsEquivariant Z ζ f₂) (μ : Measure (G ⧸ Z)) (f₁ : G → ℂ) :
    IsEquivariant Z ζ (Ordinary.convolution μ f₁ f₂) := by
  intro z x
  simp only [Ordinary.convolution, onQuotient, h₂.convolution_integrand_mul hZ f₁ z]
  exact integral_const_mul _ _

end Quotient

end Langlands.TraceFormula.Ordinary
