import Langlands.TraceFormula.SplitEllipticOrbitCutoff
import Langlands.TraceFormula.LocalTensorRationalDensity
import Langlands.TraceFormula.CyclicFieldGlobalizationStatement

/-! # Weak approximation and elliptic orbit cutoffs in the local tensor groups -/

noncomputable section

namespace Langlands.TraceFormula

open BaseChange Global JacquetLanglands

universe u

variable (K L : Type u) [Field K] [NumberField K] [Field L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)

/-- Entrywise localization of upper rational matrices in the completed tensor. -/
def upperRationalLocalGL (v : FinitePlace K) :
    GeneralLinear n L →* GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)) :=
  Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L (.inr v)).toRingHom

/-- Simultaneously meet prescribed nonempty open sets at three distinct lower places. -/
theorem exists_rationalGL_mem_three_finite_places
    [NumberField L]
    (v₀ v₁ v₂ : FinitePlace K) (h₀₁ : v₀ ≠ v₁) (h₀₂ : v₀ ≠ v₂) (h₁₂ : v₁ ≠ v₂)
    {U₀ : Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v₀)))}
    {U₁ : Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v₁)))}
    {U₂ : Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v₂)))}
    (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (h₂ : IsOpen U₂)
    (hn₀ : U₀.Nonempty) (hn₁ : U₁.Nonempty) (hn₂ : U₂.Nonempty) :
    ∃ δ : GeneralLinear n L, upperRationalLocalGL K L n v₀ δ ∈ U₀ ∧
      upperRationalLocalGL K L n v₁ δ ∈ U₁ ∧ upperRationalLocalGL K L n v₂ δ ∈ U₂ := by
  classical
  let S : Finset (FinitePlace K) := {v₀, v₁, v₂}
  let U (v : FinitePlace K) : Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v))) :=
    if h : v = v₀ then h.symm ▸ U₀
    else if h : v = v₁ then h.symm ▸ U₁
    else if h : v = v₂ then h.symm ▸ U₂
    else Set.univ
  have hU₀ : U v₀ = U₀ := by
    dsimp only [U]
    rw [dite_eq_left rfl]
  have hU₁ : U v₁ = U₁ := by
    dsimp only [U]
    rw [dite_eq_right h₀₁.symm, dite_eq_left rfl]
  have hU₂ : U v₂ = U₂ := by
    dsimp only [U]
    rw [dite_eq_right h₀₂.symm, dite_eq_right h₁₂.symm, dite_eq_left rfl]
  have hU (v : S) : IsOpen (U v.val) ∧ (U v.val).Nonempty := by
    obtain ⟨v, hv⟩ := v
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rw [hU₀]
      exact ⟨h₀, hn₀⟩
    · rw [hU₁]
      exact ⟨h₁, hn₁⟩
    · rw [hU₂]
      exact ⟨h₂, hn₂⟩
  obtain ⟨δ, hδ⟩ := (localTensorRationalDensity K L n S).exists_mem_open
    (isOpen_set_pi Set.finite_univ fun v _ => (hU v).1)
    (Set.univ_pi_nonempty_iff.mpr fun v => (hU v).2)
  have hm (v : FinitePlace K) (hv : v ∈ S) : upperRationalLocalGL K L n v δ ∈ U v :=
    hδ ⟨v, hv⟩ (Set.mem_univ _)
  rw [← hU₀, ← hU₁, ← hU₂]
  exact ⟨δ, hm v₀ (by simp [S]), hm v₁ (by simp [S]), hm v₂ (by simp [S])⟩

variable (v : FinitePlace K) (m : ℕ)

local notation "Fᵥ" => v.adicCompletion K
local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "Gᵥ" => GeneralLinear n Fᵥ
local notation "Gₑ" => GeneralLinear n Eᵥ
local notation "τ" => splitCyclicShift Fᵥ (m + 1)

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : ValuativeRel Fᵥ := (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField Fᵥ :=
  (CompletionPadic.topologicalData v).localField

/-- Ordered matrix coordinates of the split local tensor. -/
def splitFinitePlaceGLCoordinates (c : Eᵥ ≃ₐ[Fᵥ] (Fin (m + 1) → Fᵥ)) :
    Gₑ ≃ₜ* (Fin (m + 1) → Gᵥ) :=
  (localSplitGLHomeomorph K L v m n c).trans (splitGLCoordinates Fᵥ n (m + 1))

local notation "κ[" c "]" => splitFinitePlaceGLCoordinates K L n v m c
local notation "loc" => upperRationalLocalGL K L n v
local notation "θ[" σ "]" => entrywiseAut (localGalois K L σ (Sum.inr v)) n

set_option maxHeartbeats 600000 in
/-- The local Galois automorphism rotates the ordered matrix coordinates. -/
theorem splitFinitePlaceGLCoordinates_twist
    (σ : L ≃ₐ[K] L) (c : Eᵥ ≃ₐ[Fᵥ] (Fin (m + 1) → Fᵥ))
    (hc : ∀ z, c (localGalois K L σ (.inr v) z) = τ (c z)) (g : Gₑ) (j : Fin (m + 1)) :
    κ[c] (θ[σ] g) j = κ[c] g (finRotate (m + 1) j) := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  exact congrFun (hc (g a b)) j

omit [FiniteDimensional K L] in
private theorem splitLocalization_normAssociated
    (σ : L ≃ₐ[K] L) (c : Eᵥ ≃ₐ[Fᵥ] (Fin (m + 1) → Fᵥ))
    (hc : ∀ z, c (localGalois K L σ (.inr v) z) = τ (c z))
    (δ : GeneralLinear n L) (γ : GeneralLinear n K)
    (h : IsNormAssociated σ (m + 1) δ γ) :
    IsNormAssociated τ (m + 1) (localSplitGLEquiv K L v m n c (loc δ))
      (Matrix.GeneralLinearGroup.map (algebraMap K Fᵥ) γ) :=
  localSplitGLEquiv_normAssociated K L v m n σ c hc
    (localize_normAssociated K L σ (m + 1) n (.inr v) δ γ h)

set_option maxHeartbeats 600000 in
/-- Ellipticity of the ordered split product forces rational twisted ellipticity. -/
theorem isSigmaElliptic_of_splitLocalization
    (σ : L ≃ₐ[K] L) (c : Eᵥ ≃ₐ[Fᵥ] (Fin (m + 1) → Fᵥ))
    (hc : ∀ z, c (localGalois K L σ (.inr v) z) = τ (c z)) (hσ : IsCyclicAlgebra σ (m + 1))
    (δ : GeneralLinear n L) (hδ : IsRegularElliptic (List.ofFn (κ[c] (loc δ))).prod) :
    IsSigmaElliptic σ (m + 1) δ := by
  obtain ⟨γ, hγ⟩ := (cyclicNormLemma K L σ (m + 1) n hσ).1 δ
  exact isSigmaElliptic_of_splitNorm (algebraMap K Fᵥ) hγ
    (splitLocalization_normAssociated K L n v m σ c hc δ γ hγ) hδ

set_option maxHeartbeats 700000 in
/-- A compact open coordinate box isolates a rational twisted class when
tested against local twisted conjugates of a finite list. -/
theorem exists_splitLocalizationOrbitCutoff
    (σ : L ≃ₐ[K] L) (c : Eᵥ ≃ₐ[Fᵥ] (Fin (m + 1) → Fᵥ))
    (hc : ∀ z, c (localGalois K L σ (.inr v) z) = τ (c z)) (hσ : IsCyclicAlgebra σ (m + 1))
    (R : Finset (GeneralLinear n L)) {δ : GeneralLinear n L}
    (hδ : IsSigmaRegular σ (m + 1) δ)
    {A : Set (Fin (m + 1) → Gᵥ)} (hA : IsOpen A) (hδA : κ[c] (loc δ) ∈ A) :
    ∃ B : Fin (m + 1) → Set Gᵥ,
      (∀ i, IsCompact (B i) ∧ IsClopen (B i) ∧ κ[c] (loc δ) i ∈ B i) ∧ Set.pi Set.univ B ⊆ A ∧
      ∀ t ∈ R, (∃ y : Gₑ, κ[c] (y⁻¹ * loc t * θ[σ] y) ∈ Set.pi Set.univ B) →
        ∃ y : GeneralLinear n L, y⁻¹ * t * entrywiseAut σ n y = δ := by
  let d := localSplitGLEquiv K L v m n c
  let s := d.toMonoidHom.comp loc
  obtain ⟨γ, hγ, hreg⟩ := hδ
  obtain ⟨B, hB, hBA, hiso⟩ := exists_splitEllipticOrbitCutoff hσ (algebraMap K Fᵥ) s
    (splitLocalization_normAssociated K L n v m σ c hc) R hreg hγ hA hδA
  refine ⟨B, hB, hBA, fun t ht => ?_⟩
  rintro ⟨y, hy⟩
  have he : d (θ[σ] y) = entrywiseAut τ n (d y) := by
    apply Units.ext
    apply Matrix.ext
    intro a b
    exact hc (y a b)
  apply hiso t ht
  refine ⟨d y, ?_⟩
  change splitGLCoordinates Fᵥ n (m + 1) (d (y⁻¹ * loc t * θ[σ] y)) ∈ _ at hy
  simpa only [map_mul, map_inv, he, s, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using hy

end Langlands.TraceFormula
