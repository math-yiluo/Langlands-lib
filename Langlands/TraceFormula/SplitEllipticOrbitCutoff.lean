import Langlands.BaseChange.SplitEllipticAuxiliary
import Langlands.TraceFormula.FinitePlaceOrbitIsolation

/-! # Compact open cutoffs for twisted rational classes at split places -/

noncomputable section

namespace Langlands.TraceFormula

open BaseChange JacquetLanglands

universe u v w

section Local

variable (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The split tuples with regular elliptic ordered product form a nonempty open set. -/
theorem splitEllipticProduct_isOpen_nonempty [CharZero F] (r m : ℕ) :
    let P := {x : Fin (m + 1) → GeneralLinear (r + 1) F |
      IsRegularElliptic (List.ofFn x).prod}
    IsOpen P ∧ P.Nonempty := by
  let chart := splitProductFiberChart (G := GeneralLinear (r + 1) F) m
  have hprod : Continuous (fun x : Fin (m + 1) → GeneralLinear (r + 1) F =>
      (List.ofFn x).prod) := chart.symm.continuous.fst
  obtain ⟨γ, hγ, -⟩ := exists_regularElliptic_trace_ne_zero F r
  refine ⟨(isOpen_regularElliptic F (r + 1)).preimage hprod, chart (γ, 1), ?_⟩
  change IsRegularElliptic (chart.symm (chart (γ, 1))).1
  rwa [chart.symm_apply_apply]

end Local

section Algebra

variable {K : Type u} [Field K] {L : Type w} [Field L] [Algebra K L]
  {F : Type v} [Field F] [TopologicalSpace F] {n m : ℕ}

local notation "κ" => splitGLCoordinates F n (m + 1)
local notation "τ" => splitCyclicShift F (m + 1)

/-- Regular ellipticity of a localized split norm implies rational σ-ellipticity. -/
theorem isSigmaElliptic_of_splitNorm (ι : K →+* F) {σ : L ≃ₐ[K] L}
    {t : GeneralLinear n L} {γ : GeneralLinear n K}
    {z : GeneralLinear n (Fin (m + 1) → F)}
    (hγ : IsNormAssociated σ (m + 1) t γ)
    (hz : IsNormAssociated τ (m + 1) z (Matrix.GeneralLinearGroup.map ι γ))
    (hell : IsRegularElliptic (List.ofFn (κ z)).prod) :
    IsSigmaElliptic σ (m + 1) t := by
  obtain ⟨b, hb⟩ := hz
  have hconj := splitAssociatedNorm_coordinate z _ b hb
  have hp : ((List.ofFn (κ z)).prod).val.charpoly = γ.val.charpoly.map ι := by
    rw [← Matrix.charpoly_map]
    change _ = (Matrix.GeneralLinearGroup.map ι γ).val.charpoly
    rw [← hconj, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
      Matrix.charpoly_units_conj']
  obtain ⟨hsep, hirr⟩ := hell
  change ((List.ofFn (κ z)).prod).val.charpoly.Separable at hsep
  rw [hp] at hsep hirr
  exact ⟨γ, hγ, (Polynomial.separable_map ι).mp hsep,
    Polynomial.Monic.irreducible_of_irreducible_map _ _ γ.val.charpoly_monic hirr⟩

end Algebra

section Cutoff

variable {K : Type u} [Field K] {L : Type w} [Field L] [Algebra K L]
  {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n m : ℕ}

local notation "G" => GeneralLinear n F
local notation "E" => GeneralLinear n (Fin (m + 1) → F)
local notation "κ" => splitGLCoordinates F n (m + 1)
local notation "τ" => splitCyclicShift F (m + 1)

/-- A box of compact open sets about the localization of a regular rational
element cuts out its twisted class from a finite list. -/
theorem exists_splitEllipticOrbitCutoff
    {σ : L ≃ₐ[K] L} (hσ : IsCyclicAlgebra σ (m + 1))
    (ι : K →+* F) (s : GeneralLinear n L →* E)
    (hs : ∀ t γ, IsNormAssociated σ (m + 1) t γ →
      IsNormAssociated τ (m + 1) (s t) (Matrix.GeneralLinearGroup.map ι γ))
    (R : Finset (GeneralLinear n L)) {δ : GeneralLinear n L} {γ : GeneralLinear n K}
    (hγ : IsRegularSemisimple γ) (hδ : IsNormAssociated σ (m + 1) δ γ)
    {A : Set (Fin (m + 1) → G)} (hA : IsOpen A) (hδA : κ (s δ) ∈ A) :
    ∃ B : Fin (m + 1) → Set G,
      (∀ i, IsCompact (B i) ∧ IsClopen (B i) ∧ κ (s δ) i ∈ B i) ∧
      Set.pi Set.univ B ⊆ A ∧
      ∀ t ∈ R, (∃ y : E, κ (y⁻¹ * s t * entrywiseAut τ n y) ∈ Set.pi Set.univ B) →
        ∃ y : GeneralLinear n L, y⁻¹ * t * entrywiseAut σ n y = δ := by
  let := LocalFieldTopology.t2Space F
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let i := Matrix.GeneralLinearGroup.map (n := Fin n) ι
  choose a ha using (cyclicNormLemma K L σ (m + 1) n hσ).1
  obtain ⟨U, -, hUo, hγU, -, -, hU⟩ :=
    rationalRegularOrbitCutoff K L F n σ (m + 1) hσ ι ∅ R γ δ a hγ hδ
      (fun t _ => ha t) Set.univ isOpen_univ (Set.mem_univ _)
  obtain ⟨b, hb⟩ := hs δ γ hδ
  let c := κ b 0
  let p : (Fin (m + 1) → G) → G := fun x => (List.ofFn x).prod
  have hc : c⁻¹ * p (κ (s δ)) * c = i γ := splitAssociatedNorm_coordinate _ _ b hb
  let A' := A ∩ (fun x => c⁻¹ * p x * c) ⁻¹' U
  have hp : Continuous p := (@splitProductFiberChart G _ _ _ m).symm.continuous.fst
  have hA'o : IsOpen A' :=
    hA.inter (hUo.isOpen.preimage ((continuous_const.mul hp).mul continuous_const))
  have hδA' : κ (s δ) ∈ A' := by
    refine ⟨hδA, ?_⟩
    change c⁻¹ * p (κ (s δ)) * c ∈ U
    rwa [hc]
  obtain ⟨V, hV, hVA⟩ := isOpen_pi_iff'.mp hA'o (κ (s δ)) hδA'
  choose B hBc hBo hδB hBV using fun j =>
    exists_isCompact_isClopen_subset (hV j).1 (hV j).2
  have hBA : Set.pi Set.univ B ⊆ A' := (Set.pi_mono fun j _ => hBV j).trans hVA
  refine ⟨B, fun j => ⟨hBc j, hBo j, hδB j⟩, hBA.trans Set.inter_subset_left, ?_⟩
  rintro t ht ⟨y, hy⟩
  let z := y⁻¹ * s t * entrywiseAut τ n y
  have hz : c⁻¹ * p (κ z) * c ∈ U := (hBA hy).2
  have hassoc : IsNormAssociated τ (m + 1) z (i (a t)) := by
    simpa only [z, inv_one, one_mul, mul_one] using
      (hs t (a t) (ha t)).twistedConj (isCyclicAlgebra_splitCyclicShift F m).pow_eq_one y 1
  obtain ⟨b', hb'⟩ := hassoc
  let d := κ b' 0
  have hd : d⁻¹ * p (κ z) * d = i (a t) := splitAssociatedNorm_coordinate _ _ b' hb'
  apply hU t ht
  refine ⟨d⁻¹ * c, ?_⟩
  change (d⁻¹ * c)⁻¹ * i (a t) * (d⁻¹ * c) ∈ U
  convert hz using 1
  rw [← hd]
  group

end Cutoff

end Langlands.TraceFormula
