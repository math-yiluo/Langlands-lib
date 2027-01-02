import Langlands.TraceFormula.Ordinary.OutsideSplitAddedPlaces

/-! # Moving finite Euler ratios into the chamber operator for split SL₂ -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Langlands.Global Langlands.CompactIwasawa Langlands.GMFamily
open scoped CategoryTheory.MonObj Classical Topology
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideSplitting OutsideEstimate ChamberSplitting

variable {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K) (k : ℝ) (hk : k ≠ 0)
  {V S : Finset (FinitePlace K)}

local notation "X₀" => (axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)

/-- The product of Tate ratios at just the added finite places. -/
def addedRatio (V S : Finset (FinitePlace K)) (t : ℝ) : ℂ :=
  ∏ v ∈ S \ V, (Hecke.block χ k hk v).ratio t

theorem addedRatio_trans {U : Finset (FinitePlace K)} (i : V ⊆ S) (j : S ⊆ U) (t : ℝ) :
    addedRatio χ k hk V U t = addedRatio χ k hk S U t * addedRatio χ k hk V S t := by
  have hd : Disjoint (U \ S) (S \ V) :=
    Finset.disjoint_left.mpr fun _ hu hs => (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hs).1
  unfold addedRatio
  rw [← Finset.sdiff_union_sdiff_cancel j i, Finset.prod_union hd]

/-- The regular germs of the two choices of the partial L-function at level `S`
agree, and the depleted ratio is nonzero there. -/
theorem ratio_add_places (i : V ⊆ S) {t : ℝ}
    (ht : t ∈ ((Hecke.partialL χ k hk V).deplete (S \ V) (Hecke.block χ k hk)).domain ∩
      (Hecke.partialL χ k hk S).domain) :
    (Hecke.partialL χ k hk V).ratio t = (Hecke.partialL χ k hk S).ratio t * addedRatio χ k hk V S t := by
  have hd := (Hecke.product χ k hk V).deplete (T := S \ V)
    (fun _ hv => (Finset.mem_sdiff.mp hv).2)
  rw [Satake.outside_diff i] at hd
  have he := hd.ratio_eq (Hecke.product χ k hk S) rfl ht
  rw [PartialL.ratio_deplete _ _ _ (fun _ _ => rfl)] at he
  change (Hecke.partialL χ k hk V).ratio t / addedRatio χ k hk V S t = _ at he
  have hn : addedRatio χ k hk V S t ≠ 0 := by
    intro hz
    rw [hz, div_zero] at he
    exact ((Hecke.partialL χ k hk S).analytic_ratio ht.2).2 he.symm
  exact (div_eq_iff hn).mp he

variable (ν : Measure ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)) [ν.IsAddHaarMeasure]

theorem ae_root_domain (G : PartialL) : ∀ᵐ x : ↥X₀ ∂ν, coord axis x.val 2 ∈ G.domain := by
  filter_upwards [ae_regularSet roots axis ⊥ (fun _ => G) ν] with x hx
  exact regular_coordinate upper_chamber bot_le hx 2 (by rw [subsystem_bottom]; simp [chamber, roots])

/-- The factorization holds on a neighborhood in the root coordinate for
almost every unshifted twist. -/
theorem ae_ratio_add_places (i : V ⊆ S) :
    ∀ᵐ x : ↥X₀ ∂ν, ∀ᶠ t in 𝓝 (coord axis x.val 2),
      (Hecke.partialL χ k hk V).ratio t =
        (Hecke.partialL χ k hk S).ratio t * addedRatio χ k hk V S t := by
  let G := (Hecke.partialL χ k hk V).deplete (S \ V) (Hecke.block χ k hk)
  let H := Hecke.partialL χ k hk S
  filter_upwards [ae_root_domain ν G, ae_root_domain ν H] with x hx hy
  exact eventually_of_mem ((G.open_domain.inter H.open_domain).mem_nhds ⟨hx, hy⟩)
    fun _ ht => ratio_add_places χ k hk i ht

/-- Half-shift of the finite Euler products with the ordered radicals of (3.7). -/
def addedFamily (V S : Finset (FinitePlace K)) (x : ℝ) : Family axis :=
  OutsideRatios.family axis chamber
    ⟨fun _ => addedRatio χ⁻¹ (-(1 / 2)) (by norm_num) V S,
      fun _ => addedRatio χ (1 / 2) (by norm_num) V S⟩ x

theorem addedFamily_trans {U : Finset (FinitePlace K)} (i : V ⊆ S) (j : S ⊆ U)
    (x : ℝ) (Q : Finset ℝ) (Λ : StrongDual ℝ axis) :
    addedFamily χ V U x Q Λ = addedFamily χ S U x Q Λ * addedFamily χ V S x Q Λ := by
  simp only [addedFamily, OutsideRatios.family, chamber, rootProduct, Finset.prod_singleton]
  by_cases h : (2 : ℝ) ∈ Q <;>
    simp only [h, ↓reduceIte, half, shift, addedRatio_trans _ _ _ i j, mul_inv_rev] <;> ac_rfl

private theorem shift_mul_eventually {f g h : ℝ → ℂ} {t : ℝ}
    (he : ∀ᶠ u in 𝓝 t, f u = g u * h u) :
    ∀ᶠ y in approach roots axis, shift f t (innerSL ℝ y (restrictedRoot axis 2) / 2) =
      shift g t (innerSL ℝ y (restrictedRoot axis 2) / 2) *
        shift h t (innerSL ℝ y (restrictedRoot axis 2) / 2) := by
  have ht : Tendsto (fun y : axis => t + innerSL ℝ y (restrictedRoot axis 2) / 2)
      (approach roots axis) (𝓝 t) := by
    have hc : Continuous (fun y : axis => t + innerSL ℝ y (restrictedRoot axis 2) / 2) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left (show approach roots axis ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [ht.eventually he] with y hy
  simp only [shift, he.self_of_nhds, hy, mul_inv_rev]
  ac_rfl

theorem ae_normalizing_mul (i : V ⊆ S) :
    ∀ᵐ x : ↥X₀ ∂ν, ∀ᶠ y in approach roots axis, ∀ Q,
      normalizingFamily χ V x.val Q (innerSL ℝ y) =
        normalizingFamily χ S x.val Q (innerSL ℝ y) * addedFamily χ V S x.val Q (innerSL ℝ y) := by
  filter_upwards [ae_ratio_add_places χ⁻¹ (-(1 / 2)) (by norm_num) ν i,
    ae_ratio_add_places χ (1 / 2) (by norm_num) ν i] with x hn hp
  filter_upwards [shift_mul_eventually hn, shift_mul_eventually hp] with y hy hz
  intro Q
  simp only [normalizingFamily_eq, Chamber.halfShift_eq, addedFamily, OutsideRatios.family,
    rootProduct, chamber, Finset.prod_singleton, pairedRatios, lowerL, upperL]
  by_cases h : (2 : ℝ) ∈ Q
  · simpa only [ite_eq_left h, half] using hy
  simpa only [ite_eq_right h, half] using hz

namespace Upper
universe w
variable (F : Type) [Field F] [NumberField F]
  (A : TestCompacts F (ambientGroup F)) (hA : IsMaximalCompact A.K)
  (D : DiscreteComponent.{w} F (group F)) (t : ℝ)
  (hC : HasCocharacterBasis D.data.frame) (hK : IsMaximalCompact D.A.D.K)
  (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]
  (f : A.normOne)

local notation "P₀" => (D.support t)
local notation "vis" => sectionVisibleAt F A hA D t dg f

variable (ν : Measure ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)) [ν.IsAddHaarMeasure]
  {V S : Finset (FinitePlace F)} (T : RadiusOperators F A hA D t)

/-- Attach the omitted finite factors to the operator on each chamber. -/
def transferOperators (V S : Finset (FinitePlace F)) : RadiusOperators F A hA D t :=
  fun p x Q Λ => addedFamily (orbitCharacter D p) V S x.val Q Λ • T p x Q Λ

local notation "T₁" => transferOperators F A hA D t T V S

theorem transferOperators_trans {U : Finset (FinitePlace F)} (i : V ⊆ S) (j : S ⊆ U) :
    transferOperators F A hA D t T V U = transferOperators F A hA D t T₁ S U := by
  funext p x Q Λ
  simp only [transferOperators, addedFamily_trans _ i j, mul_smul]

/-- Trace before taking the chamber limit, without the discrete coefficient. -/
def prelimitTrace (V : Finset (FinitePlace F)) (p : P₀) (x : ↥X₀) (y : axis) : ℂ :=
  operatorTrace ((T p x).mixedSum roots (normalizingFamily (orbitCharacter D p) V x.val)
    (innerSL ℝ y) ∘L (discreteSections F A hA p.val (occurs_main D p.property) x.val).action dg f.val)

local notation "g₀" => prelimitTrace F A hA D t dg f T V
local notation "g₁" => prelimitTrace F A hA D t dg f T₁ S
local notation "z₀" => mixedAtTerm F A hA D t dg f V T
local notation "z₁" => mixedAtTerm F A hA D t dg f S T₁

variable (i : V ⊆ S)
include i

theorem ae_prelimitTrace_transfer (p : P₀) :
    ∀ᵐ x : ↥X₀ ∂ν, g₀ p x =ᶠ[approach roots axis] g₁ p x := by
  filter_upwards [ae_normalizing_mul (orbitCharacter D p) ν i] with x hx
  filter_upwards [hx] with y hy
  have he : (T p x).mixedSum roots (normalizingFamily (orbitCharacter D p) V x.val) (innerSL ℝ y) =
      (T₁ p x).mixedSum roots (normalizingFamily (orbitCharacter D p) S x.val) (innerSL ℝ y) := by
    unfold Operators.mixedSum
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [hy, mul_smul]
    rfl
  unfold prelimitTrace
  rw [he]

theorem ae_mixedAtTerm_transfer (p : P₀) : z₀ p =ᵐ[ν] z₁ p := by
  filter_upwards [ae_prelimitTrace_transfer F A hA D t dg f ν T i p] with x hx
  change D.data.aDisc p.val * limUnder (approach roots axis) (g₀ p x) =
    D.data.aDisc p.val * limUnder (approach roots axis) (g₁ p x)
  rw [limUnder, limUnder, Filter.map_congr hx]

theorem mixedAtPairing_transfer :
    mixedAtPairing F A hA D t dg f ν V T = mixedAtPairing F A hA D t dg f ν S T₁ := by
  exact tsum_congr fun p => integral_congr_ae (ae_mixedAtTerm_transfer F A hA D t dg f ν T i p)

variable (hb : HasAxisRaysAt F A hA D t dg f ν T)
  (hv : ∀ p ∈ sectionVisibleAt F A hA D t dg f, ramified (orbitCharacter D p) ⊆ V)

include hb hv in
/-- Both chamber sums converge to the same trace at almost every twist. -/
theorem ae_transfer_limit (p : P₀) (hp : p ∈ vis) :
    ∀ᵐ x : ↥X₀ ∂ν, ∃ z : ℂ, Tendsto (g₀ p x) (approach roots axis) (𝓝 z) ∧
      Tendsto (g₁ p x) (approach roots axis) (𝓝 z) := by
  obtain ⟨B, hB⟩ := hb p hp
  filter_upwards [ae_normalizing_hasLimits (orbitCharacter D p) (hv p hp)
    (discreteCharacter_unitary p.val (occurs_main D p.property)) ν,
    hB, ae_prelimitTrace_transfer F A hA D t dg f ν T i p] with x hc hx he
  have ht := mixedTrace_limit F A hA p.val (occurs_main D p.property) dg f x.val V (T p x)
    hc (B.family x hx)
  exact ⟨_, ht, ht.congr' he⟩

include hC hK hb hv in
theorem transferred_absolute :
    (∀ p, Integrable (z₁ p) ν) ∧ Summable (fun p => ∫ x, ‖z₁ p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z₁ p x) ν ∧
      (∫ x, ∑' p, z₁ p x ∂ν) = mixedAtPairing F A hA D t dg f ν S T₁ := by
  obtain ⟨ha, hs, ht, he⟩ := mixedAt_absolute F A hA D t hC hK dg f ν V T
    (sectionRays_of_axis F A hA D t dg f ν T hb) hv
  have hz := ae_mixedAtTerm_transfer F A hA D t dg f ν T i
  have hall : ∀ᵐ x : ↥X₀ ∂ν, ∀ p, z₀ p x = z₁ p x := by
    let s := (finite_sectionVisibleAt F A hA D t hC hK dg f).toFinset
    have hs' : ∀ᵐ x : ↥X₀ ∂ν, ∀ p ∈ s, z₀ p x = z₁ p x :=
      (eventually_all_finset s).mpr fun p _ => hz p
    filter_upwards [hs'] with x hx
    intro p
    by_cases hp : p ∈ vis
    · exact hx p (by simpa [s] using hp)
    have h0 : (discreteSections F A hA p.val (occurs_main D p.property) x.val).action dg f.val = 0 :=
      Classical.byContradiction fun hn => hp ⟨x.val, hn⟩
    simp only [mixedAtTerm, mixedTrace, h0, ContinuousLinearMap.comp_zero]
  have eq : (fun x => ∑' p, z₀ p x) =ᵐ[ν] (fun x => ∑' p, z₁ p x) :=
    hall.mono fun _ hx => tsum_congr hx
  refine ⟨fun p => (ha p).congr (hz p), hs.congr (fun p => integral_congr_ae ?_),
    ht.congr eq, ?_⟩
  · filter_upwards [hz p] with x hx
    exact congrArg norm hx
  exact (integral_congr_ae eq).symm.trans (he.trans (mixedAtPairing_transfer F A hA D t dg f ν T i))

end Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
