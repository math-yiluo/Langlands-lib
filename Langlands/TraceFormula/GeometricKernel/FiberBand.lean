import Langlands.TraceFormula.GeometricKernel.BandIntegral
import Langlands.TraceFormula.GeometricKernel.FiberInvariance

/-! # Integrability of the weighted relative diagonal at fixed coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
open ArthurParabolicSpaces TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus D.reductive D.i D.maximal
  D.ν D.generic
local notation "j₀" => connectedIndex b
local notation "v₀" => splitHeight D b
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "Y" => Relative b.perm
private local instance : Fintype (Orbit b.perm) := orbitFintype D.reductive D.maximal b
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "μ₀" => fun J => parabolicNormOneQuotientMeasure D.i D.ν (R J) Measure.haar
local notation "W" => fun J => LeviCoordinates.weightedProfile fam₀ (j₀ J) (K := D.K)
local notation "dy" => orbitVolume D b
local notation "dB" => fun J => StandardParabolicFamily.leviCompactMeasure fam₀ (j₀ J) (K := D.K) D.iwasawa
local notation "D₀" => relativeDiagonal D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction

local notation "dr" => fiberMeasure D b
local notation "d₀" => fiberDiagonal D b
local notation "B" => SplitFiber D b
local notation "vB" => bandDiagonal D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction
local notation "qB" => bandOnQuotient D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "a₀" => fun J => StandardParabolicFamily.relativeSplitAdelicPoint fam₀ (j₀ J)
local notation "mG" => fun J => AdelicGroupPoints.map F (StandardParabolicFamily.M fam₀ (j₀ J)) G
  (StandardParabolicFamily.l fam₀ (j₀ J) ≫ StandardParabolicFamily.p fam₀ (j₀ J))
local notation "band" => fixedBand D.reductive D.maximal D.generic D.reflections b

/-- Weighted diagonal with the fixed-height band imposed before disintegration. -/
def fiberBand (J : Index b.perm) (t : V D.torus) (L : ℝ) (ω : A →* Circle) (f : A → ℂ)
    (s : Set A) (q : Y J × B J) : ℂ :=
  W J (vB J t L ω f s) (D.splitEquiv b J (q.1,q.2.1),q.2.2)

local notation "uB" => fiberBand D b

variable {ω : AdelicGroupPoints F G →* Circle} {f : AdelicGroupPoints F G → ℂ}
  {s : Set (AdelicGroupPoints F G)}
  (hb : b.Transports) (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hf : Continuous f) (hc : HasCompactSupport f)
  (hr : ∀ I : Index b.perm, ∀ p ∈ parabolic D.i D.ν (roots b.perm I), ∀ r : lattice D.i D.ν (roots b.perm I),
        p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s)
  (hs : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ∀ p ∈ AdelicGroupPoints.rationalSubgroup F G, a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s)

include hb hω hωΓ hωZ hf hc hr hs in
set_option maxHeartbeats 1400000 in
theorem integrable_fiberBand (J : Index b.perm) (t : V D.torus) (L : ℝ)
    (hint : Integrable (qB J t L ω f s) (μ₀ J)) :
    Integrable (uB J t L ω f s) ((dy J).prod (dr J)) := by
  have hk := parabolic_kernel_invariance D.reductive D.maximal D.generic b hb hω hωΓ hωZ hf hc hr hs
  have hm := continuous_kernel D.reductive D.maximal D.generic b hb hω hωΓ hωZ hf hc hr
  have hlevi := LeviCoordinates.integrable_iff_and_integral_eq fam₀ (j₀ J) (K := D.K) D.iwasawa
    (isDiscrete_parabolicNormOneSubgroup D.i D.ν (R J))
    (parabolicNormOne_eq D.reductive D.maximal D.generic b J)
    (measurable_bandDiagonal D.reductive D.maximal D.generic D.reflections b D.iwasawa
      D.restriction hm J t L) (by
      intro r x
      obtain ⟨a, ha, he⟩ := r.property.2
      change a.val = r.val.val at he
      change vB J t L ω f s (r.val.val * x.val) = _
      rw [← he]
      simp only [bandDiagonal, fixedBand_mul D.reductive D.maximal D.generic D.reflections b
        D.iwasawa D.restriction J ha, relativeDiagonal_mul D.reductive D.maximal D.generic
          D.reflections b D.iwasawa D.restriction hk J t ha])
  obtain ⟨_, _, hcomp⟩ := LeviCoordinates.exists_weightedProfile_comparison fam₀ (j₀ J)
    (K := D.K) D.iwasawa
  have hw := hcomp (vB J t L ω f s) (by
    intro n x
    have he : ((fam₀).iU (j₀ J) ≫ (fam₀).p (j₀ J) : (fam₀).U (j₀ J) ⟶ G) =
        Standard.unipotentHom D.i D.ν (R J) := Standard.unipotentToParabolic_comp D.i D.ν _
    have hn : n.val ∈ unipotent D.i D.ν (R J) := by
      have h := n.property
      generalize n.val = w at h ⊢
      rw [he] at h
      exact h
    have hu := relativeDiagonal_radical_mul D.reductive D.maximal D.generic D.reflections b
      D.iwasawa D.restriction hb hω hωΓ hωZ hf hc hr J ⟨n.val,hn⟩ t x
    have hωN := LeviCoordinates.character_radical fam₀ (j₀ J) D.reductive hω n
    have hht := Idempotence.height_radical_mul D.reductive D.maximal D.generic D.iwasawa
      D.restriction (roots_subset b.perm J) ⟨n.val,hn⟩ x
    simp only [bandDiagonal, hht, hu, hωN, Circle.coe_one, one_mul])
  have hi := hw.1.mp (hlevi.1.mp hint)
  let : IsFiniteMeasure (dB J) := by
    let := ((fam₀).finiteMeasure_radicalLeviFundamentalDomains (j₀ J)).2
    let := compactHaarProbability_isProbabilityMeasure F G D.K D.iwasawa.isCompact
    unfold StandardParabolicFamily.leviCompactMeasure
    infer_instance
  have hp := ((D.measurePreserving_splitEquiv b J).prod (MeasurePreserving.id (dB J))).comp
    ((measurePreserving_prodAssoc (dy J) (D.splitFiberMeasure b J) (dB J)).symm
      MeasurableEquiv.prodAssoc)
  exact hp.integrable_comp_of_integrable hi

set_option maxHeartbeats 800000 in
/-- At any fixed first coordinate one finite band contains the full fiber. -/
theorem exists_fiberBand_eq (J : Index b.perm) (t : V D.torus) (y : Y J) :
    ∃ n : ℕ, ∀ r : B J, uB J t n ω f s (y,r) = d₀ J t ω f s y r := by
  let := orbitFintype D.reductive D.maximal b
  let v := v₀ J (D.splitSection b J y) - t
  let w (o : Orbit b.perm) := |orbitWeight D.reductive D.maximal D.reflections b.perm o
    (fixedLevel D.reductive D.maximal D.generic D.reflections b J v)|
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ o, w o)
  have hv : v ∈ band J n := fun o =>
    (Finset.single_le_sum (f := w) (fun a _ => abs_nonneg _) (Finset.mem_univ o)).trans hn
  refine ⟨n, fun r => ?_⟩
  let u := D.splitEquiv b J (y,r.1)
  let k := r.2.2
  let x := a₀ J u * (mG J r.2.1.val * k.val)
  have hK : ht k.val = 0 := by
    have hk : D.iwasawa.height k.val = 0 := by
      rw [D.iwasawa.height_eq (q := 1) k.property (by rw [map_one, one_mul]), characterLog_one]
    simp only [height, hk, toA0, map_zero, LinearMap.zero_comp]
  have hx : L₀ J (ht x - t) = L₀ J v := by
    unfold x v
    rw [map_sub, D.project_height_split_mul, hK, add_zero, map_sub]
    change D.splitProjection b J u - L₀ J t = D.splitProjection b J (D.splitSection b J y) - L₀ J t
    rw [D.splitProjection_section, show D.splitProjection b J u = y from
      D.splitProjection_equiv b J (y,r.1)]
  have hbnd : ht x - t ∈ band J n := by
    intro o
    rw [fixedLevel_congr D.reductive D.maximal D.generic D.reflections b hx]
    exact hv o
  change ((fam₀).relativeSplitCoordinateDensity (j₀ J) u).toReal • vB J t n ω f s x =
    ((fam₀).relativeSplitCoordinateDensity (j₀ J) u).toReal • D₀ J t ω f s x
  rw [bandDiagonal, ite_eq_left hbnd]

include hb hω hωΓ hωZ hf hc hr hs in
/-- Absolute integrability for all natural widths implies integrability
of the unrestricted weighted relative diagonal at the zero coordinate. -/
theorem integrable_fiberDiagonal_of_bands (J : Index b.perm) (t : V D.torus)
    (hint : ∀ n : ℕ, Integrable (qB J t n ω f s) (μ₀ J)) :
    Integrable (d₀ J t ω f s 0) (dr J) := by
  have hall : ∀ᵐ y ∂(dy J), ∀ n : ℕ, Integrable (fun r => uB J t n ω f s (y,r)) (dr J) :=
    ae_all_iff.mpr fun n => (D.integrable_fiberBand b hb hω hωΓ hωZ hf hc hr hs J t n
      (hint n)).prod_right_ae
  obtain ⟨y,hy⟩ := hall.exists
  obtain ⟨n,hn⟩ := D.exists_fiberBand_eq b (ω := ω) (f := f) (s := s) J t y
  exact (hy n).congr (Filter.Eventually.of_forall fun r => (hn r).trans
    (D.fiberDiagonal_eq_zero_coord b hb J hω hωΓ hωZ hf hc hr t y r))

end Langlands.TraceFormula.Ordinary.Truncation.Data
