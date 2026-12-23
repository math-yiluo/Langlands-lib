import Langlands.TraceFormula.GeometricKernel.FixedDiagonal
import Langlands.TraceFormula.GeometricKernel.FiberReduction

/-! # Cancellation of the fixed split multiplier against the inverse density -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical NNReal

namespace Langlands.TraceFormula.GeometricKernel.LeviCoordinates

open GroupScheme Global AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "P" => fam.P J
local notation "M" => fam.M J
set_option quotPrecheck false in
local notation "p₀" => fun x => fam.relativeParabolicSplitPoint J
  ((fam.relativeSplitCoordinatesEquiv J).symm x)
local notation "δ" => fam.relativeSplitCoordinateDensity J

/-- Parabolic modulus of the relative split point in coroot coordinates. -/
def splitMultiplier (x : X) : ℂ := fam.halfModulus J (p₀ x) ^ 2

theorem density_mul_splitMultiplier (x v : X) :
    ((δ (x+v)).toReal : ℂ) * splitMultiplier fam J x = (δ v).toReal := by
  have hp : p₀ (x+v) = p₀ x * p₀ v := by
    simp only [StandardParabolicFamily.relativeParabolicSplitPoint,
      fam.relativeSplitCoordinatesEquiv_symm_add J, Subgroup.coe_mul, map_mul]
  have hm (a b : AdelicGroupPoints F P) :
      fam.halfModulus J (a * b) = fam.halfModulus J a * fam.halfModulus J b :=
    InducedInnerProductIntegrable.parameterPower_mul _ a b
  have hn : fam.halfModulus J (p₀ x) ≠ 0 := parameterPower_ne_zero _ _
  dsimp only at hp hn
  simp only [splitMultiplier, StandardParabolicFamily.relativeSplitCoordinateDensity,
    fam.relativePositiveDensity_toReal J]
  rw [hp, hm, mul_pow, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hn), mul_one]

theorem weightedProfile_add_of_covariant (f : AdelicGroupPoints F G → ℂ) (x : X)
    (h : ∀ g, f (fam.relativeSplitAdelicPoint J x * g) = splitMultiplier fam J x * f g)
    (v : X) (r : normOneSubgroup F M × K) :
    weightedProfile fam J f (x+v,r) = weightedProfile fam J f (v,r) := by
  let g := AdelicGroupPoints.map F M G (fam.l J ≫ fam.p J) r.1.val * r.2.val
  change (δ (x+v)).toReal • f (fam.relativeSplitAdelicPoint J (x+v) * g) =
    (δ v).toReal • f (fam.relativeSplitAdelicPoint J v * g)
  rw [fam.relativeSplitAdelicPoint_add J, mul_assoc, h, Complex.real_smul, Complex.real_smul,
    ← mul_assoc, density_mul_splitMultiplier]

end Langlands.TraceFormula.GeometricKernel.LeviCoordinates

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  ArthurParabolicSpaces TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono
local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "Y" => Relative b.perm
local notation "B" => SplitFiber D b
local notation "dr" => fiberMeasure D b
local notation "d₀" => fiberDiagonal D b
local notation "v₀" => reducedDiagonal D b
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus D.reductive D.i D.maximal
  D.ν D.generic
local notation "j₀" => connectedIndex b
local notation "s₀" => splitSection D b
local notation "D₀" => relativeDiagonal D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction

set_option maxHeartbeats 1000000 in
/-- The weighted relative diagonal is constant in the fixed relative directions. -/
theorem fiberDiagonal_eq_zero_coord (hb : b.Transports) (J : Index b.perm)
    {ω : A →* Circle} {f : A → ℂ} {s : Set A}
    (hω : Continuous ω) (hωΓ : ∀ a ∈ Γ, ω a = 1) (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hr : ∀ I : Index b.perm, ∀ p ∈ parabolic D.i D.ν (R I), ∀ r : lattice D.i D.ν (R I),
        p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s)
    (t : V D.torus) (y : Y J) (r : B J) :
    d₀ J t ω f s y r = d₀ J t ω f s 0 r := by
  have he : D.splitEquiv b J (0,r.1) = r.1.val := by
    change s₀ J 0 + r.1.val = r.1.val
    rw [map_zero, zero_add]
  unfold fiberDiagonal
  rw [he]
  exact LeviCoordinates.weightedProfile_add_of_covariant fam₀ (j₀ J) (D₀ J t ω f s) (s₀ J y)
    (D.relativeDiagonal_fixedShift_mul b hb hω hωΓ hωZ hf hc hr J y t) r.1.val r.2

local notation "Λ₀" => fun J => parabolicNormOneSubgroup D.i D.ν (R J)
local notation "μ₀" => fun J => parabolicNormOneQuotientMeasure D.i D.ν (R J) Measure.haar
local notation "f₀" => relativeIntegrand D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction

/-- Integrability at the zero coordinate suffices for the weighted integral formula
for all translating elements, with a common positive measure constant. -/
theorem relativeIntegral_of_integrable_fiber (hb : b.Transports) (J : Index b.perm) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (ω : A →* Circle) (f : A → ℂ) (s : Set A),
      Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
      Continuous f → HasCompactSupport f →
      (∀ I : Index b.perm, ∀ p ∈ parabolic D.i D.ν (R I), ∀ r : lattice D.i D.ν (R I),
        p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s) →
      (∀ a ∈ Γ, ∀ p ∈ Γ, a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s) →
      ∀ t : V D.torus, Integrable (d₀ J t ω f s 0) (dr J) → ∀ z : A,
      Integrable (fun q : LeftCosetSpace (Λ₀ J) => f₀ J t ω f s z q.out.val) (μ₀ J) ∧
      Integrable (v₀ J t ω f s z) (dr J) ∧
      D.relativeIntegral b ω s f z J t = (c : ℂ) * ∫ r, v₀ J t ω f s z r ∂(dr J) := by
  obtain ⟨c,hc,h⟩ := D.relativeIntegral_reduced b hb J
  refine ⟨c,hc,?_⟩
  intro ω f s hω hωΓ hωZ hf hcf hr hs t
  exact h ω f s hω hωΓ hωZ hf hcf hr hs t
    (D.fiberDiagonal_eq_zero_coord b hb J hω hωΓ hωZ hf hcf hr t)

end Langlands.TraceFormula.Ordinary.Truncation.Data
