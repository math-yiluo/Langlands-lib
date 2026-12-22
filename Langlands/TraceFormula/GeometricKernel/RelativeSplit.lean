import Langlands.TraceFormula.GeometricKernel.RadicalCovariance
import Langlands.TraceFormula.GeometricKernel.RelativeLevi
import Langlands.Global.ArthurTruncationRadicalInvariance
import Langlands.Global.AdelicParabolicQuotientSplitIntegral

/-! # Radical covariance and split integration on an intermediate parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical NNReal

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme Global AdelicGroupPoints

namespace LeviCoordinates

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "N" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J))
local notation "M₁" => normOneSubgroup F (fam.M J)
local notation "X" => fam.relativeSimpleRoots J → ℝ
local notation "Λ₀" => parabolicRationalNormOneSubgroup (fam.p J)

local instance : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
local instance : IsAffineHom (fam.M J).X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

/-- Evaluation in split coroot, norm-one Levi and compact coordinates. -/
def splitProfile (f : A → ℂ) (x : X) (y : M₁ × K) : ℂ :=
  f (fam.relativeSplitPoint J ((fam.relativeSplitCoordinatesEquiv J).symm x) *
    (AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J) y.1.val * y.2.val))

local notation "P" => splitProfile fam J (K := K)
local notation "dY" => fam.leviCompactMeasure J hK

theorem exists_splitComparison {Λ : Subgroup H} (hd : IsDiscrete (Λ : Set H)) (he : Λ = Λ₀) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ f : A → ℂ, Measurable f → (∀ g ∈ rationalImage F (fam.p J), ∀ x, f (g * x) = f x) →
        (∀ (n : N) (x : A), f (n.val * x) = f x) →
        Integrable (fun q : LeftCosetSpace Λ => f q.out.val) (LeftCosetSpace.haarQuotientMeasure Λ hd) →
        (∀ᵐ x ∂(volume : Measure X), Integrable (P f x) dY) ∧
        ∫ q, f q.out.val ∂(LeftCosetSpace.haarQuotientMeasure Λ hd) =
          (c : ℝ) * ∫ x, (fam.relativeSplitCoordinateDensity J x).toReal * ∫ y, P f x y ∂dY := by
  subst Λ
  exact fam.exists_integral_parabolicQuotient_eq_split J hK

end LeviCoordinates

namespace Adelic

open GroupScheme.RealTorusSpace ArthurParabolicSpaces ArthurTruncation TwistedParabolic
  RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  {ω : AdelicGroupPoints F G →* Circle} {f : AdelicGroupPoints F G → ℂ}
  {s : Set (AdelicGroupPoints F G)}

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "B₀" => OrbitCones.dual hG hi hν D b
local notation "g₀" => OrbitCones.shiftGamma hG hi hν D b hK hρ
local notation "p₀" => relativePiece hG hi hν D b hK hρ
local notation "D₀" => relativeDiagonal hG hi hν D b hK hρ
local notation "f₀" => relativeIntegrand hG hi hν D b hK hρ

omit [LocallyOfFiniteType G.X.hom] in
theorem shiftGamma_radical_mul (J : Index b.perm) (n : unipotent i ν (R J)) (t : V T) (x z : A) :
    g₀ J t (n.val * x) z = g₀ J t x z := by
  have he := Idempotence.height_radical_mul hG hi hν hK hρ (roots_subset b.perm J) n
  unfold OrbitCones.shiftGamma
  rw [mul_assoc, he, he]

variable (hb : b.Transports) (hω : Continuous ω)
  (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hf : Continuous f) (hc : HasCompactSupport f)
  (hr : ∀ I : Index b.perm, ∀ p ∈ parabolic i ν (roots b.perm I), ∀ r : lattice i ν (roots b.perm I),
    p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s)

include hb hω hωΓ hωZ hf hc hr in
theorem relativePiece_radical_mul (I J : Index b.perm) (n : unipotent i ν (R J))
    (a : A) (ha : a ∈ parabolic i ν (R J)) (t : V T) (x : A) :
    p₀ I J t ω f s (a * (n.val * x)) = (ω n.val : ℂ) * p₀ I J t ω f s (a * x) := by
  by_cases hIJ : I ⊆ J
  · have hle : R I ⊆ R J := by
      rintro _ ⟨hα,ho⟩
      exact ⟨hα,hIJ ho⟩
    obtain ⟨_,_,_,_,_,hn,_⟩ := kernelStructure F G hG T i hi ν hν θ b hb J
    let u : unipotent i ν (R I) := ⟨a * n.val * a⁻¹,
      Idempotence.unipotentRange_le hG hi hν hle (roots_subset b.perm J) _ (hn a ha _ n.property)⟩
    have he : a * (n.val * x) = u.val * (a * x) := by dsimp [u]; group
    have hw : ω u.val = ω n.val := by
      change ω (a * n.val * a⁻¹) = _
      rw [map_mul, map_mul, map_inv, mul_comm (ω a), mul_inv_cancel_right]
    simp only [relativePiece]
    rw [he, Idempotence.height_radical_mul hG hi hν hK hρ (roots_subset b.perm I) u,
      kernel_radical_mul hG hi hν b hb hω hωΓ hωZ hf hc I (hr I) u u, hw, mul_left_comm]
  · have hz (y : V T) : B₀ y I J = 0 := by
      let := OrbitCones.orbitFintype hG hi b
      exact ConeMatrices.transition_of_not_subset _ _ hIJ
    simp only [relativePiece, hz, Int.cast_zero, zero_mul, mul_zero]

include hb hω hωΓ hωZ hf hc hr in
theorem relativeDiagonal_radical_mul (J : Index b.perm) (n : unipotent i ν (R J))
    (t : V T) (x : A) : D₀ J t ω f s (n.val * x) = (ω n.val : ℂ) * D₀ J t ω f s x := by
  unfold relativeDiagonal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun d => relativePiece_radical_mul hG hi hν D b hK hρ hb hω hωΓ hωZ hf hc hr
    I J n d.out.val.val d.out.property t x

include hb hω hωΓ hωZ hf hc hr in
theorem relativeIntegrand_radical_mul (J : Index b.perm) (n : unipotent i ν (R J))
    (t : V T) (z x : A) : f₀ J t ω f s z (n.val * x) = (ω n.val : ℂ) * f₀ J t ω f s z x := by
  unfold relativeIntegrand
  rw [relativeDiagonal_radical_mul hG hi hν D b hK hρ hb hω hωΓ hωZ hf hc hr,
    shiftGamma_radical_mul hG hi hν D b hK hρ, mul_assoc]

variable [IsAffine G.X.left]
local notation "Λ₀" => fun I => parabolicNormOneSubgroup i ν (R I)
local notation "μ₀" => fun I => parabolicNormOneQuotientMeasure i ν (R I) Measure.haar
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "j₀" => connectedIndex b
local notation "P" => fun J => LeviCoordinates.splitProfile fam₀ (j₀ J) (K := K)
local notation "dY" => fun J => StandardParabolicFamily.leviCompactMeasure fam₀ (j₀ J) (K := K) hK

set_option maxHeartbeats 1200000 in
/-- The split integration constant is uniform in the test, character, class
selection and translation. The inner integral uses the compact probability
measure and a fundamental domain in the norm-one Levi. -/
theorem relativeIntegrand_split (hb : b.Transports) (J : Index b.perm) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (ω : A →* Circle) (f : A → ℂ) (s : Set A),
      Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
      (∀ a ∈ unipotent i ν (R J), ω a = 1) →
      Continuous f → HasCompactSupport f →
      (∀ I : Index b.perm, ∀ p ∈ parabolic i ν (R I), ∀ r : lattice i ν (R I),
        p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s) →
      (∀ a ∈ Γ, ∀ p ∈ Γ, a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s) →
      ∀ (t : V T) (z : A),
      Integrable (fun q : LeftCosetSpace (Λ₀ J) => f₀ J t ω f s z q.out.val) (μ₀ J) →
      (∀ᵐ x ∂(volume : Measure ((fam₀).relativeSimpleRoots (j₀ J) → ℝ)),
        Integrable (P J (f₀ J t ω f s z) x) (dY J)) ∧
      ∫ q, f₀ J t ω f s z q.out.val ∂(μ₀ J) =
        (c : ℝ) * ∫ x, ((fam₀).relativeSplitCoordinateDensity (j₀ J) x).toReal *
          ∫ y, P J (f₀ J t ω f s z) x y ∂(dY J) := by
  obtain ⟨c, hc, hcomp⟩ := LeviCoordinates.exists_splitComparison fam₀ (j₀ J) (K := K) hK
    (isDiscrete_parabolicNormOneSubgroup i ν (R J)) (parabolicNormOne_eq hG hi hν b J)
  refine ⟨c, hc, ?_⟩
  intro ω f s hω hωΓ hωZ hωN hf hcf hr hs t z hint
  have hk := parabolic_kernel_invariance hG hi hν b hb hω hωΓ hωZ hf hcf hr hs
  have hm := continuous_kernel hG hi hν b hb hω hωΓ hωZ hf hcf hr
  refine hcomp (f₀ J t ω f s z) (measurable_relativeIntegrand hG hi hν D b hK hρ hm J t z)
    ?_ ?_ hint
  · intro g hg x
    have hp : g ∈ parabolic i ν (R J) := by
      obtain ⟨p, hp⟩ := hg
      exact ⟨AdelicGroupPoints.rational F _ p, ⟨p, rfl⟩, hp⟩
    have hΓ := (kernelStructure F G hG T i hi ν hν θ b hb J).2.2.2.1 hp
    exact relativeIntegrand_mul hG hi hν D b hK hρ hk J t (a := ⟨g,hΓ⟩) hp z x
  · intro n x
    have he : ((fam₀).iU (j₀ J) ≫ (fam₀).p (j₀ J) : (fam₀).U (j₀ J) ⟶ G) =
        Standard.unipotentHom i ν (R J) := Standard.unipotentToParabolic_comp i ν _
    have hn : n.val ∈ unipotent i ν (R J) := by
      have h := n.property
      generalize n.val = w at h ⊢
      rw [he] at h
      exact h
    have hu := relativeIntegrand_radical_mul hG hi hν D b hK hρ hb hω hωΓ hωZ hf hcf hr
      J ⟨n.val,hn⟩ t z x
    simpa only [hωN n.val hn, Circle.coe_one, one_mul] using hu

end Adelic

end Langlands.TraceFormula.GeometricKernel
