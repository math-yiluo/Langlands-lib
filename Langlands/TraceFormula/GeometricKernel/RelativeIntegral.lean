import Langlands.TraceFormula.TwistedParabolic.ConeMeasurable
import Langlands.TraceFormula.GeometricKernel.RelativeDiagonal
import Langlands.Global.ArthurNormOneParabolicPairing
import Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding
import Langlands.Global.AdelicRegularizedTruncatedInnerProduct

/-! # Unfolding an intermediate geometric diagonal on the norm-one quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RestrictionSplitCentre

namespace Adelic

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

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "P₀" => fun I => parabolicRationalSubgroup F (Standard.parabolicHom i ν (R I))
local notation "g₀" => OrbitCones.shiftGamma hG hi hν D b hK hρ
local notation "k₀" => fun I => kernel i ν hG (R I) θ
local notation "D₀" => relativeDiagonal hG hi hν D b hK hρ

variable {ω : AdelicGroupPoints F G →* Circle} {f : AdelicGroupPoints F G → ℂ}
  {s : Set (AdelicGroupPoints F G)}

/-- The summand on the rational intermediate parabolic quotient. -/
def relativeIntegrand (J : Index b.perm) (t : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
    (z x : A) : ℂ := D₀ J t ω f s x * (g₀ J t x z : ℂ)

local notation "f₀" => relativeIntegrand hG hi hν D b hK hρ

include hi hν in
theorem continuous_kernel (hb : b.Transports)
    (hω : Continuous ω) (hωΓ : ∀ a ∈ Γ, ω a = 1)
    (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hr : ∀ I : Index b.perm, ∀ p ∈ parabolic i ν (R I), ∀ r : lattice i ν (R I),
      p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s)
    (I : Index b.perm) : Continuous (Function.uncurry (k₀ I ω f s)) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨hsm,hconn,hu,hP,hΛ,hn,hl,hθ,hZ,_⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
  have htest : Endoscopy.Truncation.KernelTest 1 (average hG f) :=
    ((centralAverageStatement hG (tsupport f) hc).2.2 f hf (subset_tsupport f)).2.1
  have hd := parabolicDescent (Standard.unipotentHom i ν (R I)) hG hsm hconn hu
    (parabolic i ν (R I)) (adelicPointsIso F θ) ω (average hG f) s hP hΛ hn hl
    (fun p => (hθ p).mpr) (fun p => (hZ p).mpr) hω hωΓ hωZ htest (hr I)
  exact hd.2.2.2.1

theorem measurable_relativeDiagonal
    (hk : ∀ I : Index b.perm, Continuous (Function.uncurry (k₀ I ω f s)))
    (J : Index b.perm) (t : V T) : Measurable (D₀ J t ω f s) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Countable Γ := LeftCosetSpace.countable_of_isDiscrete Γ (isDiscrete_rationalSubgroup F G)
  let := indices hG hi b.perm
  unfold relativeDiagonal
  refine Finset.measurable_sum _ fun I _ => Measurable.tsum fun d => ?_
  have hd : Measurable (fun x => k₀ I ω f s x x) :=
    (hk I).measurable.comp (measurable_id.prodMk measurable_id)
  exact ((OrbitCones.measurable_dual hG hi hν D b hK hρ I J t).mul hd).comp
    (measurable_const.mul measurable_id)

theorem measurable_relativeIntegrand
    (hk : ∀ I : Index b.perm, Continuous (Function.uncurry (k₀ I ω f s)))
    (J : Index b.perm) (t : V T) (z : A) : Measurable (f₀ J t ω f s z) :=
  (measurable_relativeDiagonal hG hi hν D b hK hρ hk J t).mul
    (OrbitCones.measurable_shiftGamma hG hi hν D b hK hρ J t z)

variable
  (hk : ∀ I : Index b.perm, ∀ a ∈ parabolic i ν (roots b.perm I), ∀ x : AdelicGroupPoints F G,
    kernel i ν hG (roots b.perm I) θ ω f s (a * x) (a * x) =
      kernel i ν hG (roots b.perm I) θ ω f s x x)

include hk in
theorem relativeIntegrand_mul (J : Index b.perm) (t : V T) {a : Γ} (ha : a ∈ P₀ J) (z x : A) :
    f₀ J t ω f s z (a.val * x) = f₀ J t ω f s z x := by
  unfold relativeIntegrand
  rw [relativeDiagonal_mul hG hi hν D b hK hρ hk J t ha,
    OrbitCones.shiftGamma_mul hG hi hν D b hK hρ J ha]

variable [IsAffine G.X.left]
local notation "H" => normOneSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "μQ" => normOneRationalQuotientHaarMeasure F G
local notation "Λ₀" => fun I => parabolicNormOneSubgroup i ν (R I)
local notation "μ₀" => fun I => parabolicNormOneQuotientMeasure i ν (R I) Measure.haar

omit [Mono i.hom.hom.left] in
set_option maxHeartbeats 600000 in
/-- Unfold a pointwise periodization with the quotient measures induced by
the same Haar measure on the norm-one group. -/
theorem unfold_parabolicNormOne (J : Index b.perm)
    {u v : A → ℂ} (hu : Measurable u)
    (hinv : ∀ a ∈ parabolic i ν (R J), ∀ x, u (a * x) = u x)
    (hv : ∀ x, v x = ∑' c : Cosets b.perm J, u (c.out.val * x))
    (hint : Integrable (fun x : LeftCosetSpace (Λ₀ J) => u x.out.val) (μ₀ J)) :
    Integrable (fun q : NormOneRationalQuotient F G => v q.out.val) μQ ∧
      ∫ q, v q.out.val ∂μQ = ∫ q, u q.out.val ∂(μ₀ J) := by
  have : Countable Γ := LeftCosetSpace.countable_of_isDiscrete Γ (isDiscrete_rationalSubgroup F G)
  let Δ := parabolic i ν (R J)
  let ρ (c : Cosets b.perm J) : H :=
    ⟨c.out.val, rationalSubgroup_le_normOneSubgroup F G c.out.property⟩
  have hρΓ (c) : ρ c ∈ Γ₁ := (mem_rationalNormOneSubgroup_iff_val _).mpr c.out.property
  have hmem (x : H) (hx : x ∈ Γ₁) : x ∈ Λ₀ J ↔ x.val ∈ Δ := by
    constructor
    · rintro ⟨_, a, ha, he⟩
      change a.val = x.val at he
      rw [← he]
      exact ha
    · intro h
      exact ⟨hx, ⟨x.val, (mem_rationalNormOneSubgroup_iff_val _).mp hx⟩, h, rfl⟩
  have hrep (x : H) (hx : x ∈ Γ₁) : ∃! c, x * (ρ c)⁻¹ ∈ Λ₀ J := by
    refine (existsUnique_congr fun c => hmem _ ((Γ₁).mul_mem hx ((Γ₁).inv_mem (hρΓ c)))).mpr ?_
    exact RankinSelbergGlobal.Unfolding.existsUnique_cosetRep Δ Γ x.val
      ((mem_rationalNormOneSubgroup_iff_val x).mp hx)
  have huΛ (l : Λ₀ J) (x : H) : u (l.val * x).val = u x.val :=
    hinv l.val.val ((hmem _ l.property.1).mp l.property) x.val
  have hvΓ (a : Γ₁) (x : H) : v (a.val * x).val = v x.val := by
    rw [hv, hv x.val]
    exact EisensteinConstantTerm.tsum_out_mul_left (P := Δ) (Gr := Γ) (g := u) hinv
      ((mem_rationalNormOneSubgroup_iff_val _).mp a.property) x.val
  exact EisensteinConstantTerm.unfold_discreteQuotientMeasure (Measure.haar : Measure H)
    (Λ := Λ₀ J) (show Λ₀ J ≤ Γ₁ from inf_le_left) (isDiscrete_parabolicNormOneSubgroup i ν (R J))
    (isDiscrete_rationalNormOneSubgroup F G) ρ hρΓ hrep
    (f := fun x => u x.val) (hu.comp continuous_subtype_val.measurable) huΛ
    (G₀ := fun x => v x.val) hvΓ (fun x => hv x.val) hint

local notation "v₀" => intermediateDiagonal hG hi hν D b hK hρ

/-- Given absolute integrability of the individual relative term, its
periodization is integrable with the same integral. -/
theorem integral_intermediateDiagonal (hcut : CutoffBoundsStatement) (hb : b.Transports)
    (hω : Continuous ω) (hωΓ : ∀ a ∈ Γ, ω a = 1)
    (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hr : ∀ I : Index b.perm, ∀ p ∈ parabolic i ν (R I), ∀ r : lattice i ν (R I),
      p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s)
    (hs : ∀ a ∈ Γ, ∀ p ∈ Γ, a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s)
    (J : Index b.perm) (t : V T) (z : A)
    (hint : Integrable (fun q : LeftCosetSpace (Λ₀ J) => f₀ J t ω f s z q.out.val) (μ₀ J)) :
    Integrable (fun q : NormOneRationalQuotient F G => v₀ J t ω f s z q.out.val) μQ ∧
      ∫ q, v₀ J t ω f s z q.out.val ∂μQ = ∫ q, f₀ J t ω f s z q.out.val ∂(μ₀ J) := by
  have hk' := parabolic_kernel_invariance hG hi hν b hb hω hωΓ hωZ hf hc hr hs
  have hm := continuous_kernel hG hi hν b hb hω hωΓ hωZ hf hc hr
  refine unfold_parabolicNormOne b J (u := f₀ J t ω f s z) (v := v₀ J t ω f s z)
    (measurable_relativeIntegrand hG hi hν D b hK hρ hm J t z) ?_
    (intermediateDiagonal_eq_tsum hG hi hν D b hK hρ hk' hcut J t z) hint
  intro a ha x
  have hP := (kernelStructure F G hG T i hi ν hν θ b hb J).2.2.2.1
  exact relativeIntegrand_mul hG hi hν D b hK hρ hk' J t (a := ⟨a,hP ha⟩) ha z x

end Adelic
end Langlands.TraceFormula.GeometricKernel
