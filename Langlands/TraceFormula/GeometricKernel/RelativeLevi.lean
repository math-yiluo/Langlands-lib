import Langlands.TraceFormula.GeometricKernel.RelativeIntegral
import Langlands.Global.AdelicRelativeTruncationGammaTermCoordinates

/-! # Relative Levi coordinates for geometric integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical NNReal

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme Global Global.AdelicGroupPoints Global.AdelicGroupPoints.ParabolicIwasawaMeasure
  PositiveRealTorus

namespace LeviCoordinates

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "H" => normOneSubgroup F G
local notation "A" => AdelicGroupPoints F G
local notation "N" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J))
local notation "B" => relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)
local notation "M₁" => normOneSubgroup F (fam.M J)
local notation "dn" => AdelicSubgroupPoints.normalizedHaarMeasure F G
  (SubgroupFunctor.range (fam.iU J ≫ fam.p J))
local notation "Λ₀" => parabolicRationalNormOneSubgroup (fam.p J)

local instance : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
local instance : IsAffineHom (fam.M J).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

/-- The relative split Haar measure normalized by the Iwasawa formula for
both the full norm-one group and the principal parabolic quotient. -/
def splitMeasure : Measure B := (fam.relativeCorootIwasawaMeasure J hK).choose

/-- Normalized unipotent and Levi fundamental domains, positive centre with
inverse modulus density and the compact probability measure. -/
def productMeasure : Measure ((N × (B × M₁)) × K) :=
  fam.characteristicShellCoordinateMeasure J hK dn (splitMeasure fam J hK)

theorem splitMeasure_spec :
    (splitMeasure fam J hK).IsHaarMeasure ∧ SigmaFinite (splitMeasure fam J hK) ∧
    ∃ c : ℝ≥0, 0 < c ∧ MeasurePreserving (fam.relativeSplitCoordinatesEquiv J).symm
      (c • (volume : Measure (fam.relativeSimpleRoots J → ℝ))) (splitMeasure fam J hK) ∧
    MeasurePreserving (fam.characteristicShellCoordinates J hK) (productMeasure fam J hK)
      (LeftCosetSpace.haarQuotientMeasure Λ₀ (isDiscrete_parabolicRationalNormOneSubgroup _)) := by
  obtain ⟨hd, hs, c, hc, he, _, hq⟩ := (fam.relativeCorootIwasawaMeasure J hK).choose_spec
  exact ⟨hd, hs, c, hc, he, hq⟩

/-- Multiplication in the order radical, split component, norm-one Levi, compact. -/
def point (x : (N × (B × M₁)) × K) : A := (fam.shellGroupCoordinates J hK x).val

theorem point_eq (x : (N × (B × M₁)) × K) :
    point fam J hK x = x.1.1.val *
      (AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J)
          (positivePointMap F (fam.M J) (fam.A J) (fam.a J) x.1.2.1.val) *
        AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J) x.1.2.2.val) * x.2.val := by
  have : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
    Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication
      (⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩ :
        ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J)) fam.connectedReductive
      (fam.isUnipotentRadical J)
  exact normOneRelativeParabolicGroupCoordinates_val (fam.p J) (fam.iU J) (fam.l J)
    (fam.isUnipotentRadical J) (fam.a J) (fam.isCompatible J).levi.isConnectedReductive
    (fam.isCompatible J).splitComponent hK.isCompact x

/-- Integrability is equivalent in the two systems of coordinates. The equality
of integrals uses the Bochner convention even outside the integrable case. -/
theorem integrable_iff_and_integral_eq {Λ : Subgroup H} (hd : IsDiscrete (Λ : Set H))
    (hΛ : Λ = Λ₀) {f : A → ℂ} (hf : Measurable f)
    (hi : ∀ (r : Λ) (x : H), f (r.val * x).val = f x.val) :
    (Integrable (fun q : LeftCosetSpace Λ => f q.out.val) (LeftCosetSpace.haarQuotientMeasure Λ hd) ↔
      Integrable (f ∘ point fam J hK) (productMeasure fam J hK)) ∧
    ∫ q, f q.out.val ∂(LeftCosetSpace.haarQuotientMeasure Λ hd) =
      ∫ x, f (point fam J hK x) ∂(productMeasure fam J hK) := by
  subst Λ
  obtain ⟨_, _, _, _, _, hq⟩ := splitMeasure_spec fam J hK
  let g (x : H) := f x.val
  let u (q : LeftCosetSpace Λ₀) := g q.out
  have hm : Measurable u := by
    unfold u
    rw [RankinSelbergGlobal.Unfolding.out_eq_lift Λ₀ g hi]
    exact measurable_from_quotient.mpr (hf.comp continuous_subtype_val.measurable)
  have he : u ∘ fam.characteristicShellCoordinates J hK = f ∘ point fam J hK := by
    funext x
    exact LeftCosetSpace.out_mk_of_invariant Λ₀ g (fun r hr => hi ⟨r, hr⟩)
      (fam.shellGroupCoordinates J hK x)
  constructor
  · rw [← he]
    exact (hq.integrable_comp hm.aestronglyMeasurable).symm
  · change (∫ q, u q ∂_) = ∫ x, (f ∘ point fam J hK) x ∂_
    rw [← he, ← hq.map_eq]
    exact integral_map hq.measurable.aemeasurable (by rw [hq.map_eq]; exact hm.aestronglyMeasurable)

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

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "P₀" => fun I => parabolicRationalSubgroup F (Standard.parabolicHom i ν (R I))
variable {ω : AdelicGroupPoints F G →* Circle} {f : AdelicGroupPoints F G → ℂ}
  {s : Set (AdelicGroupPoints F G)}
local notation "f₀" => relativeIntegrand hG hi hν D b hK hρ
variable [IsAffine G.X.left]
local notation "H" => normOneSubgroup F G
local notation "Λ₀" => fun I => parabolicNormOneSubgroup i ν (R I)
local notation "μ₀" => fun I => parabolicNormOneQuotientMeasure i ν (R I) Measure.haar

local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

/-- The standard parabolic of the underlying connected group attached to an
orbit index. -/
abbrev connectedIndex (J : Index b.perm) : Global.StandardIndex F G i ν :=
  ⟨R J, roots_subset b.perm J⟩

local notation "j₀" => connectedIndex b

omit [Mono i.hom.hom.left] in
theorem parabolicNormOne_eq (J : Index b.perm) :
    Λ₀ J = parabolicRationalNormOneSubgroup ((fam₀).p (j₀ J)) := by
  have hle := (fam₀).parabolicRationalNormOneSubgroup_le (j₀ J)
  ext x
  constructor
  · rintro ⟨_, a, ha, he⟩
    change a.val = x.val at he
    change a.val ∈ parabolic i ν (R J) at ha
    rw [he] at ha
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := ha
    exact ⟨rationalNormOne F _ y, ⟨y, rfl⟩, Subtype.ext hy⟩
  · intro hx
    have hx' := hle hx
    refine ⟨hx', ⟨x.val, (mem_rationalNormOneSubgroup_iff_val x).mp hx'⟩, ?_, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx
    exact ⟨AdelicGroupPoints.rational F _ y, ⟨y, rfl⟩, congrArg Subtype.val hy⟩

local notation "X₀" => fun J => LeviCoordinates.point fam₀ (j₀ J) (K := K) hK
local notation "dX₀" => fun J => LeviCoordinates.productMeasure fam₀ (j₀ J) (K := K) hK

set_option maxHeartbeats 800000 in
/-- The relative integrand on the parabolic quotient can be integrated over
radical, split, norm-one Levi and compact coordinates. -/
theorem relativeIntegrand_levi (hb : b.Transports)
    (hω : Continuous ω) (hωΓ : ∀ a ∈ Γ, ω a = 1)
    (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hr : ∀ I : Index b.perm, ∀ p ∈ parabolic i ν (R I), ∀ r : lattice i ν (R I),
      p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s)
    (hs : ∀ a ∈ Γ, ∀ p ∈ Γ, a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s)
    (J : Index b.perm) (t : V T) (z : A) :
    (Integrable (fun q : LeftCosetSpace (Λ₀ J) => f₀ J t ω f s z q.out.val) (μ₀ J) ↔
      Integrable (f₀ J t ω f s z ∘ X₀ J) (dX₀ J)) ∧
    ∫ q, f₀ J t ω f s z q.out.val ∂(μ₀ J) = ∫ x, f₀ J t ω f s z (X₀ J x) ∂(dX₀ J) := by
  have hk := parabolic_kernel_invariance hG hi hν b hb hω hωΓ hωZ hf hc hr hs
  have hm := continuous_kernel hG hi hν b hb hω hωΓ hωZ hf hc hr
  refine LeviCoordinates.integrable_iff_and_integral_eq fam₀ (j₀ J) (K := K) hK
    (isDiscrete_parabolicNormOneSubgroup i ν (R J)) (parabolicNormOne_eq hG hi hν b J)
    (measurable_relativeIntegrand hG hi hν D b hK hρ hm J t z) ?_
  intro r x
  obtain ⟨a, ha, he⟩ := r.property.2
  change a.val = r.val.val at he
  change f₀ J t ω f s z (r.val.val * x.val) = _
  rw [← he]
  exact relativeIntegrand_mul hG hi hν D b hK hρ hk J t (a := a) ha z x.val

end Adelic

end Langlands.TraceFormula.GeometricKernel
