import Langlands.TraceFormula.GeometricKernel.WeightedDescent
import Langlands.TraceFormula.GeometricKernel.RegularFlag

/-! # Weighted orbital integral over the norm-one adelic centralizer quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise ENNReal

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "H" => normOneSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "mH" => (Measure.haar : Measure (H))

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [Mono i.hom.hom.left] in
set_option maxHeartbeats 700000 in
/-- The full twisted centralizer on adelic points inherits commutativity
from the regular model, including any disconnected components. -/
theorem regularCentralizer_comm (s : Regular θ)
    (x y : twistedCentralizer (τ) (regularPoint s).val) : x * y = y * x := by
  obtain ⟨m⟩ := s.property
  have : IsCommMonObj m.Z.X := m.commutative
  let U := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (Adeles F)))
  have he (t : twistedCentralizer (τ) (regularPoint s).val) :
      t.val ∈ (SubgroupFunctor.range m.i).carrier U := by
    rw [m.represents.2,mem_endomorphismFixedSubgroup]
    change (t.val ≫ θ.hom.hom.hom ≫ (G.innerIso s.val).hom.hom.hom) = t.val
    rw [← Category.assoc,comp_innerIso_hom,← rational_basePointEquiv]
    have ht : t.val⁻¹ * (regularPoint s).val * (τ) t.val = (regularPoint s).val := t.property
    change (regularPoint s).val * (τ) t.val * (regularPoint s).val⁻¹ = t.val
    rw [mul_assoc] at ht
    rw [inv_mul_eq_iff_eq_mul.mp ht, mul_inv_cancel_right]
  obtain ⟨x',hx⟩ := SubgroupFunctor.mem_range.mp (he x)
  obtain ⟨y',hy⟩ := SubgroupFunctor.mem_range.mp (he y)
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  rw [← hx,← hy]
  exact (Commute.all x' y').map ((yonedaGrp.map m.i).app (Opposite.op U)).hom

omit [IsAffineHom G.X.hom] [Mono i.hom.hom.left] in
/-- Compatible measures exist for every regular point, even without
compactness of its rational centralizer quotient. -/
theorem regularOrbitalMeasures (s : Regular θ) (hG : IsConnectedReductive G) :
    Nonempty (OrbitalMeasures θ (regularPoint s)) := by
  let : (mH).IsMulRightInvariant := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  apply nonempty_twistedGeometricMeasures_of_commutative (isDiscrete_rationalNormOneSubgroup F G)
    (continuous_normOneTwist θ)
  intro x y
  let j (t : twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))) :
      twistedCentralizer (τ) (regularPoint s).val :=
    ⟨t.val.val,(mem_normOneCentralizer θ (regularPoint s) _).mp t.property⟩
  have h := congrArg Subtype.val (regularCentralizer_comm s (j x) (j y))
  exact Subtype.ext (Subtype.ext h)

variable (p : V T) (d : AdelicGroupPoints.rationalSubgroup F G)
    (ω : AdelicGroupPoints F G →* Circle) (f : AdelicGroupPoints F G → ℂ)

local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint d)
local notation "Λ" => rationalStabilizer θ d.val
local notation "Δ" => Subgroup.subgroupOf (Γ₁) (C)
local notation "χ₀" => fun c : C => (ω (Subtype.val (Subtype.val c)) : ℂ)
local notation "W₀" => fun x : H => flagWeight hG hi D b hK hρ p d.val (Subtype.val x)
local notation "v₀" => fun x : H => orbitSummand hG θ ω f d.val (Subtype.val x)

attribute [local instance] leftQuotient_borelSpace
section
attribute [local instance high] leftQuotientMeasurableSpace

/-- The integrated character-weighted flag function on the norm-one group. -/
def centralizerFlagWeight (M : OrbitalMeasures θ d) (x : H) : ℂ :=
  fiberWeight M.rational (χ₀) (W₀) x

/-- The weighted integrand on the quotient by the full norm-one centralizer. -/
def flagOrbitalFunction (M : OrbitalMeasures θ d) : LeftQuotient (C) → ℂ :=
  weightedDescent M.rational (χ₀) (W₀) (v₀)

/-- Weighted orbital term in the compatible norm-one Haar normalization. -/
def flagOrbitalTerm (M : OrbitalMeasures θ d) : ℂ :=
  ∫ q, flagOrbitalFunction hG hi D b hK hρ p d ω f M q ∂M.orbital

omit [IsAffineHom G.X.hom] [Mono i.hom.hom.left] in
private theorem orbitSummand_equivariant (c : C) (x : H) :
    (v₀) (c.val * x) = (χ₀) c * (v₀) x := by
  have hc := (mem_normOneCentralizer θ d c.val).mp c.property
  have ht := twistedConj_left_mul (adelicPointsIso F θ) d.val ⟨c.val.val,hc⟩ x.val
  simp only [orbitSummand,Subgroup.coe_mul,ht,map_mul ω,Circle.coe_mul,mul_assoc]

include hν in
theorem flagOrbitalFunction_mk (M : OrbitalMeasures θ d) (hb : b.Transports)
    (hΓ : ∀ a ∈ Γ, ω a = 1) (x : H) :
    flagOrbitalFunction hG hi D b hK hρ p d ω f M (leftQuotientMap (C) x) =
      centralizerFlagWeight hG hi D b hK hρ p d ω M x * (v₀) x := by
  refine weightedDescent_mk M.rational_compatible (χ := χ₀) (w := W₀) (u := v₀)
    (orbitSummand_equivariant hG d ω f) ?_ x
  intro a y
  exact flagSummand_invariant hG hi hν D b hK hρ hb hΓ p f
    ⟨a.val.val,(rationalStabilizer_subgroupOf θ d _).mp a.property⟩ y
end

include hν in
set_option maxHeartbeats 1200000 in
/-- Pass from the rational stabilizer quotient to the full centralizer
quotient with a varying weight. -/
theorem flagIntegral_eq_orbital (M : OrbitalMeasures θ d) (hb : b.Transports)
    (hω : Continuous ω) (hΓ : ∀ a ∈ Γ, ω a = 1) (hf : Continuous f) (hc : HasCompactSupport f)
    (hint : Integrable (fun q : LeftCosetSpace (Λ) => flagSummand hG hi D b hK hρ p ω f d.val q.out.val)
      (rationalOrbitMeasure θ d.val)) :
    Integrable (flagOrbitalFunction hG hi D b hK hρ p d ω f M) M.orbital ∧
    flagIntegral hG hi D b hK hρ p ω f d.val = flagOrbitalTerm hG hi D b hK hρ p d ω f M := by
  let : (mH).IsMulRightInvariant := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  have hΛ := isDiscrete_rationalStabilizer θ d.val
  let := LeftCosetSpace.discreteQuotientBorelSpace (Λ) hΛ
  have hq := LeftCosetSpace.haarQuotientMeasure_isCompatible (Λ) hΛ
  let := M.rightInvariant
  let := M.finiteOnCompacts
  let : MeasurableSpace (LeftQuotient (C)) := leftQuotientMeasurableSpace (C)
  let : MeasurableSpace (LeftQuotient (Δ)) := leftQuotientMeasurableSpace (Δ)
  exact integral_weightedDescent hΛ (isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _)
    (rationalStabilizer_le θ d) (rationalStabilizer_subgroupOf θ d) hq M.orbital_compatible
    M.rational_compatible (χ₀) (W₀) (v₀)
    ((measurable_flagSummand hG hi hν D b hK hρ p d.val hω hf hc (subset_tsupport f)).comp
      continuous_subtype_val.measurable)
    (orbitSummand_equivariant hG d ω f) (flagSummand_invariant hG hi hν D b hK hρ hb hΓ p f) hint

end Langlands.TraceFormula.GeometricKernel.Adelic
