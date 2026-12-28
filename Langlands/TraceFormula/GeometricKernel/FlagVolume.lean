import Langlands.TraceFormula.GeometricKernel.FlagRegion
import Langlands.Analysis.Local.QuotientInStages

/-! # Covolume of the rational centralizer in the common flag kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "Δ" => Subgroup.subgroupOf (rationalNormOneSubgroup F G) (C)
local notation "W" => flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction

open MeasureTheory.Measure
open scoped ENNReal

local notation "N" => D.flagHeightKernel b hθ hb s
local notation "R" => Subgroup.subgroupOf (Δ) (N)
local notation "j₀" => regularCentralizerInclusion s
local notation "weight" => centralizerFlagWeight D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction
local notation "density" => centralizerFlagDensity D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction

attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Commutativity also holds after restriction to the ambient norm-one group. -/
theorem regularNormOneCentralizer_comm (x y : C) : x * y = y * x := by
  apply Subtype.ext
  apply Subtype.ext
  have he := congrArg Subtype.val (regularCentralizer_comm s (j₀ x) (j₀ y))
  exact he

variable (M : OrbitalMeasures θ (regularPoint s))

set_option maxHeartbeats 1800000 in
/-- Haar choices in the common kernel and on the two successive quotients,
normalized against the orbital centralizer measure and rational counting. -/
structure FlagMeasures where
  kernel : Measure (N)
  right : kernel.IsMulRightInvariant
  finite : IsFiniteMeasureOnCompacts kernel
  heights : Measure (LeftQuotient (N))
  period : Measure (LeftQuotient (R))
  heights_compatible :
    letI := right
    IsCompatible (N) M.centralizer kernel heights
  period_compatible : IsCompatible (R) kernel Measure.count period

local notation "P" => D.FlagMeasures b hθ hb s M

set_option maxHeartbeats 1100000 in
/-- For every set of orbital measures one can normalize the two further
quotient measures compatibly. -/
theorem exists_flagMeasures : Nonempty (P) := by
  have hC : IsClosed (C : Set H) := isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _
  let : LocallyCompactSpace (C) := hC.locallyCompactSpace
  let : PolishSpace (C) := hC.polishSpace
  have hN := D.isClosed_flagHeightKernel b hθ hb s
  let : LocallyCompactSpace (N) := hN.locallyCompactSpace
  let : PolishSpace (N) := hN.polishSpace
  have hΔ : IsDiscrete (Δ : Set (C)) := (isDiscrete_rationalNormOneSubgroup F G).preimage
    continuous_subtype_val.continuousOn Subtype.val_injective
  have hR : IsDiscrete (R : Set (N)) := hΔ.preimage continuous_subtype_val.continuousOn
    Subtype.val_injective
  let : DiscreteTopology (R) := SetLike.isDiscrete_iff_discreteTopology.mp hR
  let : SecondCountableTopology (R) := TopologicalSpace.Subtype.secondCountableTopology (R : Set (N))
  let := M.finiteOnCompacts
  let : M.centralizer.IsMulRightInvariant := M.rightInvariant
  let : M.centralizer.IsMulLeftInvariant := ⟨fun x => by
    have he : (fun y : C => x * y) = fun y => y * x := funext (regularNormOneCentralizer_comm s x)
    rw [he,map_mul_right_eq_self]⟩
  let : M.centralizer.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := M.finiteOnCompacts
      toIsMulLeftInvariant := inferInstance
      toIsOpenPosMeasure := M.openPos }
  let m₀ : Measure (N) := Measure.haar
  let hm₀ : m₀.IsMulRightInvariant := ⟨fun x => by
    have he : (fun y : N => y * x) = fun y => x * y := funext fun y =>
      Subtype.ext (regularNormOneCentralizer_comm s y.val x.val)
    rw [he,map_mul_left_eq_self]⟩
  let : (Measure.count : Measure (R)).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  obtain ⟨ν,hν⟩ := compatibleMeasureExists (N) hN M.centralizer m₀
  obtain ⟨κ,hκ⟩ := compatibleMeasureExists (R) ((R).isClosed_of_isDiscrete hR) m₀ Measure.count
  exact ⟨⟨m₀,hm₀,inferInstance,ν,κ,hν,hκ⟩⟩

variable {D b hθ hb s M} (L : D.FlagMeasures b hθ hb s M)

/-- The covolume of the rational centralizer in the common kernel. -/
def FlagMeasures.covolume : ℝ := (L.period Set.univ).toReal

theorem FlagMeasures.period_fin : L.period Set.univ ≠ ⊤ := by
  let := D.compactSpace_flagHeightKernel b hθ hb s
  let := L.period_compatible.regular
  exact isCompact_univ.measure_lt_top.ne

theorem FlagMeasures.covolume_pos : 0 < L.covolume :=
  ENNReal.toReal_pos (measure_univ_ne_zero.mpr L.period_compatible.nonzero) L.period_fin

variable (ω : AdelicGroupPoints F G →* Circle)

/-- The character times the flag sum evaluated at a height class.
When the character kills the kernel this is independent of the lift. -/
def FlagMeasures.heightDensity (_L : D.FlagMeasures b hθ hb s M)
    (ω : AdelicGroupPoints F G →* Circle) (p : V D.torus) (x : H) (q : LeftQuotient (N)) : ℂ :=
  (ω q.out.val.val : ℂ) * W p (regularPoint s).val (q.out.val * x).val

variable {ω} (hω : Continuous ω) (hN : ∀ a ∈ D.flagHeightKernel b hθ hb s, ω a.val.val = 1)

include hN in
theorem heightDensity_invariant (p : V D.torus) (x : H) (u : N) (c : C) :
    (ω (u.val * c).val.val : ℂ) * W p (regularPoint s).val ((u.val * c).val * x).val =
    (ω c.val.val : ℂ) * W p (regularPoint s).val (c.val * x).val := by
  rw [regularNormOneCentralizer_comm s u.val c,Subgroup.coe_mul (H) (c * u.val).val x,
    D.flagWeight_mul_kernel b hθ hb s u.property c]
  simp only [Subgroup.coe_mul,map_mul,hN _ u.property,mul_one]

include hN hω in
set_option maxHeartbeats 1500000 in
/-- Decompose the centralizer weight over the quotient by all vanishing
shifts. Integrability is equivalent on the two quotients. -/
theorem FlagMeasures.integral_heightDensity (p : V D.torus) (x : H) :
    (Integrable (density p (regularPoint s) ω x) M.rational ↔
      Integrable (L.heightDensity ω p x) L.heights) ∧
    weight p (regularPoint s) ω M x =
      (L.covolume : ℂ) * ∫ q, L.heightDensity ω p x q ∂L.heights := by
  have hC : IsClosed (C : Set H) := isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _
  let : LocallyCompactSpace (C) := hC.locallyCompactSpace
  let : PolishSpace (C) := hC.polishSpace
  have hΔ : IsDiscrete (Δ : Set (C)) := (isDiscrete_rationalNormOneSubgroup F G).preimage
    continuous_subtype_val.continuousOn Subtype.val_injective
  let : DiscreteTopology (Δ) := SetLike.isDiscrete_iff_discreteTopology.mp hΔ
  let := M.finiteOnCompacts
  let := L.right
  let := L.finite
  let f := fun c : C => (ω c.val.val : ℂ) * W p (regularPoint s).val (c.val * x).val
  have hf : Measurable f := by
    have h1 : Continuous (fun c : C => (ω c.val.val : ℂ)) :=
      continuous_subtype_val.comp (hω.comp (continuous_subtype_val.comp continuous_subtype_val))
    have h2 : Continuous (fun c : C => (c.val * x).val) :=
      continuous_subtype_val.comp (continuous_subtype_val.mul_const x)
    exact h1.measurable.mul ((measurable_flagWeight D.reductive D.maximal D.generic D.reflections
      b D.iwasawa D.restriction p (regularPoint s).val).comp h2.measurable)
  have hi : ∀ u : N, ∀ c, f (u.val * c) = f c := heightDensity_invariant hN p x
  have hle := D.rational_le_flagHeightKernel b hθ hb s
  have hd : density p (regularPoint s) ω x = descend (Δ) f (descend_invariant_of_le hle hi) := by
    funext q
    exact congrArg (descend (Δ) f (descend_invariant_of_le hle hi)) (Quotient.out_eq q)
  have he : L.heightDensity ω p x = descend (N) f hi := by
    funext q
    exact congrArg (descend (N) f hi) (Quotient.out_eq q)
  change (_ ↔ _) ∧ (∫ q, density p (regularPoint s) ω x q ∂M.rational) = _
  rw [hd,he]
  exact IsCompatible.integral_descend_stages (D.isClosed_flagHeightKernel b hθ hb s) hle
    M.rational_compatible L.heights_compatible L.period_compatible L.period_fin f hf hi

end Langlands.TraceFormula.Ordinary.Truncation.Data
