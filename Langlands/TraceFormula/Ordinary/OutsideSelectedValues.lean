import Langlands.TraceFormula.Ordinary.OutsideClassProducts
import Langlands.TraceFormula.Ordinary.OutsideSelection

/-! # Outside coefficients on independently selected families -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Langlands.GMFamily
open scoped CategoryTheory.MonObj Classical Matrix.Norms.Operator
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Global Langlands.Stabilization.Spectral
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open OutsideEstimate OutsideSplitting Chamber

universe w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {V T : Finset (FinitePlace F)} {U : HeckeSpectrum F G} {p : U.Family V} {q : U.Family T}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L M B : Submodule ℝ E} {R P : Finset E} {k : E → ℝ}

section Orbit
variable {W : Finset a} {D : W → Weight U}
  (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
  (N : LeviRadicals R k D p)

/-- The translating central matrices are unitary on the imaginary axis. -/
def UnitaryTwists : Prop := ∀ (y : a) v, star ((Z v).twist (innerSL ℝ y)).val =
  ((Z v).twist (innerSL ℝ y)).val⁻¹

variable (hz : UnitaryTwists Z)

/-- Outside coefficient on the family of classes translated by `y`. -/
def orbitValue (y : a) : Submodule ℝ E → ℂ :=
  classValue Z hi N (translated Z (innerSL ℝ y) (hz y))

/-- The finite correction on that same translate. -/
def finiteOrbitValue (S : Finset (FinitePlace F)) (h : Disjoint S V) (y : a) :
    Submodule ℝ E → ℂ :=
  finiteClassValue Z hi N h (translated Z (innerSL ℝ y) (hz y))

theorem orbitValue_eq (y : a) : orbitValue Z hi N hz y = values a (determinants Z hi N) y :=
  classValue_translated Z hi N y (hz y)

theorem finiteOrbitValue_eq {S : Finset (FinitePlace F)} (h : Disjoint S V) (y : a) :
    finiteOrbitValue Z hi N hz S h y = values a (finiteDeterminants Z hi N h) y :=
  finiteClassValue_translated Z hi N y (hz y) h

end Orbit

variable [MeasurableSpace E] [BorelSpace E] {D : ↥(P.image (scaledRoot a k)) → Weight U}
  (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a) (hk : ∀ β, 0 < k β)
  (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
  (N : LeviRadicals R k D p) (hz : UnitaryTwists Z)

include hR ha hP hk in
theorem orbitValue_congr (hf : FiniteOrder D p) (hs : StarCompatible D p) (hu : Unitary p)
    (Z' : ∀ v : Outside V, TwistMap D p v) (N' : LeviRadicals R k D p) (hz' : UnitaryTwists Z') :
    orbitValue Z hi N hz = orbitValue Z' hi N' hz' := by
  funext y M
  rw [orbitValue_eq, orbitValue_eq, values, values]
  by_cases hm : M ∈ leviSpaces R a
  · rw [determinants_eq hR ha hP hk hf hs hu Z hi N hm,
      determinants_eq hR ha hP hk hf hs hu Z' hi N' hm]
  · simp [determinants, hm]

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {A : DiscreteComponent.{w} F G} {K : AdelicLevels F G}
  {π : UnitaryClass.{0,0} (normOneSubgroup F G)}
  (hg : ∀ β, ∃ n d, (D β).CoefficientGrowth V n d)
  (hc : ∀ β, HasContinuation (product (D β) p))
  (hs : StarCompatible D p) (hu : HermitianTransform U)

include hR ha hP hk hg hc hs hu in
theorem Selected.estimate (hp : Selected A K π p) (hL : L ∈ leviSpaces R a) :
    AnalyticEstimate (fun x : ↥(a ⊓ Lᗮ) => orbitValue Z hi N hz ⟨x.val, x.property.1⟩ L) :=
  classValue_estimate hR ha hP hk (hp.finiteOrder hg hc) hs (hp.unitary hu) Z hi N hL
    (fun x => hz ⟨x.val, x.property.1⟩)

variable (Z' : ∀ v : Outside T, TwistMap D q v) (N' : LeviRadicals R k D q)
  (hz' : UnitaryTwists Z')

include hR ha hP hk hg hc hs hu in
theorem Selected.split (hp : Selected A K π p) (i : V ⊆ T) (hq : Selected A K π q)
    (hL : L ∈ leviSpaces R a) (y : a) :
    orbitValue Z hi N hz y L = OutsideSplitting.convolution (subsystem R L) a
      (orbitValue Z' hi N' hz' y) (finiteOrbitValue Z hi N hz (T \ V)
        (Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2) y) := by
  have he := hp.restrict_eq i hq
  subst q
  have hf := hp.finiteOrder hg hc
  have hunit := hp.unitary hu
  have hres : UnitaryTwists (restrictTwists Z i) := fun y v => hz y (retained i v)
  rw [orbitValue_congr hR ha hP hk Z' hi N' hz' (hf.restrict i) (hs.restrict i)
    (hunit.restrict i) (restrictTwists Z i) (restrictRadicals N i) hres]
  exact classValue_split hR ha hP hk hf hs hunit Z hi N (innerSL ℝ y) (hz y) hL i

include hR ha hP hk hg hc hs hu in
theorem Selected.estimate_splitting_term (hp : Selected A K π p) (i : V ⊆ T)
    (hq : Selected A K π q) (hL : L ∈ leviSpaces R a)
    (hm : M ∈ leviSpaces (subsystem R L) a) (hb : B ∈ leviSpaces (subsystem R L) a) :
    AnalyticEstimate (fun x : ↥(a ⊓ Lᗮ) => (dCoeff (subsystem R L) a M B : ℂ) *
      orbitValue Z' hi N' hz' ⟨x.val, x.property.1⟩ M *
      finiteOrbitValue Z hi N hz (T \ V)
        (Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2) ⟨x.val, x.property.1⟩ B) := by
  have he := hp.restrict_eq i hq
  subst q
  obtain ⟨-, -, hcenter⟩ := subsystem_geometry hR ha hL
  obtain ⟨hm', hlm⟩ := subsystem_levi hR ha hL hm
  obtain ⟨hb', hlb⟩ := subsystem_levi hR ha hL hb
  have hf := (hp.finiteOrder hg hc).restrict i
  have hunit := hp.unitary hu
  simp only [orbitValue_eq, finiteOrbitValue_eq, values, dCoeff, hcenter]
  refine estimate_summand (inf_le_inf_left _ (Submodule.orthogonal_le hlm))
    (inf_le_inf_left _ (Submodule.orthogonal_le hlb)) (fun _ => ⟨?_, ?_⟩)
  · rw [determinants_eq hR ha hP hk hf (hs.restrict i) (hunit.restrict i) Z' hi N' hm']
    exact distinct_estimate hR ha hP hk hf hm'
  · exact finiteDeterminants_estimate hR ha hP hk hs hunit Z hi N _ hb'

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
