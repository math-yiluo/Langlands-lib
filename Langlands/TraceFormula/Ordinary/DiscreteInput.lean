import Langlands.TraceFormula.Ordinary.GroupRealization
import Langlands.TraceFormula.Ordinary.CentralComponent
import Langlands.TraceFormula.Ordinary.DiscreteConvergence
import Langlands.TraceFormula.Ordinary.CharacterTransform

/-! # The discrete distribution from geometric data on a global K-group -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.CompactIwasawa

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  RationalTest.torus_affine componentAffineHom componentFintype DiscreteComponent.haar

theorem centralFiniteType (Z : GlobalCentralTorus G) : LocallyOfFiniteType Z.Z.toGrp.X.hom := by
  have := Z.induced.isTorus.isConnectedReductive_of_fieldSplitting.smooth
  infer_instance

theorem centralClosed (Z : GlobalCentralTorus G) (i : G.Index) :
    IsClosedImmersion (Z.embed i).hom.hom.left := Z.closed i

attribute [local instance] centralFiniteType centralClosed

/-- Geometric choices for the height, the infinitesimal radius and the tests
on a connected component. -/
structure DiscreteCoordinates (C : Component F) where
  dim : ℕ
  smooth : SmoothOfRelativeDimension dim C.G.X.hom
  rank : ℕ
  height : RealCharacterDual F C.G ≃L[ℝ] EuclideanSpace ℝ (Fin rank)
  frame : ArchCartanFrame F C.G smooth
  cocharacters : HasCocharacterBasis frame
  tests : TestCompacts F C.G
  maximal : IsMaximalCompact tests.K

/-- A common unitary automorphic character, a Haar measure on the norm-one
torus and the component choices. -/
structure DiscreteInput (Z : GlobalCentralTorus G) where
  ζ : Z.Character
  unitary : ζ.IsUnitary
  dz : Measure (normOneSubgroup F Z.Z.toGrp)
  [haar : dz.IsHaarMeasure]
  coordinates : ∀ i : G.Index, DiscreteCoordinates (G.component i)

namespace DiscreteInput

attribute [instance] haar

variable {Z : GlobalCentralTorus G} (I : DiscreteInput Z)

/-- The circle-valued form of the automorphic character. -/
def phase : AdelicGroupPoints F Z.Z.toGrp →* Circle where
  toFun z := ⟨(I.ζ.character z : ℂ), by
    change (I.ζ.character z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right]
    exact I.unitary z⟩
  map_one' := Subtype.ext (congrArg Units.val (map_one I.ζ.character))
  map_mul' z w := Subtype.ext (congrArg Units.val (map_mul I.ζ.character z w))

theorem continuous_phase : Continuous I.phase :=
  (Units.continuous_val.comp I.ζ.character.continuous).subtype_mk _

theorem phase_principal (q : RationalGroupPoints F Z.Z.toGrp) :
    I.phase (rational F Z.Z.toGrp q) = 1 :=
  Subtype.ext (congrArg Units.val (I.ζ.principal q))

/-- The unprojected family, including the regular proper Levi classes. -/
def data (i : G.Index) : DiscreteData.{0} F (G.component i).G :=
  DiscreteData.ofGroup (G.component i).reductive (I.coordinates i).smooth
    (I.coordinates i).height (I.coordinates i).frame

/-- Use the same torus, character and intrinsic Haar measure for every component. -/
def system : DiscreteSystem.{0} G where
  Z := Z
  ζ := I.ζ
  unitary := I.unitary
  component i := CentralTorus.component (I.data i) (Z.embed i) (Z.central i) Z.induced.isTorus
    (I.coordinates i).tests I.phase I.continuous_phase I.dz I.phase_principal
  image _ := rfl
  character i z _ := congrArg (fun x : Circle => (x : ℂ))
    (CentralTorus.datum_character (Z.embed i) Z.induced.isTorus (Z.central i)
      (I.coordinates i).tests I.phase I.continuous_phase I.dz z)
  normOne i := CentralTorus.normOne_iff (Z.embed i) Z.induced.isTorus (Z.central i)
  rational i z := by
    constructor
    · exact ParabolicIwasawaMeasure.mem_rationalSubgroup_of_map (Z.embed i) z
    · rintro ⟨q, rfl⟩
      exact ⟨_, (map_rational (Z.embed i) q).symm⟩

theorem standard : I.system.IsStandardAtInfinity :=
  fun i => ⟨(I.coordinates i).cocharacters, (I.coordinates i).maximal⟩

theorem fibreFactor (i : G.Index) :
    (I.system.component i).fibreFactor (I.system.component i).data.coordinates = 1 :=
  CentralTorus.component_fibreFactor (I.data i) (Z.embed i) (Z.central i) Z.induced.isTorus
    (I.coordinates i).tests I.phase I.continuous_phase I.dz I.phase_principal

variable (L : I.system.Level) (t : ℝ)

/-- The linear distribution on the central Hecke space. -/
def distribution : L.Tests →ₗ[ℂ] ℂ := discreteAtLinear I.system L t (I.standard.estimated L t)

theorem distribution_apply (f : L.Tests) : I.distribution L t f = discreteAt I.system L t f := rfl

/-- For a fixed test the sum only needs the finitely many nonzero character values.
Each coefficient includes the main term and the regular Weyl contributions. -/
theorem distribution_characters (f : L.Tests) :
    I.distribution L t f =
      ∑ π ∈ (L.characterTransform t (I.standard.finiteProfiles t) f).support,
        ((mainTerm (G.component π.1).reductive).coefficient π.2.val +
          ∑ j : (I.data π.1).Pair, ((I.data π.1).orbitWeight j : ℂ) *
            ((I.data π.1).terms.properTerm j).coefficient π.2.val) *
          L.value (I.system.tag π) f := by
  rw [distribution_apply, L.sum_characterTransform t (I.standard.finiteProfiles t) f]
  refine Finset.sum_congr rfl fun π _ => ?_
  exact congrArg (· * L.value (I.system.tag π) f)
    ((I.data π.1).aDisc_orbitWeight π.2.val)

/-- Regrouping by infinitesimal character and outside spherical label. -/
theorem distribution_labels (f : L.Tests) :
    I.distribution L t f =
      ∑ s ∈ (L.finite_label_values t (I.standard.finiteProfiles t) f).toFinset,
        L.labelValue t s f :=
  L.sum_label_values t (I.standard.finiteProfiles t) f

/-- The integrand on the principal quotient of the common norm-one torus. -/
def integrand (g : I.system.Lifts) (i : G.Index) (q : NormOneRationalQuotient F Z.Z.toGrp) : ℂ :=
  (I.data i).trace t (I.system.component i).dg
    (CentralLift.translate (CentralTorus.kernelEquiv (Z.embed i) Z.induced.isTorus
      (Z.central i) q.out) (g i).val) * (I.ζ.character q.out.val : ℂ)

theorem integrable (g : I.system.Lifts) (i : G.Index) :
    Integrable (I.integrand t g i) (CentralTorus.probability F Z.Z.toGrp) :=
  CentralTorus.component_integrable (I.data i) (Z.embed i) (Z.central i) Z.induced.isTorus
    (I.coordinates i).tests I.phase I.continuous_phase I.dz I.phase_principal t (g i)
    (I.standard.estimatedLift t g i)

variable (f : L.Tests) (g : I.system.Lifts)
  (hl : ∀ i, (I.system.component i).A.project (g i) = ((L.test i).adelic (f i)).val)

include hl in
/-- Every lift of the extended test computes the sum of intrinsic central integrals. -/
theorem distribution_integral : I.distribution L t f =
    ∑ i, ∫ q, I.integrand t g i q ∂CentralTorus.probability F Z.Z.toGrp := by
  rw [distribution_apply, I.standard.lift L t f g hl]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact CentralTorus.component_projected (I.data i) (Z.embed i) (Z.central i) Z.induced.isTorus
    (I.coordinates i).tests I.phase I.continuous_phase I.dz I.phase_principal t (g i)

include hl in
/-- With the split Haar measures there is no conversion factor in the sum of
normalized radius averages. -/
theorem distribution_normalized (b : I.system.Profiles) :
    I.distribution L t f = ∑ i, (I.system.component i).normalizedAverage (L.levels i) L.finite
      (I.system.component i).data.coordinates (b i) t (g i) := by
  rw [distribution_apply, ← I.standard.normalizedLift_eq L t f b g hl]
  unfold DiscreteSystem.Level.normalizedLift
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [I.fibreFactor i]
  simp

end DiscreteInput
end Langlands.TraceFormula.Ordinary
