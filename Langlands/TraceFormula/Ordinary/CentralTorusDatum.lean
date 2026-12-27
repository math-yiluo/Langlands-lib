import Langlands.TraceFormula.Ordinary.CentralTorusKernel
import Langlands.TraceFormula.Ordinary.CentralQuotientMeasures

/-! # Central data from the character and measure of a torus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.CentralTorus

open CentralFibre

variable {F : Type} [Field F] [NumberField F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine T.X.left]
    (j : T ⟶ G) [IsClosedImmersion j.hom.hom.left]

local notation "ι₀" => AdelicGroupPoints.map F T G j
local notation "Z₀" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom ι₀)

/-- Adelic identification of the torus with its image. -/
def imageEquiv : AdelicGroupPoints F T ≃ₜ* Z₀ := by
  let h := isClosedEmbedding_map F T G j
  let e := MulEquiv.ofBijective (ι₀).toMonoidHom.rangeRestrict
    ⟨fun _ _ ha => h.injective (congrArg (fun x : Z₀ => x.val) ha), by
      rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩⟩
  refine { e with continuous_toFun := (ι₀).continuous.subtype_mk _, continuous_invFun := ?_ }
  apply h.isEmbedding.continuous_iff.mpr
  have he : (ι₀) ∘ e.invFun = (Subtype.val : Z₀ → AdelicGroupPoints F G) :=
    funext fun x => congrArg Subtype.val (e.apply_symm_apply x)
  rw [he]
  exact continuous_subtype_val

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType T.X.hom]
    (hT : IsTorus T) (hj : IsCentral j)

/-- Restrict the closed embedding to norm-one points, using ambient
heights for the target. -/
def kernelEquiv : normOneSubgroup F T ≃ₜ* kernel Z₀ := by
  let h := isClosedEmbedding_map F T G j
  have hi : Function.Injective (toKernel j) := fun _ _ hxy =>
    Subtype.ext (h.injective (congrArg (fun x : kernel Z₀ => x.val.val) hxy))
  let e := MulEquiv.ofBijective (toKernel j).toMonoidHom ⟨hi, toKernel_surjective j hT hj⟩
  refine { e with continuous_toFun := (toKernel j).continuous, continuous_invFun := ?_ }
  apply continuous_induced_rng.mpr
  apply h.isEmbedding.continuous_iff.mpr
  have he : (ι₀) ∘ (Subtype.val ∘ e.invFun) = (fun x : kernel Z₀ => x.val.val) :=
    funext fun x => congrArg (fun y : kernel Z₀ => y.val.val) (e.apply_symm_apply x)
  rw [he]
  exact continuous_subtype_val.comp continuous_subtype_val

variable (D : TestCompacts F G) (ζ : AdelicGroupPoints F T →* Circle) (hζ : Continuous ζ)
    (dz : Measure (normOneSubgroup F T)) [dz.IsHaarMeasure]

local notation "u" => imageEquiv j
local notation "v" => kernelEquiv j hT hj

private theorem right : (dz.map v).IsMulRightInvariant where
  map_mul_right_eq_self z := by
    have he : (fun x : kernel Z₀ => x * z) = (fun x : kernel Z₀ => z * x) := by
      obtain ⟨a, ha⟩ := z.property
      change ι₀ a = z.val.val at ha
      funext x
      apply Subtype.ext
      apply Subtype.ext
      change x.val.val * z.val.val = z.val.val * x.val.val
      rw [← ha]
      exact (commute_of_mem_center (hj _ a) x.val.val).eq.symm
    rw [he]
    exact map_mul_left_eq_self _ z

/-- Central test data with the given character transported through the
closed embedding and the given intrinsic Haar measure pushed forward. -/
def datum : CentralDatum F G where
  D := D
  Z := Z₀
  closed := (isClosedEmbedding_map F T G j).isClosed_range
  central := by
    rintro _ ⟨a, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun x => (commute_of_mem_center (hj _ a) x).eq.symm
  ζ := ζ.comp (u).symm.toMonoidHom
  continuous := hζ.comp (u).symm.continuous
  dz := dz.map v
  invariant := right j hT hj dz
  finite := inferInstanceAs (IsFiniteMeasureOnCompacts (dz.map v))

local notation "A₀" => datum j hT hj D ζ hζ dz

instance datum_haar : (A₀).dz.IsHaarMeasure :=
  inferInstanceAs (dz.map v).IsHaarMeasure

instance datum_compact : CompactSpace (LeftQuotient (A₀).principal) :=
  compact_principal j hT hj A₀ rfl

theorem datum_character (x : AdelicGroupPoints F T) : (A₀).ζ (u x) = ζ x :=
  congrArg ζ ((u).symm_apply_apply x)

theorem datum_onKernel (x : normOneSubgroup F T) : (A₀).onKernel (v x) = ζ x.val :=
  datum_character j hT hj D ζ hζ dz x.val

theorem datum_measure : MeasurePreserving v dz (A₀).dz :=
  ⟨(v).continuous.measurable, rfl⟩

/-- Compute projection on any nonempty height fibre in the original
torus coordinates, with any point `a` in that fibre. -/
theorem project (g : D.normOne) (x : domain Z₀) (a : AdelicGroupPoints F T)
    (ha : ι₀ a * x.val ∈ normOneSubgroup F G) :
    (A₀).project g x = ∫ z : normOneSubgroup F T,
      g.val (mapNormOne F T G j z * ⟨ι₀ a * x.val, ha⟩) * (ζ (z.val * a) : ℂ) ∂dz := by
  have := right j hT hj dz
  have hp : MeasurePreserving v dz (dz.map v) := datum_measure j hT hj D ζ hζ dz
  refine (project_integral Z₀ (dz.map v) (A₀).ζ g.val x (u a) ha).trans ?_
  rw [← hp.integral_comp (v).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have he := datum_character j hT hj D ζ hζ dz (z.val * a)
  rw [map_mul u] at he
  exact congrArg (fun c : Circle =>
    g.val (mapNormOne F T G j z * ⟨ι₀ a * x.val, ha⟩) * (c : ℂ)) he

/-- Triviality of the torus character on principal points descends to
the subgroup used by the central average. -/
theorem automorphic (ha : ∀ q, ζ (rational F T q) = 1) (z : (A₀).principal) :
    (A₀).onKernel z.val = 1 := by
  obtain ⟨x, hx⟩ := (v).surjective z.val
  have hm : mapNormOne F T G j x ∈ rationalNormOneSubgroup F G := by
    change (v x).val ∈ rationalNormOneSubgroup F G
    rw [hx]
    exact z.property
  rw [← hx, datum_onKernel]
  obtain ⟨q, rfl⟩ := (principal_iff j x).mp hm
  exact ha q

/-- A level from an outside compact open subgroup on which the central
character is unramified. -/
def level (V : Finset (Place F)) (K : Subgroup (awaySubgroup F G V))
    (hc : IsCompact (K : Set (awaySubgroup F G V))) (ho : IsOpen (K : Set (awaySubgroup F G V)))
    (hu : ∀ z : AdelicGroupPoints F T, ι₀ z ∈ K.map (awaySubgroup F G V).subtype → ζ z = 1) :
    (A₀).Level where
  V := V
  K := K
  compact := hc
  isOpen := ho
  unramified := by
    intro a ha
    let z : Z₀ := awayInclusion V Z₀ a
    refine hu ((u).symm z) ⟨a.val, ha, ?_⟩
    exact congrArg Subtype.val ((u).apply_symm_apply z).symm
  split := fun _ hx => ofPlaces_atPlaces_mem_map V j hx

end Langlands.TraceFormula.Ordinary.CentralTorus
