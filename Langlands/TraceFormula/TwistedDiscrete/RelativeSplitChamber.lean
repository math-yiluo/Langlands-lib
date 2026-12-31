import Langlands.TraceFormula.TwistedDiscrete.RelativeTruncationModes
import Langlands.Global.AdelicTwistedPairingConvergence

/-! # Open relative chambers and the split cutoff -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

section Coordinates
variable (fam : StandardParabolicFamily F G) (Q : Langlands.Global.StandardIndex F G fam.i fam.ν)
local notation "B" => fam.relativeSimpleRoots Q
local notation "X" => (B → ℝ)
local notation "R" => fam.relativeSplitRootCoordinates Q

omit [NumberField F] in
theorem relativeSplitRootCoordinates_injective : Function.Injective (R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨C, -, hC⟩ := fam.exists_sum_abs_le_relativeSplitRootCoordinates Q
  have h := hC x
  simp only [hx, Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero] at h
  funext j
  exact abs_nonpos_iff.mp ((Finset.single_le_sum (fun i _ => abs_nonneg (x i))
    (Finset.mem_univ j)).trans h)

/-- Pass between coroot coefficients and simple root values. -/
def relativeRootEquiv : X ≃ₗ[ℝ] X :=
  LinearEquiv.ofBijective (R) ⟨relativeSplitRootCoordinates_injective fam Q,
    LinearMap.injective_iff_surjective.mp (relativeSplitRootCoordinates_injective fam Q)⟩

/-- The lower bounds are in simple root coordinates. -/
def relativeSplitChamber (b : X) : Set X := {x | ∀ j, b j < R x j}

omit [NumberField F] in
theorem relativeSplitChamber.isOpen (b : X) : IsOpen (relativeSplitChamber fam Q b) := by
  simp only [relativeSplitChamber, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
    ((continuous_apply j).comp (R).continuous_of_finiteDimensional)

omit [NumberField F] in
theorem relativeSplitChamber.nonempty (b : X) : (relativeSplitChamber fam Q b).Nonempty := by
  let e := relativeRootEquiv fam Q
  refine ⟨e.symm (fun j => b j + 1), fun j => ?_⟩
  change b j < e (e.symm (fun i => b i + 1)) j
  rw [e.apply_symm_apply]
  exact lt_add_one _

omit [NumberField F] in
theorem relativeSplitChamber.forward (b : X) {v : X} (hv : v ≠ 0) (hp : ∀ j, 0 ≤ R v j) :
    IsForwardDirection (relativeSplitChamber fam Q b) v := by
  refine ⟨hv, fun x hx t ht j => ?_⟩
  change b j < R (x + t • v) j
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact lt_add_of_lt_of_nonneg (hx j) (mul_nonneg ht (hp j))

/-- The cone generators dual to the simple root coordinates. -/
def relativeChamberRay (j : B) : X := (relativeRootEquiv fam Q).symm (Pi.single j 1)

omit [NumberField F] in
theorem relativeChamberRay.coordinates (j : B) :
    R (relativeChamberRay fam Q j) = Pi.single j 1 :=
  (relativeRootEquiv fam Q).apply_symm_apply _

omit [NumberField F] in
theorem relativeChamberRay.forward (b : X) (j : B) :
    IsForwardDirection (relativeSplitChamber fam Q b) (relativeChamberRay fam Q j) := by
  apply relativeSplitChamber.forward
  · intro he
    have h := congrFun (relativeChamberRay.coordinates fam Q j) j
    simp [he] at h
  · intro k
    rw [relativeChamberRay.coordinates, Pi.single_apply]
    split <;> simp

omit [NumberField F] in
theorem relativeChamberRay.sum (x : X) :
    ∑ j, R x j • relativeChamberRay fam Q j = x := by
  apply relativeSplitRootCoordinates_injective fam Q
  rw [map_sum]
  funext j
  simp [map_smul, relativeChamberRay.coordinates, Finset.sum_apply, Pi.single_apply]

end Coordinates

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (S : Finset (characterLattice T))
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Δ" => simpleRelativeRoots i ν
set_option quotPrecheck false in
local notation "J" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "B" => (𝓕).relativeSimpleRoots J
local notation "X" => (B → ℝ)
local notation "pr" => ArthurRelative.levelProjection hG hi ν D (S : Set (characterLattice T))

/-- The projection of the truncation parameter, evaluated by the omitted roots. -/
def relativeChamberBase (Tp : V T) : X := fun j => eval T j.val (pr Tp)

/-- Arthur's positive chamber factor at the split point alone. -/
def relativeSplitCutoff (Tp : V T) (x : X) : ℂ :=
  (ArthurRelative.tau hG hi ν D S Δ
    (height hi hK hρ ((𝓕).relativeSplitAdelicPoint J x) - Tp) : ℂ)

theorem relativeSplitCutoff_eq (hS : S ⊆ simpleFinset ν hG hi) (Tp : V T) (x : X) :
    relativeSplitCutoff hG hi hν D hK hρ S Tp x =
      if x ∈ relativeSplitChamber (𝓕) J (relativeChamberBase hG hi hν D S Tp)
      then 1 else 0 := by
  obtain ⟨t, ht, hlog⟩ := (𝓕).exists_torusPoint_relativeSplitAdelicPoint J x
  have hp : pr ((𝓕).relativeSplitVector J x) = (𝓕).relativeSplitVector J x := by
    rw [levelProjection_eq_family hG hi hν D hS]
    exact (𝓕).levelProjection_relativeSplitVector J x
  have hmem (α : characterLattice T) : α ∈ Δ \ (S : Set (characterLattice T)) ↔
      α ∈ (B) := by
    rw [StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter, mem_simpleFinset,
      finsetIndex_val_eq hG hi hν hS]
    rfl
  let v : V T := (𝓕).relativeSplitVector J x
  have he : (∀ α ∈ Δ \ (S : Set (characterLattice T)),
      0 < eval T α (v - pr Tp)) ↔
      x ∈ relativeSplitChamber (𝓕) J (relativeChamberBase hG hi hν D S Tp) := by
    simp only [map_sub, sub_pos]
    exact ⟨fun h j => h j.val ((hmem _).mpr j.property),
      fun h α hα => h ⟨α, (hmem α).mp hα⟩⟩
  have heval : height hi hK hρ ((𝓕).relativeSplitAdelicPoint J x) = (𝓕).relativeSplitVector J x :=
    (congrArg (height hi hK hρ) ht).trans (height_torus_eq hi hK hρ t.val hlog)
  rw [relativeSplitCutoff, heval, ArthurRelative.tau_eq hG hi D _ subset_rfl, map_sub, hp,
    Int.cast_ite, Int.cast_one, Int.cast_zero]
  exact if_congr he rfl rfl

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
