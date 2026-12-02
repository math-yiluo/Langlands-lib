import Langlands.TraceFormula.DivisionAutomorphicGlobalization
import Langlands.TraceFormula.DivisionLocalCharacterPrescription
import Langlands.TraceFormula.DivisionLocalOccurrenceSupport
import Langlands.JacquetLanglands.TransferInputs.FiniteOrderSupercuspidal
import Langlands.JacquetLanglands.Relation
import Langlands.Representation.Classification.ProductLeviCentralCharacter

/-! # Local factor data for a finite-order division automorphic occurrence -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Classification

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (K A : Type) [Field K] [NumberField K] [DivisionRing A] [Algebra K A]
  [FiniteDimensional K A]

local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis K A)
local notation "V" => Langlands.Global.FinitePlace K
local notation "H" => fun v : V => PlaceGroupPoints K G (Sum.inr v)
local notation "Z" => fun v : V => algebraUnitsScalar K A (placeCompletion K (Sum.inr v))
local notation "L" => FiniteCompletion K

/-- The local data used for occurrence of an independently prescribed factor. -/
structure DivisionOccurrenceFactor (v : V) where
  rep : SmoothRep.{0, 0, 0} ℂ (H v)
  irreducible : rep.representation.IsIrreducible
  admissible : IsAdmissible rep.representation
  scalarCharacter : (L v)ˣ →ₜ* ℂˣ
  finiteOrder : ∃ m : ℕ, 0 < m ∧ scalarCharacter ^ m = 1
  scalarAction : ∀ z : (L v)ˣ, rep.representation (Z v z) = (scalarCharacter z : ℂ) • 1
  compactScalarSupport : ∀ (x : rep) (ℓ : Module.Dual ℂ rep),
    IsSmoothVector rep.representation.dual ℓ →
    ∃ C : Set (H v), IsCompact C ∧
      Function.support (matrixCoefficient rep.representation ℓ x) ⊆ C * (Z v).range

variable [Algebra.IsCentral K A]

/-- A division chart and a finite-order scalar character supply the local occurrence data. -/
def DivisionOccurrenceFactor.of_divisionChart (v : V) {D : Type} [DivisionRing D]
    [Algebra (L v) D] [FiniteDimensional (L v) D] [TopologicalSpace D] [IsModuleTopology (L v) D]
    (e : L v ⊗[K] A ≃ₐ[L v] D) (B : SmoothRep.{0, 0, 0} ℂ Dˣ)
    (hB : B.representation.IsIrreducible) (hBa : IsAdmissible B.representation)
    (ω : (L v)ˣ →ₜ* ℂˣ) (hω : ∃ m : ℕ, 0 < m ∧ ω ^ m = 1)
    (hωB : HasScalarCharacter B.representation (Units.map (algebraMap (L v) D)) ω.toMonoidHom) :
    DivisionOccurrenceFactor K A v := by
  let f := finiteAlgebraLocalChartContinuousEquiv K A v e
  refine ⟨B.pullback f, (isIrreducible_comp_continuousMulEquiv_iff _ f).2 hB,
    isAdmissible_comp_continuousMulEquiv _ f hBa, ω, hω, ?_, ?_⟩
  · intro z
    apply LinearMap.ext
    intro x
    change B.representation (f (Z v z)) x = (ω z : ℂ) • x
    rw [finiteAlgebraLocalChartContinuousEquiv_scalar]
    exact hωB z x
  · obtain ⟨C, hC, hcover⟩ := exists_compact_scalarCover_of_division_chart K A v e
    exact fun _ _ _ => ⟨C, hC, Set.subset_univ _ |>.trans hcover⟩

/-- The scalar character of the prescribed irreducible smooth division representation is
continuous, so a finite-order character given as a monoid homomorphism suffices. -/
def DivisionOccurrenceFactor.of_finiteOrderDivisionChart (v : V) {D : Type} [DivisionRing D]
    [Algebra (L v) D] [FiniteDimensional (L v) D] [TopologicalSpace D] [IsModuleTopology (L v) D]
    (e : L v ⊗[K] A ≃ₐ[L v] D) (B : SmoothRep.{0, 0, 0} ℂ Dˣ)
    (hB : B.representation.IsIrreducible) (hBa : IsAdmissible B.representation)
    (ω : (L v)ˣ →* ℂˣ) (hω : ∃ m : ℕ, 0 < m ∧ ω ^ m = 1)
    (hωB : HasScalarCharacter B.representation (Units.map (algebraMap (L v) D)) ω) :
    DivisionOccurrenceFactor K A v := by
  let : ValuativeRel (L v) := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField (L v) := FiniteCompletion.isNonarchimedeanLocalField v
  let : IsTopologicalRing D := IsModuleTopology.isTopologicalRing (L v) D
  let : IsTopologicalGroup Dˣ := JacquetLanglands.units_isTopologicalGroup (L v) D
  let := hB
  let : Nontrivial B := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) B.representation.asModule
  have hker : IsOpen (ω.ker : Set (L v)ˣ) := hωB.isOpen_ker
    ((IsModuleTopology.continuous_of_linearMap (Algebra.linearMap (L v) D)).units_map _) B.isSmooth
  have hcont : Continuous ω := by
    apply continuous_of_continuousAt_one ω
    apply (continuousAt_const (y := (1 : ℂˣ))).congr
    filter_upwards [hker.mem_nhds (ω.ker.one_mem)] with a ha
    exact (MonoidHom.mem_ker.mp ha).symm
  let ωc : (L v)ˣ →ₜ* ℂˣ := ⟨ω, hcont⟩
  have hωc : ∃ m : ℕ, 0 < m ∧ ωc ^ m = 1 := by
    obtain ⟨m, hm, hpow⟩ := hω
    refine ⟨m, hm, ContinuousMonoidHom.ext fun a => ?_⟩
    simp only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun]
    change ω a ^ m = 1
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using
      congrArg (fun χ : (L v)ˣ →* ℂˣ => χ a) hpow
  exact DivisionOccurrenceFactor.of_divisionChart K A v e B hB hBa ωc hωc hωB

/-- A split supercuspidal with a finite-order scalar character supplies the local occurrence
data through the chosen algebra chart. -/
def DivisionOccurrenceFactor.of_splitSupercuspidal (v : V) (d : ℕ)
    (e : L v ⊗[K] A ≃ₐ[L v] Matrix (Fin (d + 1)) (Fin (d + 1)) (L v))
    (B : SmoothRep.{0, 0, 0} ℂ (GeneralLinear (d + 1) (L v)))
    (hB : B.representation.IsIrreducible) (hBs : GeneralLinear.IsSupercuspidal B.representation)
    (ω : (L v)ˣ →ₜ* ℂˣ) (hω : ∃ m : ℕ, 0 < m ∧ ω ^ m = 1)
    (hωB : ∀ z : (L v)ˣ, B.representation (GeneralLinear.scalar z) = (ω z : ℂ) • 1) :
    DivisionOccurrenceFactor K A v := by
  let f := splitLocalChartContinuousEquiv K A v d e
  refine ⟨B.pullback f, (isIrreducible_comp_continuousMulEquiv_iff _ f).2 hB,
    isAdmissible_comp_continuousMulEquiv _ f hBs.1, ω, hω, ?_, ?_⟩
  · intro z
    change B.representation (f (Z v z)) = _
    rw [splitLocalChartContinuousEquiv_scalar]
    exact hωB z
  · intro x ℓ hℓ
    exact exists_compact_scalarSupport_of_split_supercuspidal K A v d e
      B.representation hB hBs x ℓ hℓ

/-- The trivial division representation supplies the second ramified factor. -/
def DivisionOccurrenceFactor.trivial (v : V) {D : Type} [DivisionRing D]
    [Algebra (L v) D] [FiniteDimensional (L v) D] [TopologicalSpace D] [IsModuleTopology (L v) D]
    (e : L v ⊗[K] A ≃ₐ[L v] D) : DivisionOccurrenceFactor K A v := by
  let B : SmoothRep.{0, 0, 0} ℂ Dˣ :=
    SmoothRep.of (Representation.trivial ℂ Dˣ ℂ) (fun _ => ⟨⊤, fun _ => rfl⟩)
  have hB : B.representation.IsIrreducible :=
    JacquetLanglands.isIrreducible_trivial Dˣ
  have hBa : IsAdmissible B.representation := by
    change IsAdmissible (Representation.trivial ℂ Dˣ ℂ)
    exact JacquetLanglands.isAdmissible_of_finiteDimensional B.isSmooth
  refine DivisionOccurrenceFactor.of_divisionChart K A v e B hB hBa 1
    ⟨1, Nat.one_pos, ContinuousMonoidHom.ext fun _ => ?_⟩ ?_
  · simp only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun, one_pow]
  · intro _ x
    change x = (1 : ℂ) • x
    rw [one_smul]

omit [Algebra.IsCentral K A] in
/-- The auxiliary split factor can be chosen supercuspidal with finite-order scalar character. -/
theorem exists_splitSupercuspidalOccurrenceFactor (v : V) (d : ℕ)
    (e : L v ⊗[K] A ≃ₐ[L v] Matrix (Fin (d + 1)) (Fin (d + 1)) (L v)) :
    ∃ (B : SmoothRep.{0, 0, 0} ℂ (GeneralLinear (d + 1) (L v)))
      (P : DivisionOccurrenceFactor K A v),
      B.representation.IsIrreducible ∧ GeneralLinear.IsSupercuspidal B.representation ∧
      P.rep = B.pullback (splitLocalChartContinuousEquiv K A v d e) := by
  let : ValuativeRel (L v) := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField (L v) := FiniteCompletion.isNonarchimedeanLocalField v
  obtain ⟨B, ω, m, hB, hBs, hm, hω, hωB⟩ :=
    JacquetLanglands.exists_finiteOrder_supercuspidal (L v) (Nat.succ_pos d)
  exact ⟨B, DivisionOccurrenceFactor.of_splitSupercuspidal K A v d e B hB hBs ω ⟨m, hm, hω⟩ hωB,
    hB, hBs, rfl⟩

omit [Algebra.IsCentral K A] in
/-- Three prescribed factors form a family over the finite set of their distinct places. -/
theorem exists_divisionOccurrenceFactors_threePlaces [DecidableEq V] (v w r : V)
    (hvw : v ≠ w) (hvr : v ≠ r) (hwr : w ≠ r)
    (Pv : DivisionOccurrenceFactor K A v) (Pw : DivisionOccurrenceFactor K A w)
    (Pr : DivisionOccurrenceFactor K A r) :
    let S : Finset V := {v, w, r}
    ∃ P : ∀ p : S, DivisionOccurrenceFactor K A p.val,
      P ⟨v, by simp [S]⟩ = Pv ∧ P ⟨w, by simp [S]⟩ = Pw ∧ P ⟨r, by simp [S]⟩ = Pr := by
  let S : Finset V := {v, w, r}
  let P (p : S) : DivisionOccurrenceFactor K A p.val :=
    if h : p.val = v then h.symm ▸ Pv
    else if h' : p.val = w then h'.symm ▸ Pw
    else
      have he : p.val = r := by
        simpa only [S, Finset.mem_insert, Finset.mem_singleton, h, h', false_or] using p.property
      he.symm ▸ Pr
  exact ⟨P, by simp [P, Ne.symm hvw, Ne.symm hvr, Ne.symm hwr]⟩

omit [Algebra.IsCentral K A] in
/-- The prescribed finite-order characters extend to a Hecke character giving the required
scalar action at every selected place. -/
theorem exists_character_for_divisionOccurrenceFactors
    (S : Finset V) (P : ∀ p : S, DivisionOccurrenceFactor K A p.val) :
    ∃ ω : HeckeCharacter K, ω.HasFiniteOrder ∧
      ω.HasPrescribedFiniteComponents S (fun p => (P p).scalarCharacter) ∧
      (∀ (p : S) (z : (L p.val)ˣ),
        (P p).rep.representation (Z p.val z) = (ω.finiteComponent p.val z : ℂ) • 1) := by
  obtain ⟨ω, hω, hcomp⟩ := exists_finiteOrder_heckeCharacter_prescription K S
    (fun p => (P p).scalarCharacter) (fun p => (P p).finiteOrder)
  refine ⟨ω, hω, hcomp, fun p z => ?_⟩
  rw [hcomp p]
  exact (P p).scalarAction z

end Langlands.TraceFormula
