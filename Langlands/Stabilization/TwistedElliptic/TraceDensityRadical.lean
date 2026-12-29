import Langlands.GroupScheme.Lie.SemisimpleLieAlgebraCharZeroProof
import Langlands.GroupScheme.Lie.TorusAdjointRootData
import Langlands.GroupScheme.Torus.StrictHenselianMaximalReduction
import Mathlib.Algebra.Lie.CartanCriterion

/-! # The radical of the trace form in a closed representation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LieAlgebra

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme GroupScheme.Lie

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 800000

variable {k : Type u} [Field k] [CharZero k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {n : ℕ}

local notation "𝔤" => Additive (lieKernel G k)

/-- Left radical of the trace pairing on the actual tangent space. -/
def traceRadical (ρ : MatrixRepresentation G (Fin n)) (K : Type u) [Field K] [Algebra k K] :
    Submodule K (Additive (lieKernel G K)) where
  carrier := {x | ∀ y, Matrix.trace (ρ.kernelDifferential K x * ρ.kernelDifferential K y) = 0}
  zero_mem' := by intro y; simp
  add_mem' := by
    intro x y hx hy z
    rw [map_add, add_mul, Matrix.trace_add, hx z, hy z, zero_add]
  smul_mem' := by
    intro a x hx y
    rw [map_smul, smul_mul_assoc, Matrix.trace_smul, hx y, smul_zero]

private local instance : LieRing 𝔤 :=
  instAffineKernelLieRing (R := CommRingCat.of k) (A := k) G

private local instance : LieAlgebra k 𝔤 :=
  instAffineKernelLieAlgebra (R := CommRingCat.of k) (A := k) G

/-- A vector in the radical of a faithful trace pairing is central.
Cartan's criterion makes the derived ideal of the radical act nilpotently. -/
theorem central_of_trace_eq_zero (hG : IsConnectedReductive G)
    (ρ : MatrixRepresentation G (Fin n)) (hρ : IsClosedSubgroup ρ)
    (x : 𝔤) (hx : x ∈ traceRadical ρ k) :
    x ∈ LieAlgebra.center k 𝔤 := by
  let := hG.smooth
  let := hG.connectedSpace
  let V := Fin n → k
  let dρ : 𝔤 →ₗ⁅k⁆ Module.End k V :=
    (lieEquivMatrix' (R := k) (n := Fin n)).symm.toLieHom.comp (ρ.kernelDifferentialLieHom k)
  let : LieRingModule 𝔤 V := LieRingModule.compLieHom V dρ
  let : LieModule k 𝔤 V := LieModule.compLieHom V dρ
  let I : LieIdeal k 𝔤 := LieAlgebra.InvariantForm.orthogonal
    (LieModule.traceForm k 𝔤 V) (LieModule.traceForm_lieInvariant k 𝔤 V) ⊤
  have hxI : x ∈ I := by
    intro y _
    rw [LieModule.traceForm_comm]
    change LinearMap.trace k V ((Matrix.toLin' (ρ.kernelDifferential k x)).comp
      (Matrix.toLin' (ρ.kernelDifferential k y))) = 0
    rw [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
    exact hx y
  have hI : LieModule.traceForm k I V = 0 := by
    ext ⟨y, _⟩ ⟨z, hz⟩
    exact hz y (LieSubmodule.mem_top y)
  have hnil := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero hI
  let J : LieIdeal k 𝔤 := ⁅I, I⁆
  let A : Submodule k (Module.End k V) := J.toSubmodule.map dρ.toLinearMap
  have hn : ∀ a ∈ A, IsNilpotent a := by
    rintro _ ⟨z, hz, rfl⟩
    refine (LieModule.isNilpotent_iff_forall' (R := k)).mp hnil
      ⟨⟨z, LieSubmodule.lie_le_left I I hz⟩, ?_⟩
    rwa [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap, LieIdeal.mem_comap]
  have hs : ∀ a ∈ A, ∃ Y : lieKernel G k, Matrix.toLin' (ρ.tangentMatrix k Y) = a := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨z.toMul, rfl⟩
  have hb : ∀ (Y : lieKernel G k), ∀ a ∈ A,
      Matrix.toLin' (ρ.tangentMatrix k Y) * a - a * Matrix.toLin' (ρ.tangentMatrix k Y) ∈ A := by
    rintro Y _ ⟨z, hz, rfl⟩
    refine ⟨⁅Additive.ofMul Y, z⁆, J.lie_mem hz, ?_⟩
    exact (dρ.map_lie ..).trans (LieRing.of_associative_ring_bracket _ _)
  have hJ : J = ⊥ := by
    refine eq_bot_iff.mpr fun z hz => (LieSubmodule.mem_bot _).2 ?_
    have h := MatrixRepresentation.eq_one_of_nilpotent_normalized
      hG.hasTrivialUnipotentRadical ρ hρ A hn hs hb z.toMul ⟨z, hz, rfl⟩
    simpa only [ofMul_toMul, ofMul_one] using congrArg (Additive.ofMul : lieKernel G k → 𝔤) h
  have hsol : IsSolvable I :=
    IsSolvable.mk (k := 1) ((I.derivedSeries_eq_bot_iff 1).mpr hJ)
  exact radical_le_center_of_hasTrivialUnipotentRadical hG.hasTrivialUnipotentRadical
    ((LieIdeal.solvable_iff_le_radical k 𝔤 I).mp hsol hxI)

open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

/-- Over a separably closed field the radical is detected on a standard split torus. -/
theorem torus_factor_of_trace_eq_zero [IsSepClosed k] (hG : IsConnectedReductive G)
    (ρ : MatrixRepresentation G (Fin n)) (hρ : IsClosedSubgroup ρ)
    (x : 𝔤) (hx : x ∈ traceRadical ρ k) :
    ∃ (I : Type u) (_ : Fintype I) (j : splitTorus (Spec (CommRingCat.of k)) I ⟶ G)
      (X : lieKernel (splitTorus (Spec (CommRingCat.of k)) I) k), targetMap j k X = x.toMul := by
  classical
  let := hG.smooth
  obtain ⟨T, i, hi, hT⟩ := exists_isMaximalTorus_isSplitTorus_of_isSepClosed G
  let : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  let : IsClosedImmersion i.hom.hom.left := hi.2.1
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  have h := central_of_trace_eq_zero hG ρ hρ x hx
  have hx' : x ∈ (LieHom.range (targetMapLieHom i k)).toSubmodule := by
    rw [← adjointWeightSpace_zero_eq_torusRange i hG hT hi]
    apply (LieModule.mem_weightSpace _ _).mpr
    intro z
    rw [Pi.zero_apply, zero_smul]
    exact h z.val
  obtain ⟨y, hy⟩ := hx'
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let : Fintype I := Fintype.ofFinite I
  refine ⟨I, inferInstance, e.inv ≫ i, targetMap e.hom k y.toMul, ?_⟩
  have h1 : targetMap e.inv k (targetMap e.hom k y.toMul) = y.toMul := by
    apply Subtype.ext
    change (y.toMul.val ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = y.toMul.val
    rw [Category.assoc]
    change y.toMul.val ≫ (e.hom ≫ e.inv).hom.hom = y.toMul.val
    rw [e.hom_inv_id]
    exact Category.comp_id _
  rw [← hy]
  apply Subtype.ext
  change (y.toMul.val ≫ e.hom.hom.hom) ≫ e.inv.hom.hom ≫ i.hom.hom =
    y.toMul.val ≫ i.hom.hom
  rw [← Category.assoc]
  exact congrArg (fun z : lieKernel T.toGrp k => z.val ≫ i.hom.hom) h1

end Langlands.Stabilization.TwistedElliptic.TraceDensity
