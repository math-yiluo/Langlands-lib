import Langlands.Representation.Classification.SupercuspidalCarrierEquiv
import Langlands.VirtualRepresentation.Supercuspidal.Basic

/-! # Carrier reindexing of p-adic supercuspidal lattices -/

noncomputable section

namespace Langlands.VirtualRepresentation.PadicSupercuspidal

universe uK uV uX

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)

/-- Change the carrier universe of the genuine classes in each positive rank. -/
def carrierBasisEquiv : Basis.{uK, uV} K ≃ Basis.{uK, uX} K :=
  letI := K.canonicalTopologicalData.topology
  Equiv.sigmaCongrRight fun n => K.canonicalTopologicalData.supercuspidalClassCarrierEquiv n

/-- The same change of carriers restricted to the unitary classes. -/
def carrierUnitaryBasisEquiv : UnitaryBasis.{uK, uV} K ≃ UnitaryBasis.{uK, uX} K :=
  letI := K.canonicalTopologicalData.topology
  (carrierBasisEquiv K).subtypeEquiv fun b =>
    (K.canonicalTopologicalData.isUnitarizable_supercuspidalClassCarrierEquiv_iff
      b.1 b.2).symm

/-- Reindex the integral lattice by the carrier equivalence. -/
def carrierLatticeEquiv : Lattice.{uK, uV} K ≃ₗ[ℤ] Lattice.{uK, uX} K :=
  reindex (carrierBasisEquiv K)

/-- Reindex the unitary integral lattice by the carrier equivalence. -/
def carrierUnitaryLatticeEquiv :
    UnitaryLattice.{uK, uV} K ≃ₗ[ℤ] UnitaryLattice.{uK, uX} K :=
  reindex (carrierUnitaryBasisEquiv K)

@[simp]
theorem carrierLatticeEquiv_generator (b : Basis.{uK, uV} K) :
    carrierLatticeEquiv.{uK, uV, uX} K (generator b) =
      generator (carrierBasisEquiv K b) :=
  Finsupp.domLCongr_single _ _ _

@[simp]
theorem carrierUnitaryLatticeEquiv_generator (b : UnitaryBasis.{uK, uV} K) :
    carrierUnitaryLatticeEquiv.{uK, uV, uX} K (generator b) =
      generator (carrierUnitaryBasisEquiv K b) :=
  Finsupp.domLCongr_single _ _ _

/-- Inclusion of the unitary lattice commutes with carrier reindexing. -/
@[simp]
theorem includeUnitary_carrierUnitaryLatticeEquiv (x : UnitaryLattice.{uK, uV} K) :
    includeUnitary K (carrierUnitaryLatticeEquiv.{uK, uV, uX} K x) =
      carrierLatticeEquiv K (includeUnitary K x) := by
  let := K.canonicalTopologicalData.topology
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single b m =>
    simp [carrierLatticeEquiv, carrierUnitaryLatticeEquiv, reindex, includeUnitary,
      Supercuspidal.includeUnitary, includeSubset, map]
    rfl

end Langlands.VirtualRepresentation.PadicSupercuspidal
