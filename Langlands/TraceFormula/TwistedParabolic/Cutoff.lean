import Langlands.Global.ArthurTruncation
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Twisted standard indices and the dual cone -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace Global Global.AdelicGroupPoints
  Global.ArthurParabolicSpaces Global.ArthurTruncation

section Orbits

variable {A : Type*} {Δ : Set A} (σ : Equiv.Perm Δ)

/-- Orbits on the simple roots, including singleton orbits. -/
abbrev Orbit := Quotient (Equiv.Perm.SameCycle.setoid σ)

/-- The orbit containing a given simple root. -/
def orbit (a : Δ) : Orbit σ := Quotient.mk _ a

/-- Ordinary Levi roots of a twisted standard parabolic. -/
def roots (I : Set (Orbit σ)) : Set A := {a | ∃ h : a ∈ Δ, orbit σ ⟨a,h⟩ ∈ I}

theorem roots_subset (I : Set (Orbit σ)) : roots σ I ⊆ Δ :=
  fun _ h => h.choose

@[simp] theorem mem_roots (I : Set (Orbit σ)) (a : Δ) :
    a.val ∈ roots σ I ↔ orbit σ a ∈ I :=
  ⟨fun h => h.choose_spec, fun h => ⟨a.property,h⟩⟩

/-- Index of the outer sum. -/
abbrev Index := Set (Orbit σ)

/-- Coordinates dual to the orbit weights outside the Levi. -/
abbrev Relative (I : Index σ) := (↥(Iᶜ : Set (Orbit σ))) → ℝ

/-- Number of simple root orbits outside the Levi. -/
def exponent (I : Index σ) : ℕ := Nat.card (↥(Iᶜ : Set (Orbit σ)))

theorem finrank_relative [Finite Δ] (I : Index σ) :
    Module.finrank ℝ (Relative σ I) = exponent σ I := by
  let := Fintype.ofFinite (↥(Iᶜ : Set (Orbit σ)))
  unfold Relative exponent
  rw [Module.finrank_pi, Nat.card_eq_fintype_card]

/-- Strict dual chamber in orbit coordinates. -/
def strict (I : Index σ) (v : Relative σ I) : ℤ := if ∀ o, 0 < v o then 1 else 0

end Orbits

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i) (σ : Equiv.Perm (simpleRelativeRoots i ν))

/-- Finiteness for summing over the twisted standard parabolics. -/
@[instance_reducible] def indices : Fintype (Index σ) := by
  letI : Finite (simpleRelativeRoots i ν) :=
    ((ArthurRelative.finite_relativeRoots hG hi).subset
      (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  exact Fintype.ofFinite _

/-- Simple roots in a single orbit. -/
def members (o : Orbit σ) : Finset (characterLattice T) :=
  (((ArthurRelative.finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).subset (roots_subset σ {o})).toFinset

/-- Mean of the full fundamental weights along one orbit. -/
def orbitWeight (o : Orbit σ) : V T →ₗ[ℝ] ℝ :=
  ((members hG hi σ o).card : ℝ)⁻¹ •
    ∑ a ∈ members hG hi σ o, ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a

/-- Projection in the coordinates of the restricted weights. -/
def project (I : Index σ) : V T →ₗ[ℝ] Relative σ I :=
  LinearMap.pi fun o => orbitWeight hG hi D σ o.val

/-- Twisted dual cone on the full minimal space. -/
def tauHat (I : Index σ) (v : V T) : ℤ := strict σ I (project hG hi D σ I v)

variable [NumberField F]
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

/-- Ordinary rational coset space belonging to the twisted index. -/
abbrev Cosets (I : Index σ) :=
  ParabolicRationalCosets F (Standard.parabolicHom i ν (roots σ I))

/-- Projected height difference evaluated using a representative. -/
def projectedHeight (I : Index σ) (p : V T) (x : AdelicGroupPoints F G)
    (c : Cosets σ I) : Relative σ I :=
  project hG hi D σ I
    (height hi hK hρ (((Quotient.out c : rationalSubgroup F G) : AdelicGroupPoints F G) * x) - p)

/-- Cutoff on `P(F) \ G(F)` at an adelic argument. -/
def cutoff (I : Index σ) (p : V T) (x : AdelicGroupPoints F G) (c : Cosets σ I) : ℤ :=
  strict σ I (projectedHeight hG hi D σ hK hρ I p x c)

end Langlands.TraceFormula.TwistedParabolic
