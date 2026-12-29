import Langlands.Endoscopy.LocalDuality.FiniteTensorProof
import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.NormZeroCocycleProof
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Uniform bounds for finite-level cohomology with lattice coefficients -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.AmbientBounds

open CategoryTheory Tate Endoscopy.LocalDuality groupCohomology
open scoped MonoidalCategory

universe u

set_option backward.isDefEq.respectTransparency false

/-- The `n`-torsion of any quotient of a lattice of rank `r` is covered by the
reduction modulo `n` of a sublattice, hence has at most `n ^ r` elements. -/
private theorem quotient_bound {M Q : Type*} [AddCommGroup M] [AddCommGroup Q]
    [Module.Free ℤ M] [Module.Finite ℤ M] (f : M →+ Q) (hf : Function.Surjective f)
    (n : ℕ) (hn : 0 < n) :
    Finite {x : Q // n • x = 0} ∧ Nat.card {x : Q // n • x = 0} ≤ n ^ Module.finrank ℤ M := by
  let T := (nsmulAddMonoidHom (α := Q) n).ker
  let P := (T.comap f).toIntSubmodule
  let g : P →+ T := (f.comp P.toAddSubgroup.subtype).codRestrict T fun x => x.property
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hf x
    exact ⟨⟨y, hx⟩, rfl⟩
  let U := (nsmulAddMonoidHom (α := P) n).range
  have hU : U ≤ g.ker := by
    rintro _ ⟨x, rfl⟩
    change g (n • x) = 0
    rw [map_nsmul]
    exact Subtype.ext (g x).property
  have hcard : Nat.card (P ⧸ U) = n ^ Module.finrank ℤ P :=
    AddSubgroup.index_range_nsmul P n
  have : Finite (P ⧸ U) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hn.ne')
  have hs := QuotientAddGroup.lift_surjective_of_surjective U g hg hU
  change Finite T ∧ Nat.card T ≤ _
  refine ⟨Finite.of_surjective _ hs, (Nat.card_le_card_of_surjective _ hs).trans ?_⟩
  rw [hcard]
  exact Nat.pow_le_pow_right hn P.finrank_le

section Cohomology

variable {G : Type u} [Group G] [Fintype G] (A D : Rep.{u} IntegralScalar.{u} G)
  [Module.Free IntegralScalar.{u} D] [Module.Finite IntegralScalar.{u} D]

/-- The first cohomology has the size of the torsion of the lattice coinvariants. -/
theorem h1_card (α : H2 A) (hα : IsTateClass A α) :
    Finite (H1 (A ⊗ D)) ∧
      Nat.card (H1 (A ⊗ D)) = Nat.card (TorsionCoinvariants (integralAction D)) := by
  obtain ⟨hf, e, _⟩ := finiteTensor freeTensorCup normZeroCocycle G A D α hα
  exact ⟨hf, Nat.card_congr e.symm.toEquiv⟩

/-- The bound on the second cohomology killed by `n` depends only on `n` and
the lattice rank, even as the finite group varies. -/
theorem h2_card (α : H2 A) (hα : IsTateClass A α) (n : ℕ) (hn : 0 < n) :
    Finite {x : H2 (A ⊗ D) // n • x = 0} ∧
      Nat.card {x : H2 (A ⊗ D) // n • x = 0} ≤ n ^ Module.finrank ℤ D := by
  let : Module.Finite ℤ D := Module.Finite.trans IntegralScalar.{u} D
  let : Module.Free ℤ D := Module.Free.trans (S := IntegralScalar.{u})
  let S := D.ρ.invariants.restrictScalars ℤ
  let e := ((TateCohomology.isoGroupCohomology 2).app (A ⊗ D)).toLinearEquiv
  let f : S →+ H2 (A ⊗ D) := e.toAddEquiv.toAddMonoidHom.comp
    ((tensorH2Cup A D 0 α).toAddMonoidHom.comp (zeroClass D).toAddMonoidHom)
  have hf : Function.Surjective f := e.surjective.comp
    ((freeTensorCup G A D α hα 0).2.comp (zeroClass_surjective D))
  obtain ⟨ht, h⟩ := quotient_bound f hf n hn
  exact ⟨ht, h.trans (Nat.pow_le_pow_right hn S.finrank_le)⟩

end Cohomology

open Representation

/-- An additive equivalence of lattices, compatible with a surjection of acting groups,
identifies the coinvariants. -/
def coinvariantsTransport {G H M N : Type*} [Group G] [Group H] [AddCommGroup M]
    [AddCommGroup N] (ρ : Representation ℤ G M) (τ : Representation ℤ H N) (r : H → G)
    (hr : Function.Surjective r) (f : M ≃+ N)
    (hf : ∀ (h : H) (x : M), f (ρ (r h) x) = τ h (f x)) :
    Coinvariants ρ ≃ₗ[ℤ] Coinvariants τ :=
  LinearEquiv.ofLinearMap
    (Coinvariants.lift ρ (Coinvariants.mk τ ∘ₗ f.toAddMonoidHom.toIntLinearMap) (by
      intro g
      obtain ⟨h, rfl⟩ := hr g
      apply LinearMap.ext
      intro x
      change Coinvariants.mk τ (f (ρ (r h) x)) = Coinvariants.mk τ (f x)
      rw [hf, Coinvariants.mk_self_apply]))
    (Coinvariants.lift τ (Coinvariants.mk ρ ∘ₗ f.symm.toAddMonoidHom.toIntLinearMap) (by
      intro h
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := f.surjective y
      change Coinvariants.mk ρ (f.symm (τ h (f x))) = Coinvariants.mk ρ (f.symm (f x))
      rw [← hf, f.symm_apply_apply, f.symm_apply_apply, Coinvariants.mk_self_apply]))
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective τ y
      exact congrArg (Coinvariants.mk τ) (f.apply_symm_apply v))
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ x
      exact congrArg (Coinvariants.mk ρ) (f.symm_apply_apply v))

private theorem torsion_map_coinvariantsTransport {G H M N : Type*} [Group G] [Group H]
    [AddCommGroup M] [AddCommGroup N] (ρ : Representation ℤ G M)
    (τ : Representation ℤ H N) (r : H → G) (hr : Function.Surjective r) (f : M ≃+ N)
    (hf : ∀ (h : H) (x : M), f (ρ (r h) x) = τ h (f x)) :
    (Submodule.torsion ℤ (Coinvariants ρ)).map
        (coinvariantsTransport ρ τ r hr f hf).toLinearMap =
      Submodule.torsion ℤ (Coinvariants τ) := by
  set e := coinvariantsTransport ρ τ r hr f hf
  ext y
  constructor
  · rintro ⟨x, ⟨n, hn⟩, rfl⟩
    refine ⟨n, ?_⟩
    change (n : ℤ) • e x = 0
    rw [← map_smul, show (n : ℤ) • x = 0 from hn, map_zero]
  · rintro ⟨n, hn⟩
    refine ⟨e.symm y, ⟨n, ?_⟩, e.apply_symm_apply y⟩
    change (n : ℤ) • e.symm y = 0
    rw [← map_smul, show (n : ℤ) • y = 0 from hn, map_zero]

/-- The induced identification of the torsion in the coinvariants. -/
def torsionTransport {G H M N : Type*} [Group G] [Group H] [AddCommGroup M]
    [AddCommGroup N] (ρ : Representation ℤ G M) (τ : Representation ℤ H N) (r : H → G)
    (hr : Function.Surjective r) (f : M ≃+ N)
    (hf : ∀ (h : H) (x : M), f (ρ (r h) x) = τ h (f x)) :
    TorsionCoinvariants ρ ≃+ TorsionCoinvariants τ :=
  ((coinvariantsTransport ρ τ r hr f hf).ofSubmodules _ _
    (torsion_map_coinvariantsTransport ρ τ r hr f hf)).toAddEquiv

/-- An equivariant injection of lattices for a finite group admits an
equivariant left inverse up to a positive multiple. The integer can be
chosen before inflating the actions to larger groups. -/
theorem exists_retraction {G M N : Type*} [Group G] [Finite G]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (ρ : Representation ℤ G M) (τ : Representation ℤ G N) (i : M →+ N)
    (hi : Function.Injective i) (he : ∀ g x, i (ρ g x) = τ g (i x)) :
    ∃ (n : ℕ) (p : N →+ M), 0 < n ∧ (∀ x, p (i x) = n • x) ∧
      ∀ g y, p (τ g y) = ρ g (p y) := by
  let := Fintype.ofFinite G
  let : Module.Finite ℤ M := Module.Finite.of_injective i.toIntLinearMap hi
  let : Module.Free ℤ M := Module.Free.of_equiv (LinearEquiv.ofInjective i.toIntLinearMap hi).symm
  obtain ⟨n, hn, r, hr, hri⟩ :=
    GroupScheme.TorusSurjectionIsogenySection.exists_equivariant_retraction ρ τ
      i.toIntLinearMap hi he
  refine ⟨n, r.toAddMonoidHom, hn, fun x => ?_, hr⟩
  exact (hri x).trans (natCast_zsmul _ _)

end Langlands.Stabilization.TwistedElliptic.AmbientBounds
