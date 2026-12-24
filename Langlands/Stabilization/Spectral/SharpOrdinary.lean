import Langlands.Stabilization.Spectral.SharpProjection
import Langlands.TraceFormula.Ordinary.OutsideFixed
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # The spherical elliptic coordinates of the ordinary sharp average -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical CompactlySupported

namespace Langlands.Stabilization.Spectral

open GroupScheme Endoscopy.SimultaneousTransfer TraceFormula.Ordinary
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

namespace Sharp

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {D : Diagram.{u,u,w}}

def trivialExtension (θ : G ≅ G) : Extension θ 1 := ⟨1, rfl⟩

/-- A bi-invariant test in group coordinates, passed to its invariant class. -/
def LocalAction.Spherical (A : LocalAction θ D) (K : Subgroup (rationalPoints G))
    (f : D.source.Q) : Prop :=
  ∃ g, D.source.classOf g = f ∧ ∀ k ∈ K, ∀ x,
    A.value g (k * x) = A.value g x ∧ A.value g (x * k) = A.value g x

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- A constituent is spherical for the inverse image of `K` under sharp conjugation. -/
def HasFixed (K : Subgroup (rationalPoints G)) (a : Points (Iso.refl G))
    (π : UnitaryClass.{u,u} (rationalPoints G)) : Prop :=
  ∃ v : π.model.P.space, v ≠ 0 ∧ ∀ k k', Conjugates (Iso.refl G) a k k' → k' ∈ K →
    π.model.act k v = v

/-- Local trace descent to invariant tests, with the Haar normalization of the chart. -/
structure OrdinaryCharacters (A : LocalAction (Iso.refl G) D) where
  dg : Measure (rationalPoints G)
  [haar : dg.IsHaarMeasure]
  test : D.source.Test → C_c(rationalPoints G, ℂ)
  value : ∀ g x, test g x = A.value g x
  tr : UnitaryClass.{u,u} (rationalPoints G) → D.source.Q →ₗ[ℂ] ℂ
  traceable : ∀ π : UnitaryClass.{u,u} (rationalPoints G), ∀ g, π.Traceable dg (test g)
  trace : ∀ π g, tr π (D.source.classOf g) = π.character dg (test g)

attribute [instance] OrdinaryCharacters.haar

variable {A : LocalAction (Iso.refl G) D}

/-- Unramified principal series data for one elliptic triplet. `V` models
the relative real space of the inducing torus modulo the split centre.
`r` is regular on that space. The finite abelian R-group is written additively. -/
structure SphericalPacket (C : OrdinaryCharacters A)
    (row : UnitaryClass.{u,u} (rationalPoints G) →₀ ℂ) where
  R : Type u
  [group : AddCommGroup R]
  [finite : Finite R]
  r : R
  V : Type u
  [add : AddCommGroup V]
  [module : Module ℝ V]
  [fd : FiniteDimensional ℝ V]
  action : Representation ℝ (Multiplicative R) V
  regular : ∀ x, action (Multiplicative.ofAdd r) x = x → x = 0
  rank : Subsingleton V → IsTorus G
  constituent : AddChar R ℂ → UnitaryClass.{u,u} (rationalPoints G)
  distinct : Function.Injective constituent
  expansion : row = ∑ χ : AddChar R ℂ, Finsupp.single (constituent χ) (χ r)
  perm : A.Q →* Equiv.Perm (AddChar R ℂ)
  transitive : ∀ χ ψ, ∃ q, perm q χ = ψ
  translate : ∀ χ a f, C.tr (constituent χ) (A.act a f) =
    C.tr (constituent (perm (A.quotientMap a) χ)) f

attribute [instance] SphericalPacket.group SphericalPacket.finite SphericalPacket.add
  SphericalPacket.module SphericalPacket.fd

/-- Elliptic Fourier coordinates with the spherical part of the local
classification of triplets, including all sharp translates of the compact. -/
structure OrdinarySpectrum (A : LocalAction (Iso.refl G) D)
    (K : Subgroup (rationalPoints G)) extends OrdinaryCharacters A where
  Triplet : Type w
  row : Triplet → UnitaryClass.{u,u} (rationalPoints G) →₀ ℂ
  principal : ∀ i π, π ∈ (row i).support → ∀ a, HasFixed K a π →
    Nonempty (SphericalPacket toOrdinaryCharacters (row i))

variable {K : Subgroup (rationalPoints G)}

/-- Restriction to the elliptic spectrum in the indicated triplet coordinates. -/
def OrdinarySpectrum.elliptic (B : OrdinarySpectrum A K) (f : D.source.Q) :
    B.Triplet → ℂ := fun i => Finsupp.linearCombination ℂ B.tr (B.row i) f

end Sharp

open Sharp

/-- Spherical support of the local characters and the ordinary vanishing in X.6.1(ii)
and X.6.2(ii). -/
def SharpOrdinaryStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {D : Diagram.{u,u,w}}
    {A : LocalAction (Iso.refl G) D} {K : Subgroup (rationalPoints G)}
    (B : OrdinarySpectrum A K) (s : A.Representatives) (f : D.source.Q),
    (A.Spherical K f → ∀ a π, B.tr π (A.act a f) ≠ 0 → HasFixed K a π) ∧
    (¬ IsTorus G → A.Spherical K f →
      B.elliptic (A.project s (Sharp.trivialExtension (Iso.refl G)) f) = 0) ∧
    (¬ IsTorus G → A.IsUnit K f →
      B.elliptic (A.project s (Sharp.trivialExtension (Iso.refl G)) f) = 0)

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpOrdinaryStatement
