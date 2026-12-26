import Langlands.Stabilization.TwistedElliptic.DegreeOneImage
import Langlands.Stabilization.TwistedElliptic.CentralDifference
import Langlands.Topology.ComplexCharacterExtension
import Langlands.GroupTheory.FiniteCharacterSeparation

/-! # Character duals of the degree-one obstruction -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic

universe u v

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace CharacterImage

variable {A B : Type*} [CommGroup A] [CommGroup B] (f : A →* B)

/-- The complex characters on the source obtained by pullback. -/
abbrev pullbacks : Subgroup (A →* ℂˣ) :=
  (MonoidHom.compHom' (P := ℂˣ) f).range

/-- Pull a character of the image back along the surjection onto it.
Its membership in `pullbacks` follows from divisibility of the target. -/
def inflate : (f.range →* ℂˣ) →* pullbacks f :=
  (MonoidHom.compHom' (P := ℂˣ) f.rangeRestrict).codRestrict _ fun χ => by
    obtain ⟨ψ, hψ⟩ := Langlands.Topology.exists_complex_character_extension
      f.range.subtype Subtype.val_injective χ
    exact ⟨ψ, congrArg (fun η => MonoidHom.comp η f.rangeRestrict) hψ⟩

theorem inflate_apply (χ : f.range →* ℂˣ) (x : A) :
    (inflate f χ).val x = χ (f.rangeRestrict x) := rfl

/-- The dual of the image is the image of the dual map. -/
def dual : (f.range →* ℂˣ) ≃* pullbacks f :=
  MulEquiv.ofBijective (inflate f) <| by
    constructor
    · intro χ ψ h
      apply MonoidHom.ext
      rintro ⟨_, x, rfl⟩
      exact DFunLike.congr_fun (congrArg Subtype.val h) x
    · rintro ⟨_, χ, rfl⟩
      exact ⟨χ.comp f.range.subtype, Subtype.ext rfl⟩

variable {C E : Type*} [AddGroup C] [AddGroup E] (π : C →+ E)
  (pair : Multiplicative C →* B →* ℂˣ) (ambient : E → (A →* ℂˣ))
  (compat : ∀ z x, ambient (π z) x = pair (Multiplicative.ofAdd z) (f x))

include compat in
private theorem mem_pullbacks (z : π.range) : ambient z.val ∈ pullbacks f := by
  obtain ⟨_, z, rfl⟩ := z
  exact ⟨pair (Multiplicative.ofAdd z), MonoidHom.ext fun x => (compat z x).symm⟩

/-- Naturality and separation on the finite image suffice for the comparison.
The group `B` need not be finite. -/
def rangeEquiv [Finite f.range] (hinj : Function.Injective ambient)
    (hsep : ∀ x, (∀ z, pair z (f x) = 1) → f x = 1)
    (hcompat : ∀ z x, ambient (π z) x = pair (Multiplicative.ofAdd z) (f x)) :
    π.range ≃ pullbacks f := by
  let r := (MonoidHom.compHom' (P := ℂˣ) f.range.subtype).comp pair
  have hr : r.range = ⊤ := by
    apply CharacterSeparation.eq_top_of_forall_eq_one
    rintro ⟨_, x, rfl⟩ h
    exact Subtype.ext (hsep x fun z => h _ ⟨z, rfl⟩)
  refine Equiv.ofBijective
    (fun z : π.range => (⟨ambient z.val, mem_pullbacks f π pair ambient hcompat z⟩ :
      pullbacks f)) ⟨?_, ?_⟩
  · intro z w h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  · rintro ⟨_, ψ, rfl⟩
    have hm : ψ.comp f.range.subtype ∈ r.range := hr.symm ▸ Subgroup.mem_top _
    obtain ⟨z, hz⟩ := hm
    refine ⟨π.rangeRestrict z.toAdd, Subtype.ext (MonoidHom.ext fun x => ?_)⟩
    exact (hcompat z.toAdd x).trans (DFunLike.congr_fun hz (f.rangeRestrict x))

/-- Identify the projected components with a finite model of the image
using a choice of self-duality of the finite abelian group. -/
def finiteEquiv {M : Type*} [CommGroup M] [Finite M] (e : M ≃* f.range)
    (hinj : Function.Injective ambient)
    (hsep : ∀ x, (∀ z, pair z (f x) = 1) → f x = 1)
    (hcompat : ∀ z x, ambient (π z) x = pair (Multiplicative.ofAdd z) (f x)) :
    π.range ≃ M := by
  letI : Finite f.range := Finite.of_equiv _ e.toEquiv
  let d : (M →* ℂˣ) ≃* pullbacks f := (MulEquiv.monoidHomCongrLeft e).trans (dual f)
  exact (rangeEquiv f π pair ambient hinj hsep hcompat).trans
    (d.symm.toEquiv.trans (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity M ℂ).some.toEquiv)

end CharacterImage

namespace TorusResolution

open CharacterImage CentralDifference

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

/-- The algebraic character group of the obstruction is canonically the
subgroup pulled back from the relative quotient. -/
def degreeOneDual : (R.DegreeOneCokernel →* ℂˣ) ≃*
    pullbacks (A := R.AmbientClassH1) (B := R.PairQuotient) R.degreeOneMap :=
  (MulEquiv.monoidHomCongrLeft R.degreeOneEquiv).trans
    (dual (A := R.AmbientClassH1) (B := R.PairQuotient) R.degreeOneMap)

attribute [local instance] connectedComponent_normal

variable {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

/-- A compatible pair of character pairings gives the degree-one bijection
used in the comparison of restriction indices. -/
def projectionEquiv [Finite R.DegreeOneCokernel]
    (pair : Multiplicative (CentralComponents (centralQuotient D)) →* R.PairQuotient →* ℂˣ)
    (ambient : CentralComponents (fixedG L) → (R.AmbientClassH1 →* ℂˣ))
    (hinj : Function.Injective ambient)
    (hsep : ∀ x, (∀ z, pair z (R.degreeOneMap x) = 1) → R.degreeOneMap x = 1)
    (hcompat : ∀ z x, ambient (projection D z) x =
      pair (Multiplicative.ofAdd z) (R.degreeOneMap x)) :
    (projection D).range ≃ R.DegreeOneCokernel :=
  finiteEquiv (A := R.AmbientClassH1) (B := R.PairQuotient) (M := R.DegreeOneCokernel)
    R.degreeOneMap (projection D) pair ambient R.degreeOneEquiv hinj hsep hcompat

end TorusResolution

end Langlands.Stabilization.TwistedElliptic
