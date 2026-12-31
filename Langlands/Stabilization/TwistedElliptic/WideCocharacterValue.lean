import Langlands.Stabilization.TwistedElliptic.RationalTransport
import Langlands.Stabilization.TwistedElliptic.CocharacterCoordinates
import Langlands.Stabilization.Elliptic.FirstObstructionHasse

/-! # Geometric transport of adelic cocharacter values -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusResolution Global

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  (E : IntermediateField F (AlgebraicClosure F))
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- A geometric homomorphism acts on a cocharacter value by postcomposition. -/
private theorem atWide_value (c : overClosure T.toGrp ⟶ overClosure U.toGrp)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
    (b : (K ⊗[F] 𝔸[F])ˣ) :
    atWide c (WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom ν) (K ⊗[F] 𝔸[F]) b) =
      WeilGm.cocharacterValue F K U (CommGroupScheme.groupHom ν ≫ c)
        (K ⊗[F] 𝔸[F]) b := by
  change atWide c (Lie.affineBaseChangeEquiv F K T.toGrp (K ⊗[F] 𝔸[F])
      ((Gm.algebraPointsEquiv (R := CommRingCat.of K) (K ⊗[F] 𝔸[F])).symm b ≫
        (CommGroupScheme.groupHom ν).hom.hom)) =
    Lie.affineBaseChangeEquiv F K U.toGrp (K ⊗[F] 𝔸[F])
      ((Gm.algebraPointsEquiv (R := CommRingCat.of K) (K ⊗[F] 𝔸[F])).symm b ≫
        (CommGroupScheme.groupHom ν ≫ c).hom.hom)
  rw [atWide, MulEquiv.symm_apply_apply, Category.assoc, Grp.comp_hom_hom]

set_option maxHeartbeats 280000

omit [NumberField F] in
private theorem eval_inclusion (D L : Type u) [Field D] [Field L] [Algebra F D]
    [Algebra F L] [Algebra D L] [IsScalarTower F D L]
    {A C : Type u} [CommRing A] [CommRing C] [Algebra F A] [Algebra D A] [IsScalarTower F D A]
    [Algebra F C] [Algebra L C] [IsScalarTower F L C]
    (j : A →ₐ[F] C) (hj : ∀ d : D, j (algebraMap D A d) = algebraMap L C (algebraMap D L d))
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F D)).obj T))
    (a : Aˣ) (b : Cˣ) (hb : (b : C) = j a) :
    Lie.affineMap T.toGrp j
      (WeilGm.cocharacterValue F D T (CommGroupScheme.groupHom ν) A a) =
    WeilGm.cocharacterValue F L T
      (CommGroupScheme.groupHom (cocharacterLattice.towerExtension F D L T ν)) C
      b := by
  obtain rfl : b = Units.map j.toMonoidHom a := Units.ext hb
  let : Algebra D C := ((algebraMap L C).comp (algebraMap D L)).toAlgebra
  have : IsScalarTower D L C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F D C := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply F L C, IsScalarTower.algebraMap_apply F D L]
    rfl
  let i : A →ₐ[D] C := { j.toRingHom with commutes' := hj }
  have hi : i.restrictScalars F = j := AlgHom.ext fun _ => rfl
  have hn := WeilGm.cocharacterValue_naturality F D T (CommGroupScheme.groupHom ν) i a
  rw [hi] at hn
  rw [Coordinates.cocharacterValue_towerExtension F D T L C ν]
  exact hn.symm

private theorem atWide_post (c : overClosure T.toGrp ⟶ overClosure U.toGrp)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    ∃ ξ : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U),
      ∀ b : (K ⊗[F] 𝔸[F])ˣ,
        atWide c (WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom ν) (K ⊗[F] 𝔸[F]) b) =
          WeilGm.cocharacterValue F K U (CommGroupScheme.groupHom ξ) (K ⊗[F] 𝔸[F]) b :=
  ⟨Additive.ofMul (CommGroupScheme.groupHom ν ≫ c), atWide_value (T := T) (U := U) c ν⟩

omit [NumberField F] in
private theorem transport_value (D L : Type u) [Field D] [Field L] [Algebra F D]
    [Algebra F L] [Algebra D L] [IsScalarTower F D L]
    {A C : Type u} [CommRing A] [CommRing C] [Algebra F A] [Algebra D A] [IsScalarTower F D A]
    [Algebra F C] [Algebra L C] [IsScalarTower F L C]
    (j : A →ₐ[F] C) (hj : ∀ d : D, j (algebraMap D A d) = algebraMap L C (algebraMap D L d))
    (f : Lie.AffinePoints T.toGrp C → Lie.AffinePoints U.toGrp C)
    (hf : ∀ ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T),
      ∃ ξ : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U),
      ∀ b : Cˣ, f (WeilGm.cocharacterValue F L T (CommGroupScheme.groupHom ν) C b) =
        WeilGm.cocharacterValue F L U (CommGroupScheme.groupHom ξ) C b)
    (hU : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F D)).obj U).toGrp)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F D)).obj T)) :
    ∃ ξ : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F D)).obj U),
      ∀ a : Aˣ, f (Lie.affineMap T.toGrp j
        (WeilGm.cocharacterValue F D T (CommGroupScheme.groupHom ν) A a)) =
          Lie.affineMap U.toGrp j (WeilGm.cocharacterValue F D U (CommGroupScheme.groupHom ξ) A a) := by
  obtain ⟨psi, hpsi⟩ := hf (cocharacterLattice.towerExtension F D L T ν)
  obtain ⟨ξ, hξ⟩ := (cocharacterLattice.towerExtension_bijective F D L U hU).surjective psi
  refine ⟨ξ, fun a => ?_⟩
  let b := Units.map j.toMonoidHom a
  rw [eval_inclusion (T := T) D L j hj ν a b rfl, eval_inclusion (T := U) D L j hj ξ a b rfl, hξ]
  exact hpsi b

/-- A single cocharacter over `E` evaluates the geometric transport of all the values of `ν`
when the target torus splits over `E`. -/
theorem exists_atWide_cocharacterValue (c : overClosure T.toGrp ⟶ overClosure U.toGrp)
    (hU : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T)) :
    ∃ ξ : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U),
      ∀ a : (E ⊗[F] 𝔸[F])ˣ,
        atWide c (Lie.affineMap T.toGrp (Elliptic.levelMap (A := 𝔸[F]) E)
          (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) (E ⊗[F] 𝔸[F]) a)) =
        Lie.affineMap U.toGrp (Elliptic.levelMap (A := 𝔸[F]) E)
          (WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom ξ) (E ⊗[F] 𝔸[F]) a) := by
  have ht := transport_value (F := F) (T := T) (U := U) E K (A := E ⊗[F] 𝔸[F]) (C := K ⊗[F] 𝔸[F])
    (Elliptic.levelMap (A := 𝔸[F]) E)
  refine ht ?_ (atWide c) (atWide_post (T := T) (U := U) c) hU ν
  intro d
  change Elliptic.levelMap (A := 𝔸[F]) E (d ⊗ₜ[F] (1 : 𝔸[F])) =
    algebraMap E K d ⊗ₜ[F] (1 : 𝔸[F])
  rw [Elliptic.levelMap, Algebra.TensorProduct.map_tmul]
  rfl

end Langlands.Stabilization.TwistedElliptic
