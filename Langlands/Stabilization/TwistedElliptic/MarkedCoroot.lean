import Langlands.Stabilization.TwistedElliptic.InnerCharacter
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsTwist
import Langlands.GroupScheme.Rational.AnisotropicTorusCompactness

/-! # Annihilation of ambient and endoscopic coroots by rational characters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.MarkedCharacters

open GroupScheme GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {S U : CommGroupScheme (Spec (CommRingCat.of F))} {L : QuasiSplitChart F}

/-- A ground-field torus character written on the absolute character lattice. -/
def absolute (S : CommGroupScheme (Spec (CommRingCat.of F))) :
    rationalCharacters S.toGrp →+ Ch S :=
  (rationalCharacters.equivCharacterLattice (geometric S)).toAddMonoidHom.comp
    (rationalCharacters.baseChange (toAlgebraicClosure F))

theorem absolute_restrict (i : S.toGrp ⟶ U.toGrp) (χ : rationalCharacters U.toGrp) :
    absolute S (characterRestrict i χ) = geomTorusMap i ≫ absolute U χ := by
  exact rationalCharacters.baseChange_characterRestrict (toAlgebraicClosure F) i χ

/-- The integral annihilator of the absolute coroots among rational characters. -/
def annihilator (hG : IsConnectedReductive G) (i : S.toGrp ⟶ G) :
    AddSubgroup (rationalCharacters S.toGrp) where
  carrier := {χ | ∀ p ∈ pairs hG i, latticePairing (geometric S) (absolute S χ) p.2 = 0}
  zero_mem' := by intro p _; simp
  add_mem' := by
    intro χ ψ hχ hψ p hp
    rw [map_add, map_add, LinearMap.add_apply, hχ p hp, hψ p hp, add_zero]
  neg_mem' := by
    intro χ hχ p hp
    rw [map_neg, map_neg, LinearMap.neg_apply, hχ p hp, neg_zero]

variable (T : EndoscopicTorus L)

theorem fixed_sc_zero (he : T.Elliptic) (χ : rationalCharacters T.R.T.toGrp) :
    geomTorusMap T.j ≫ geomTorusMap T.R.r ≫ absolute T.R.T χ = 0 := by
  have hu := T.torusUsc.isConnectedReductive_of_fieldSplitting
  let _ := hu.isAffineHom
  let _ := hu.smooth
  rw [← absolute_restrict, ← absolute_restrict,
    IsAnisotropic.rationalCharacter_eq_zero_of_isTorus he T.torusUsc
      (characterRestrict T.j (characterRestrict T.R.r χ)), map_zero]

theorem invariant_sc (χ : rationalCharacters T.R.T.toGrp) (hχ : χ ∈ Fixed T.twistT) :
    geomTorusMap T.twistSc.hom ≫ geomTorusMap T.R.r ≫ absolute T.R.T χ =
      geomTorusMap T.R.r ≫ absolute T.R.T χ := by
  rw [← Category.assoc, T.r_twist_geom, Category.assoc, ← absolute_restrict,
    (mem_fixed_iff χ).mp hχ]

private theorem orbit_constant (χ : rationalCharacters T.R.T.toGrp) (hχ : χ ∈ Fixed T.twistT)
    (y : Adelic.X T.R.Tsc) (n : ℕ) :
    ((fun x : Adelic.X T.R.Tsc => x ≫ geomTorusMap T.twistSc.hom)^[n] y) ≫
      geomTorusMap T.R.r ≫ absolute T.R.T χ = y ≫ geomTorusMap T.R.r ≫ absolute T.R.T χ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Category.assoc, invariant_sc T χ hχ, ih]

private theorem integer_image_zero {X : Type*} [AddCommGroup X] (e : X ≃+ ℤ)
    {n : ℕ} (hn : 0 < n) {x : X} (hx : n • x = 0) : e x = 0 := by
  apply (nsmul_eq_zero_iff_right hn.ne').mp
  rw [← map_nsmul, hx, map_zero]

/-- The orbit sum factors through the anisotropic fixed torus. Its pairing
is the positive orbit length times a single integral pairing. -/
theorem coroot_zero (he : T.Elliptic) (ho : T.OrbitProperties)
    (χ : rationalCharacters T.R.T.toGrp) (hχ : χ ∈ Fixed T.twistT) (a : T.Root) :
    latticePairing (geometric T.R.T) (absolute T.R.T χ) (a.dual ≫ geomTorusMap T.R.r) = 0 := by
  obtain ⟨hp,_,⟨p,hn,_⟩⟩ := ho.2.1 a
  have hz : a.corootSum ≫ geomTorusMap T.R.r ≫ absolute T.R.T χ = 0 := by
    rw [← hn.2, Category.assoc, fixed_sc_zero T he, Limits.comp_zero]
  have hs : a.period • (a.dual ≫ geomTorusMap T.R.r ≫ absolute T.R.T χ) = 0 := by
    simpa only [EndoscopicTorus.Root.corootSum, Preadditive.sum_comp, orbit_constant T χ hχ,
      Finset.sum_const, Finset.card_range] using hz
  rw [latticePairing_apply, Category.assoc]
  exact integer_image_zero (gmEndEquiv (AlgebraicClosure F)) hp hs

theorem ambient_annihilator (he : T.Elliptic) (ho : T.OrbitProperties)
    (χ : rationalCharacters T.R.T.toGrp) (hχ : χ ∈ Fixed T.twistT) :
    χ ∈ annihilator L.quasiSplit.isConnectedReductive T.R.t := by
  intro p hp
  obtain ⟨a,rfl,_⟩ := ho.1 p hp
  exact coroot_zero T he ho χ hχ a

variable [NumberField F] (A : EllipticEndoscopy L)

theorem endoscopic_annihilator (χ : rationalCharacters A.E.torus.coinv.toGrp) :
    χ ∈ annihilator A.M.reductive A.H.i := by
  intro p hp
  rw [A.H.roots] at hp
  obtain ⟨a,_,rfl⟩ := hp
  have h := coroot_zero A.E.torus A.D.elliptic A.orbits _ (norm_fixed A.E.torus χ) a.toRoot
  rw [absolute_restrict, latticePairing_apply, Category.assoc] at h
  rw [latticePairing_apply]
  change gmEndEquiv _ (a.toRoot.projected ≫ absolute A.E.torus.coinv χ) = 0
  rw [EndoscopicTorus.Root.projected, Category.assoc, Category.assoc]
  exact h

/-- The general extension property needed here, for one marked maximal torus. -/
def Extends (hG : IsConnectedReductive G) (i : S.toGrp ⟶ G) : Prop :=
  annihilator hG i ≤ (characterRestrict i).range

theorem ranges_of_annihilators {θ : G ≅ G} (D : TwistedInnerForm θ L)
    (hG : IsConnectedReductive G)
    (ht : Extends L.quasiSplit.isConnectedReductive A.E.torus.R.t)
    (hh : Extends A.M.reductive A.H.i) :
    (endoscopic A).range = (ambient A D).range := by
  apply comparison_of_extensions D A hG
  · exact fun χ hχ => ht (ambient_annihilator A.E.torus A.D.elliptic A.orbits χ hχ)
  · exact fun χ => hh (endoscopic_annihilator A χ)

end Langlands.Stabilization.TwistedElliptic.MarkedCharacters
