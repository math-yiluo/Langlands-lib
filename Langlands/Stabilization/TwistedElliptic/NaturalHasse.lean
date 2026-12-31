import Langlands.Stabilization.TwistedElliptic.CoherentTorus
import Langlands.Stabilization.TwistedElliptic.ReductiveAdjoint

/-! # A natural pointed Hasse pairing on connected reductive groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.HasseCharacters

open GroupScheme Elliptic Singular
open Langlands.Geometry.Building.Kottwitz
open Endoscopy.LocalDuality (exists_factor_cocenterQuotient)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4500

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {hI : IsConnectedReductive I} {hG : IsConnectedReductive G}

theorem Adjoint.unique_source {P P' : HasseCharacters hI} {Q : HasseCharacters hG}
    {i : I ⟶ G} (h : P.Adjoint Q i) (h' : P'.Adjoint Q i)
    (hs : Function.Surjective (dualCentreShaMap hI hG i)) : P = P' := by
  have he : P.equiv = P'.equiv := by
    refine Equiv.ext fun a => DFunLike.ext _ _ fun b => ?_
    obtain ⟨c, rfl⟩ := hs b
    exact (h a c).symm.trans (h' a c)
  cases P
  cases P'
  cases he
  rfl

theorem Adjoint.unique_target {P : HasseCharacters hI} {Q Q' : HasseCharacters hG}
    {i : I ⟶ G} (h : P.Adjoint Q i) (h' : P.Adjoint Q' i)
    (hs : Function.Surjective (NumberFieldHasseKernel.map (F := F) i)) : Q = Q' := by
  have he : Q.equiv = Q'.equiv := by
    refine Equiv.ext fun a => DFunLike.ext _ _ fun b => ?_
    obtain ⟨c, rfl⟩ := hs a
    exact (h c b).trans (h' c b).symm
  cases Q
  cases Q'
  cases he
  rfl

variable (hI hG)

/-- Pull back the fixed torus pairing from a cocenter. -/
def viaCocenter (hG : IsConnectedReductive G) (hs : HasSimplyConnectedDerivedGroup G) :
    HasseCharacters hG :=
  let c := (nonempty_cocenter F G hG).some
  ofCocenter hG c hs (torus c.isTorus)

theorem viaCocenter_toTorus (hs : HasSimplyConnectedDerivedGroup G)
    (hT : IsTorus T.toGrp) (q : G ⟶ T.toGrp) :
    (viaCocenter hG hs).Adjoint (torus hT) q := by
  let c := (nonempty_cocenter F G hG).some
  have h := adjoint_cocenter hG c hs (torus c.isTorus)
  obtain ⟨D, d, hd, _⟩ := hs
  obtain ⟨p, hp⟩ := exists_factor_cocenterQuotient F hG hd c.quotient
    (by simpa only [hd.2] using c.isQuotient) c.isTorus hT q
  exact hp ▸ h.comp (torus_natural c.isTorus hT p)

theorem viaCocenter_natural (sI : HasSimplyConnectedDerivedGroup I)
    (sG : HasSimplyConnectedDerivedGroup G) (i : I ⟶ G) :
    (viaCocenter hI sI).Adjoint (viaCocenter hG sG) i := by
  let c := (nonempty_cocenter F G hG).some
  exact (viaCocenter_toTorus hI sI c.isTorus (i ≫ c.quotient)).cancel_right
    (viaCocenter_toTorus hG sG c.isTorus c.quotient)
    (bijective_dual_cocenter hG c sG).surjective

/-- The simultaneous choice for connected reductive groups, obtained by
descent from a z-extension. -/
def reductive (hG : IsConnectedReductive G) : HasseCharacters hG :=
  let z := (zExtensionExistence F G hG).some
  ofZExtension z (viaCocenter z.isZExtension.source_reductive z.isZExtension.derived_simplyConnected)

/-- The chosen pairing is natural for every morphism over the base field. -/
theorem naturality (i : I ⟶ G) : (reductive hI).Adjoint (reductive hG) i := by
  let z := (zExtensionExistence F I hI).some
  let t := (zExtensionExistence F G hG).some
  obtain ⟨w, r, s, hr, hs⟩ := zExtensionMorphismDomination F I G hI hG z t i
  have hz := (viaCocenter_natural w.isZExtension.source_reductive z.isZExtension.source_reductive
    w.isZExtension.derived_simplyConnected z.isZExtension.derived_simplyConnected r).comp
      (adjoint_zExtension z _)
  have ht := (viaCocenter_natural w.isZExtension.source_reductive t.isZExtension.source_reductive
    w.isZExtension.derived_simplyConnected t.isZExtension.derived_simplyConnected s).comp
      (adjoint_zExtension t _)
  rw [hr] at hz
  rw [hs] at ht
  exact ht.cancel_left hz (bijective_hasse_zExtension w).surjective

theorem reductive_torus (hT : IsTorus T.toGrp) :
    reductive hT.isConnectedReductive_of_fieldSplitting = torus hT := by
  let z := (zExtensionExistence F T.toGrp hT.isConnectedReductive_of_fieldSplitting).some
  exact (adjoint_zExtension z _).unique_target
    (viaCocenter_toTorus z.isZExtension.source_reductive
      z.isZExtension.derived_simplyConnected hT z.p) (bijective_hasse_zExtension z).surjective

/-- Once the torus pairings are fixed, every cocenter yields the same
pairing for a group with simply connected derived subgroup. -/
theorem reductive_cocenter (c : Cocenter F G) (hs : HasSimplyConnectedDerivedGroup G) :
    reductive hG = ofCocenter hG c hs (torus c.isTorus) := by
  have h := naturality hG c.isTorus.isConnectedReductive_of_fieldSplitting c.quotient
  rw [reductive_torus c.isTorus] at h
  exact h.unique_source (adjoint_cocenter hG c hs (torus c.isTorus))
    (bijective_dual_cocenter hG c hs).surjective

/-- Any z-extension can be used to compute the chosen pairing. -/
theorem reductive_zExtension (z : ZExtension G) :
    reductive hG = ofZExtension z (reductive z.isZExtension.source_reductive) :=
  (naturality z.isZExtension.source_reductive hG z.p).unique_target
    (adjoint_zExtension z _) (bijective_hasse_zExtension z).surjective

/-- A natural family of pointed pairings is determined by its values on tori. -/
theorem unique_extension
    (P : ∀ {H : GroupScheme (Spec (CommRingCat.of F))} (h : IsConnectedReductive H),
      HasseCharacters h)
    (hn : ∀ {A B : GroupScheme (Spec (CommRingCat.of F))} (hA : IsConnectedReductive A)
      (hB : IsConnectedReductive B) (f : A ⟶ B), (P hA).Adjoint (P hB) f)
    (ht : ∀ {S : CommGroupScheme (Spec (CommRingCat.of F))} (hS : IsTorus S.toGrp),
      P hS.isConnectedReductive_of_fieldSplitting = torus hS) :
    P hG = reductive hG := by
  obtain ⟨z⟩ := zExtensionExistence F G hG
  let hZ := z.isZExtension.source_reductive
  obtain ⟨c⟩ := nonempty_cocenter F z.H hZ
  have hq := hn hZ c.isTorus.isConnectedReductive_of_fieldSplitting c.quotient
  rw [ht c.isTorus, ← reductive_torus c.isTorus] at hq
  have hz := hn hZ hG z.p
  rw [hq.unique_source (naturality hZ _ c.quotient)
    (bijective_dual_cocenter hZ c z.isZExtension.derived_simplyConnected).surjective] at hz
  exact hz.unique_target (naturality hZ hG z.p) (bijective_hasse_zExtension z).surjective

end Langlands.Stabilization.TwistedElliptic.HasseCharacters
