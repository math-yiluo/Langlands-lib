import Langlands.Stabilization.TwistedElliptic.TorusAdjoint
import Langlands.Stabilization.TwistedElliptic.InnerCocenterOrder
import Langlands.Endoscopy.LocalDuality.CocenterInvariantProof

/-! # Hasse duality for the two maps into a cocenter -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Elliptic Singular Geometric.Descent.Parameter
open Langlands.Geometry.Building.Kottwitz
open Endoscopy.LocalDuality (cocenterClasses torusFundamental exists_factor_cocenterQuotient)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F]
  {G I D : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (hI : IsConnectedReductive I)

namespace HasseCharacters

variable (c : Cocenter F G) (hsc : HasSimplyConnectedDerivedGroup G)

include hsc in
theorem bijective_dual_cocenter : Function.Bijective
    (dualCentreShaMap hG c.isTorus.isConnectedReductive_of_fieldSplitting c.quotient) := by
  obtain ⟨D, d, hd, hs⟩ := hsc
  apply sha_bijective
  exact (cocenterClasses torusFundamental F (AlgebraicClosure F) G D hG d hd hs
    c.torus c.isTorus c.quotient (by simpa only [hd.2] using c.isQuotient)).1

/-- Pull the pairing on a cocenter back along the projection of a group
whose derived subgroup is simply connected. -/
def ofCocenter (hG : IsConnectedReductive G) (c : Cocenter F G)
    (hsc : HasSimplyConnectedDerivedGroup G)
    (P : HasseCharacters c.isTorus.isConnectedReductive_of_fieldSplitting) : HasseCharacters hG :=
  pull c.quotient P (cocenterHasseEquiv hG c hsc).bijective (bijective_dual_cocenter hG c hsc)

theorem adjoint_cocenter (P : HasseCharacters c.isTorus.isConnectedReductive_of_fieldSplitting) :
    (ofCocenter hG c hsc P).Adjoint P c.quotient :=
  adjoint_pull c.quotient (cocenterHasseEquiv hG c hsc).bijective
    (bijective_dual_cocenter hG c hsc) P

/-- Descend the pairing along the projection of a z-extension. -/
def ofZExtension (z : ZExtension G) (P : HasseCharacters z.isZExtension.source_reductive) :
    HasseCharacters z.isZExtension.target_reductive :=
  descend z.p P (bijective_hasse_zExtension z) (dualCentreShaMap_bijective_zExtension z)

theorem adjoint_zExtension (z : ZExtension G) (P : HasseCharacters z.isZExtension.source_reductive) :
    P.Adjoint (ofZExtension z P) z.p :=
  adjoint_descend z.p (bijective_hasse_zExtension z) (dualCentreShaMap_bijective_zExtension z) P

/-- For a given homomorphism to a torus one can choose compatible pointed
character bijections on the source and target. -/
theorem adjoint_torus_target (hT : IsTorus T.toGrp) (q : G ⟶ T.toGrp) :
    ∃ (P : HasseCharacters hG) (Q : HasseCharacters hT.isConnectedReductive_of_fieldSplitting),
      P.Adjoint Q q := by
  obtain ⟨z⟩ := zExtensionExistence F G hG
  have hZ := z.isZExtension.source_reductive
  have hs := z.isZExtension.derived_simplyConnected
  obtain ⟨c⟩ := nonempty_cocenter F z.H hZ
  obtain ⟨D, d, hd, _⟩ := hs
  obtain ⟨p, hp⟩ := exists_factor_cocenterQuotient F hZ hd c.quotient
    (by simpa only [hd.2] using c.isQuotient) c.isTorus hT (z.p ≫ q)
  obtain ⟨P, Q, h⟩ := torus_adjoint c.isTorus hT p
  let R := ofCocenter hZ c z.isZExtension.derived_simplyConnected P
  have hr : R.Adjoint Q (z.p ≫ q) := hp ▸
    (adjoint_cocenter hZ c z.isZExtension.derived_simplyConnected P).comp h
  exact ⟨ofZExtension z R, Q,
    hr.cancel_left (adjoint_zExtension z R) (bijective_hasse_zExtension z).surjective⟩

end HasseCharacters

/-- The two torus-target adjunctions of the singular elliptic multiplicity
formula hold for any morphism into a group with simply connected derived subgroup. -/
theorem cocenterHasseDuality (i : I ⟶ G) {d : D ⟶ G} (hd : IsDerivedSubgroup d)
    (hsc : IsSimplyConnected D) : CocenterHasseDuality hG hI i d := by
  intro T q hT hq
  let c : Cocenter F G := ⟨T, q, hT, by simpa only [hd.2] using hq⟩
  obtain ⟨P, Q, hp⟩ := HasseCharacters.adjoint_torus_target hI hT (i ≫ q)
  let R := HasseCharacters.ofCocenter hG c ⟨D, d, hd, hsc⟩ Q
  exact ⟨R.equiv, P.equiv, Q.equiv, finite_dualCentreSha hG, finite_dualCentreSha hI,
    finite_dualCentreSha _, R.neutral, P.neutral, Q.neutral,
    HasseCharacters.adjoint_cocenter hG c ⟨D, d, hd, hsc⟩ Q, hp⟩

/-- Compatible pairings for a given map into a group with simply connected derived subgroup. -/
theorem HasseCharacters.adjoint_of_simplyConnectedDerived (i : I ⟶ G)
    (hsc : HasSimplyConnectedDerivedGroup G) :
    ∃ (P : HasseCharacters hI) (Q : HasseCharacters hG), P.Adjoint Q i := by
  obtain ⟨D, d, hd, hs⟩ := hsc
  obtain ⟨U⟩ := HasseData.nonempty hd hs (cocenterHasseDuality hG hI i hd hs)
  exact ⟨⟨U.centralizer, U.duality.2.2.2.2.1⟩, ⟨U.ambient, U.duality.2.2.2.1⟩, U.naturality⟩

end Langlands.Stabilization.TwistedElliptic
