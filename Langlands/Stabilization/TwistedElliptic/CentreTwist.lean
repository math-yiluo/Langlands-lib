import Langlands.Stabilization.TwistedElliptic.FundamentalPairing
import Langlands.Stabilization.Elliptic.GlobalTateNakayamaClass
import Langlands.Stabilization.Elliptic.GaloisTransfer.CentreModels
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # The twist on the dual centre and its split lattice -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme GeometricRoot Elliptic Elliptic.GlobalTateNakayama
  Elliptic.GaloisTransfer Representation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)

local notation "K" => AlgebraicClosure F

/-- The image of the simply connected torus is stable under the twist. -/
theorem twistX_corootImage : (T.choice.corootImage K).map T.twistX.toLinearMap =
    T.choice.corootImage K := by
  obtain ⟨g⟩ := T.nonempty_geom
  rw [T.choice.corootImage_eq_corootSpan L.quasiSplit.isConnectedReductive g.isRootDatum]
  change Submodule.map _ (Submodule.span ℤ (Set.range g.P.coroot)) =
    Submodule.span ℤ (Set.range g.P.coroot)
  rw [Submodule.map_span, ← Set.range_comp]
  have h : T.twistX.toLinearMap ∘ g.P.coroot = g.P.coroot ∘ g.σ :=
    funext fun j => (g.coroot_σ j).symm
  rw [h, g.σ.surjective.range_comp]

/-- Pullback on the character module of the dual centre. -/
def centrePull : T.choice.atChoice K ≃ₗ[ℤ] T.choice.atChoice K :=
  Submodule.Quotient.equiv _ _ T.twistX T.twistX_corootImage

theorem centrePull_projection (ν : Adelic.X T.R.T) :
    T.centrePull (T.choice.projection K ν) = T.choice.projection K (T.twistX ν) := rfl

theorem centrePull_galois (σ : K ≃ₐ[F] K) (x : T.choice.atChoice K) :
    T.centrePull (centreAction T.choice σ x) = centreAction T.choice σ (T.centrePull x) := by
  obtain ⟨ν,rfl⟩ := (T.choice.corootImage K).mkQ_surjective x
  exact congrArg (T.choice.projection K)
    (cocharacterLattice.galoisRepresentation_postcompose F K (Additive.ofMul T.twistT.hom) σ ν).symm

abbrev CentreSplit := Coinvariants (centreAction T.choice) ⧸
  Submodule.torsion ℤ (Coinvariants (centreAction T.choice))

/-- The canonical projection through both quotients. -/
def centreSplitMap : T.choice.atChoice K →ₗ[ℤ] T.CentreSplit :=
  (Submodule.torsion ℤ _).mkQ.comp (Coinvariants.mk (centreAction T.choice))

/-- Action on the quotient of Galois coinvariants by torsion. -/
def splitPull : T.CentreSplit ≃ₗ[ℤ] T.CentreSplit :=
  let ρ := centreAction T.choice
  Submodule.Quotient.equiv _ _
    (coinvariantsTransport ρ ρ id Function.surjective_id T.centrePull.toAddEquiv T.centrePull_galois)
    (torsion_map_coinvariantsTransport ρ ρ id Function.surjective_id T.centrePull.toAddEquiv
      T.centrePull_galois)

theorem splitPull_apply (x : T.choice.atChoice K) :
    T.splitPull (T.centreSplitMap x) = T.centreSplitMap (T.centrePull x) := rfl

omit [NumberField F] in
theorem centreSplitMap_surjective : Function.Surjective T.centreSplitMap :=
  (Submodule.torsion ℤ _).mkQ_surjective.comp (Coinvariants.mk_surjective (centreAction T.choice))

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (D : TwistedInnerForm θ L)
  (hG : IsConnectedReductive G)

/-- Pairing transported along inner descent from the marked quasi-split form. -/
def innerPair : rationalCharacters G →ₗ[ℤ] Module.Dual ℤ (T.choice.atChoice K) :=
  (FundamentalPairing.pair T.choice).comp (MarkedCharacters.innerEquiv D hG).toIntLinearEquiv.toLinearMap

theorem innerPair_injective : Function.Injective (T.innerPair D hG) :=
  (FundamentalPairing.injective T.choice).comp (MarkedCharacters.innerEquiv D hG).injective

theorem innerPair_range (hx : MarkedCharacters.Extends L.quasiSplit.isConnectedReductive T.R.t)
    (f : Module.Dual ℤ (T.choice.atChoice K)) :
    f ∈ (T.innerPair D hG).range ↔ ∀ σ x, f (centreAction T.choice σ x) = f x := by
  rw [innerPair, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (MarkedCharacters.innerEquiv D hG).surjective)]
  exact FundamentalPairing.mem_range_iff T.choice hx f

theorem innerPair_adjoint (χ : rationalCharacters G) (x : T.choice.atChoice K) :
    T.innerPair D hG (characterRestrict θ.hom χ) x = T.innerPair D hG χ (T.centrePull x) := by
  obtain ⟨ν,rfl⟩ := (T.choice.corootImage K).mkQ_surjective x
  change FundamentalPairing.pair T.choice (MarkedCharacters.innerEquiv D hG
    (characterRestrict θ.hom χ)) (T.choice.projection K ν) = _
  rw [MarkedCharacters.innerEquiv_twist]
  exact FundamentalPairing.adjoint T.choice L.twist T.twistT T.restricts _ ν

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
