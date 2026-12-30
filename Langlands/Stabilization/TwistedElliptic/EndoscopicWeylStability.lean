import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportReduction
import Langlands.GroupScheme.Rational.RootSubgroupGaloisTransport

/-! # Galois stability of the endoscopic Weyl group from the paired root system -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus
open GroupScheme.GaloisPointComparison

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

local notation "K" => AlgebraicClosure F

namespace GeometricRoot

/-- The simultaneous Galois representation on the two lattices of a geometric root pair. -/
def galoisPair (S : CommGroupScheme (Spec (CommRingCat.of F))) :
    Representation ℤ (Gal F) (Ch S × Adelic.X S) :=
  (characterLattice.galoisRepresentation F K S).prod (Adelic.latticeAction S)

theorem galoisPair_apply (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (σ : Gal F) (p : Ch S × Adelic.X S) :
    galoisPair S σ p = (characterLattice.galoisRepresentation F K S σ p.1,
      Adelic.latticeAction S σ p.2) := rfl

theorem Stable.galoisPair_mem_iff {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {R : Pairs S} (hs : Stable R) (σ : Gal F) (p : Ch S × Adelic.X S) :
    galoisPair S σ p ∈ R ↔ p ∈ R := by
  refine ⟨fun h => ?_, hs σ p⟩
  have hp : galoisPair S σ⁻¹ (galoisPair S σ p) ∈ R := hs σ⁻¹ _ h
  rwa [(galoisPair S).inv_self_apply] at hp

end GeometricRoot

namespace EndoscopicTorus

private theorem descent_pair {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
    (T : CommGroupScheme B) (χ : characterLattice ((CommGroupScheme.baseChange b).obj T))
    (ν : cocharacterLattice ((CommGroupScheme.baseChange b).obj T))
    (U : Over S) (y : U ⟶ ((CommGroupScheme.baseChange b).obj T).X) :
    descentPoint b a ha T.toGrp U
      (y ≫ (CommGroupScheme.groupHom (characterLattice.transport b a ha T χ ≫
        cocharacterLattice.transport b a ha T ν)).hom.hom) =
      descentPoint b a ha T.toGrp U y ≫ (CommGroupScheme.groupHom (χ ≫ ν)).hom.hom := by
  let x := y ≫ (CommGroupScheme.groupHom (characterLattice.transport b a ha T χ)).hom.hom
  have h := cocharacterLattice.descentPoint_transport b a ha T ν U x
  dsimp only [x] at h
  rw [characterLattice.transport_points, MulEquiv.symm_apply_apply, Category.assoc,
    Category.assoc] at h
  exact h

private theorem conjugate_pair {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
    (T : CommGroupScheme B) (χ : characterLattice ((CommGroupScheme.baseChange b).obj T))
    (ν : cocharacterLattice ((CommGroupScheme.baseChange b).obj T))
    (U : Over S) (τ : (Over.map a).obj U ⟶ U)
    (e : (U ⟶ ((GroupScheme.baseChange b).obj T.toGrp).X) →
      (U ⟶ ((GroupScheme.baseChange b).obj T.toGrp).X))
    (he : ∀ y, descentPoint b a ha T.toGrp U (e y) = τ ≫ y)
    (y : U ⟶ ((GroupScheme.baseChange b).obj T.toGrp).X) :
    e y ≫ (CommGroupScheme.groupHom (characterLattice.transport b a ha T χ ≫
      cocharacterLattice.transport b a ha T ν)).hom.hom =
      e (y ≫ (CommGroupScheme.groupHom (χ ≫ ν)).hom.hom) := by
  apply descentPoint_injective b a ha T.toGrp U
  refine (descent_pair b a ha T χ ν U (e y)).trans ?_
  rw [he, he, Category.assoc]

local notation "bc" => CommGroupScheme.baseChange (algebraBaseMap F K)

private theorem atGeom_of_rational (G : CommGroupScheme (Spec (CommRingCat.of F)))
    (σ : Gal F) (f g : (bc).obj G ⟶ (bc).obj G)
    (e : (Over.mk (𝟙 _) ⟶ ((GroupScheme.baseChange (algebraBaseMap F K)).obj G.toGrp).X) →
      (Over.mk (𝟙 _) ⟶ ((GroupScheme.baseChange (algebraBaseMap F K)).obj G.toGrp).X))
    (h : ∀ y, σ • geomEquiv G.toGrp y = geomEquiv G.toGrp (e y))
    (hg : ∀ y, e y ≫ (CommGroupScheme.groupHom g).hom.hom =
      e (y ≫ (CommGroupScheme.groupHom f).hom.hom)) (x : Geom G.toGrp) :
    atGeom (CommGroupScheme.groupHom g) (σ • x) = σ • atGeom (CommGroupScheme.groupHom f) x := by
  obtain ⟨y, rfl⟩ := (geomEquiv G.toGrp).surjective x
  unfold atGeom
  rw [h, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, h]
  exact congrArg (geomEquiv G.toGrp) (hg y)

private theorem atGeom_pair_of_descent (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (σ : Gal F) (χ : characterLattice ((bc).obj S)) (ν : Adelic.X S) (x : Geom S.toGrp)
    (τ : (Over.map (galoisBaseMap F K σ)).obj (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _))
    (e : (Over.mk (𝟙 _) ⟶ ((GroupScheme.baseChange (algebraBaseMap F K)).obj S.toGrp).X) →
      (Over.mk (𝟙 _) ⟶ ((GroupScheme.baseChange (algebraBaseMap F K)).obj S.toGrp).X))
    (h : ∀ y, σ • geomEquiv S.toGrp y = geomEquiv S.toGrp (e y))
    (he : ∀ y, descentPoint (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
        S.toGrp (Over.mk (𝟙 _)) (e y) = τ ≫ y) :
    atGeom (CommGroupScheme.groupHom (characterLattice.transport (algebraBaseMap F K)
      (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) S χ ≫ cocharacterLattice.transport
      (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) S ν)) (σ • x) =
      σ • atGeom (CommGroupScheme.groupHom (χ ≫ ν)) x := by
  refine atGeom_of_rational S σ _ _ e h ?_ x
  exact conjugate_pair (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
    S χ ν (Over.mk (𝟙 _)) τ e he

/-- Simultaneously transforming both lattices conjugates the corresponding endomorphism
of the geometric torus points. -/
theorem atGeom_pair_galois (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (σ : Gal F) (χ : characterLattice ((bc).obj S)) (ν : Adelic.X S) (x : Geom S.toGrp) :
    atGeom (CommGroupScheme.groupHom
      (characterLattice.galoisRepresentation F K S σ χ ≫ Adelic.latticeAction S σ ν)) (σ • x) =
      σ • atGeom (CommGroupScheme.groupHom (χ ≫ ν)) x :=
  atGeom_pair_of_descent S σ χ ν x (galoisIdentityTestIso F K σ).hom
    (rationalConjugate F K S.toGrp σ)
    (fun y => (baseChangeCoeffEquiv_rationalConjugate F K S.toGrp σ y).symm)
    (descentPoint_rationalConjugate F K S.toGrp σ)

variable {T : EndoscopicTorus L}

theorem Reflects.galois {p : Ch T.coinv × Adelic.X T.coinv} {r : MulAut T.Target}
    (hr : T.Reflects p r) (σ : Gal F) :
    T.Reflects (galoisPair T.coinv σ p) (T.gal σ * r * (T.gal σ)⁻¹) := by
  rw [galoisPair_apply]
  intro a
  change σ • r (σ⁻¹ • a) = a / _
  have h := atGeom_pair_galois T.coinv σ p.1 p.2 (σ⁻¹ • a)
  rw [smul_inv_smul] at h
  rw [hr, smul_div', smul_inv_smul, h]

/-- Stability of the pairs alone implies stability of the subgroup generated by reflections. -/
theorem endoWeyl_stable_of_pairs {κ : T.DualPoint} (hs : Stable (T.endoPairs κ))
    (σ : Gal F) {r : MulAut T.Target} (hr : r ∈ T.endoWeyl κ) :
    T.gal σ * r * (T.gal σ)⁻¹ ∈ T.endoWeyl κ := by
  have hle : T.endoWeyl κ ≤ (T.endoWeyl κ).comap (MulAut.conj (T.gal σ)).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro w ⟨p, hp, hw⟩
    exact Subgroup.subset_closure ⟨_, (hs.galoisPair_mem_iff σ p).mpr hp, hw.galois σ⟩
  exact hle hr

end EndoscopicTorus

/-- The Weyl comparison and the intrinsic root system suffice to relate the index to itself. -/
theorem PreIndex.related_of_mem_weyl_of_comparison [NumberField F] {I : PreIndex L}
    (hW : EndoscopicWeylStatement.{u}) (hI : I.Good) {w : I.TorusMap I} (hw : w ∈ I.Weyl) :
    I.Related I w := by
  obtain ⟨_, hg, ho, hs⟩ := hI
  have hc : I.T.Comparison I.κ := (hW I.T hg ho).2 I.κ hs
  refine ⟨hc.2.1 hw, PreIndex.matchesRoots_of_mem_weyl hs.1 hw, fun σ => ?_⟩
  exact mul_mem hw (endoWeyl_stable_of_pairs hs.2.1 σ (inv_mem hw))

/-- Transport requires only the Weyl comparison and the six inputs of the transport reduction. -/
theorem endoscopicTransport_of_comparison (hW : EndoscopicWeylStatement.{u})
    (h3 : LiftStatement.{u}) (h4 : CorrectionStatement.{u}) (h5 : InducedStatement.{u})
    (h6 : CompositionStatement.{u}) (h7 : WeylTrivialStatement.{u}) (h8 : ContinuityStatement.{u}) :
    EndoscopicTransportStatement.{u} :=
  endoscopicTransport_of_related
    (fun _ hI _ hw => PreIndex.related_of_mem_weyl_of_comparison hW hI hw) h3 h4 h5 h6 h7 h8

end Langlands.Stabilization.TwistedElliptic
