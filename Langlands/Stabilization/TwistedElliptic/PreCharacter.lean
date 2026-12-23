import Langlands.Stabilization.TwistedElliptic.PreTorus
import Langlands.Stabilization.TwistedElliptic.EndoscopicSpace

/-! # Descent of the endoscopic character -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative Representation
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.LocalDuality GeometricRoot Adelic EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The two further properties of global Tate–Nakayama used in character descent. -/
def PreCharacterStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus U.toGrp → IsAnisotropic U.toGrp →
    CoeffComplex.VanishesTwo (Gal F) (Classes U) ∧
    ∀ (V : CommGroupScheme (Spec (CommRingCat.of F))) (f : U.toGrp ⟶ V.toGrp),
      IsTorus V.toGrp → IsAnisotropic V.toGrp →
      ∀ ν c, TateImage U ν c → TateImage V (ν ≫ geomTorusMap f)
        (mapContinuousH1Hom (classMap f) (classMap_action f) c)

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

theorem Adelic.exists_tateImage (h : GeometricCharacterStatement.{u})
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (ht : IsTorus U.toGrp)
    (ha : IsAnisotropic U.toGrp) (c : First U) : ∃ ν, TateImage U ν c := by
  obtain ⟨e,he,_⟩ := (h U ht ha).2
  obtain ⟨ν,hν⟩ := Coinvariants.mk_surjective (latticeAction U) (e.symm c).toAdd
  refine ⟨ν, (he _ _).mp ?_⟩
  exact (congrArg e (congrArg ofAdd hν)).trans (e.apply_symm_apply c)

namespace EndoscopicTorus

variable {T : EndoscopicTorus L} {κ : T.DualPoint} (P : T.PreTorus κ)

def preTopology : GroupTopology (preClasses P).H0 := GroupTopology.coinduced (preEdge P)

instance preSpace : TopologicalSpace (preClasses P).H0 := (preTopology P).toTopologicalSpace

instance preTopologicalGroup : IsTopologicalGroup (preClasses P).H0 :=
  (preTopology P).toIsTopologicalGroup

abbrev PreDual := PontryaginDual (preClasses P).H0

end EndoscopicTorus

namespace EndoscopicPair

variable (E : EndoscopicPair L) {κ : E.torus.DualPoint} (P : E.torus.PreTorus κ)

/-- The character of the pair factors through the pre-endoscopic complex. -/
def Descends (ψ : PreDual P) : Prop := ∀ x, ψ (toPre P x) = E.character x

theorem pre_trivial (hi : E.Induces κ) (hE : E.Elliptic) (ha : IsAnisotropic P.A.toGrp)
    (hc : GeometricCharacterStatement.{u}) (ht : PreCharacterStatement.{u})
    (c : First P.A) : E.character (E.torus.fromFixed (preFirst P c)) = 1 := by
  obtain ⟨ν,hν⟩ := Adelic.exists_tateImage hc P.A P.torus ha c
  have hf := (ht P.A P.torus ha).2 E.torus.Usc P.i E.torus.torusUsc hE ν c hν
  have he := (hi _ _ hf).symm.trans (pre_value P ν)
  exact Subtype.ext (congrArg Units.val he)

set_option maxHeartbeats 750000 in
theorem descend_exists (hi : E.Induces κ) (hE : E.Elliptic) (ha : IsAnisotropic P.A.toGrp)
    (hd : AdelicCoefficientStatement.{u}) (hc : GeometricCharacterStatement.{u})
    (ht : PreCharacterStatement.{u}) : ∃! ψ, E.Descends P ψ := by
  have hs := toPre_surjective P hd (ht P.A P.torus ha).1
  refine descendCharacter E.torus.R.tori.classEdge (preEdge P) (toPre P) hs (fun _ => rfl)
    E.character.toMonoidHom ?_ ?_
  · exact E.character.continuous.comp (GroupTopology.coinduced_continuous _)
  · intro x hx
    obtain ⟨c,rfl⟩ := (toPre_exact P x).mp hx
    exact E.pre_trivial P hi hE ha hc ht c

/-- A realization of the pair's character on the abelianized complex of `K` and `G`. -/
structure Descent where
  elliptic : E.Elliptic
  κ : E.torus.DualPoint
  induces : E.Induces κ
  torus : E.torus.PreTorus κ
  anisotropic : IsAnisotropic torus.A.toGrp
  character : PreDual torus
  descends : E.Descends torus character

theorem descent_exists (hE : E.Elliptic) (hd : AdelicCoefficientStatement.{u})
    (hc : GeometricCharacterStatement.{u}) (hr : EndoscopicRootsStatement.{u})
    (hp : PreTorusStatement.{u}) (ht : PreCharacterStatement.{u}) : Nonempty E.Descent := by
  let κ := E.kappaBar hc hE
  have hi : E.Induces κ := (E.induces_iff hc hE κ).mpr rfl
  obtain ⟨⟨P⟩,ha,_⟩ := E.torus.preTorus_properties κ hr hp hE
  obtain ⟨ψ,hψ,_⟩ := E.descend_exists P hi hE (ha P) hd hc ht
  exact ⟨⟨hE,κ,hi,P,ha P,ψ,hψ⟩⟩

end EndoscopicPair

end Langlands.Stabilization.TwistedElliptic
