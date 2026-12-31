import Langlands.Stabilization.TwistedElliptic.MarkingData
import Langlands.Stabilization.TwistedElliptic.PreTorusProof
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Pullback of the character for a new marking -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus Adelic TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

theorem EndoscopicTorus.continuous_toPre {T : EndoscopicTorus L} {κ : T.DualPoint}
    (P : T.PreTorus κ) : Continuous (toPre P) := by
  let t : GroupTopology T.R.ClassH0 := ⟨TopologicalSpace.induced (toPre P) inferInstance,
    isTopologicalGroup_induced (toPre P)⟩
  apply continuous_iff_le_induced.mpr
  change T.R.tori.classTopology.toTopologicalSpace ≤ t.toTopologicalSpace
  apply GroupTopology.toTopologicalSpace_le.mpr
  apply sInf_le
  apply continuous_iff_coinduced_le.mp
  apply continuous_induced_rng.mpr
  exact GroupTopology.coinduced_continuous (preEdge P)

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L) {I : PreIndex L} {w : I.TorusMap A.I}

theorem central_of_related (hw : I.Related A.I w) (x : I.T.Points)
    (hx : IsCentralPoint (I.T.incl x)) : IsCentralPoint (A.M.incl (w (I.T.conorm x))) := by
  obtain ⟨g,hg⟩ := hw.1
  obtain ⟨z,hz,_,he⟩ := hg.1 x
  rw [← (commute_of_mem_center hx g).eq, mul_inv_cancel_right] at hz
  rw [he]
  exact A.H.central z (hz ▸ hx)

end EllipticEndoscopy

/-- Use the pullback of the character on the pre-endoscopic complex and realize the new
pair in the same group with the prescribed embedding. -/
theorem occursOfMarkedIndex (hc : GeometricCharacterStatement.{u})
    (hp : PreCharacterStatement.{u}) (he : EndoscopicTransportStatement.{u})
    (hf : FixedTateTransportStatement.{u}) (A : EllipticEndoscopy L)
    {U : CommGroupScheme (Spec (CommRingCat.of F))} (i : U.toGrp ⟶ A.M.group)
    (hi : A.EllipticTorus i) (hm : A.HasMarkedIndex i) : A.Occurs i := by
  obtain ⟨I,w,hI,hw,⟨b,hb⟩,f,hr,y,hy⟩ := hm
  obtain ⟨C,hC⟩ := ((he I hI).2 A.I A.good).1 w hw
  let ψ : PreDual I.P :=
    { toMonoidHom := A.D.character.toMonoidHom.comp C.toMulEquiv.toMonoidHom
      continuous_toFun := A.D.character.continuous.comp C.continuous }
  let E : EndoscopicPair L := ⟨I.T,
    { toMonoidHom := ψ.toMonoidHom.comp (toPre I.P)
      continuous_toFun := ψ.continuous.comp (continuous_toPre I.P) }⟩
  have hind : E.Induces I.κ := by
    intro ν c hν
    obtain ⟨ν',hν',hκ⟩ := hb ν
    let d := A.I.T.tateEquiv hc A.good.1 (coinvariant A.I.T.Usc (ofAdd ν'))
    have hd : TateImage A.I.T.Usc ν' d := (A.I.T.tateEquiv_iff hc A.good.1 ν' d).mp rfl
    have hh := hf hc hp I A.I hI A.good w C ⟨hw,hC⟩ b ν ν' hν' c d hν hd
    change I.κ.val (ofAdd ν) = Circle.toUnits (A.D.character (C (toPre I.P (I.T.fromFixed c))))
    rw [hh, hκ]
    refine Eq.trans ?_ (congrArg Circle.toUnits (A.D.descends (A.E.torus.fromFixed d)).symm)
    exact A.D.induces ν' d hd
  have ha := (preTorus I.T.Usc (I.T.preLattice I.κ) I.T.torusUsc hI.1
    (fun σ _ => I.T.preLattice_stable I.κ hI.2.2.2 σ)).2.1 I.P
  let D : E.Descent := ⟨hI.1,I.κ,hind,I.P,ha,ψ,fun _ => rfl⟩
  let H : I.T.Realization I.κ :=
    { group := A.M.group
      quasiSplit := A.H.quasiSplit
      i := f.hom ≫ i
      maximal := IsMaximalTorus.iso_comp f hi.1
      roots := hr
      central := by
        intro x hx
        have hz := A.central_of_related hw x hx
        rw [hy, ← (commute_of_mem_center hz y).eq, mul_inv_cancel_right]
        exact hz }
  let B : EllipticEndoscopy L := ⟨E,D,hI.2.1,hI.2.2.1,hI.2.2.2,H⟩
  refine ⟨B,w,⟨C,⟨hw,hC⟩,fun _ => rfl⟩,Iso.refl A.M.group,⟨y,?_⟩,f,?_⟩
  · intro a
    exact (Category.comp_id (B.M.incl a)).trans (hy a)
  · exact Category.comp_id (f.hom ≫ i)

theorem markedTorusReduction : MarkedTorusReductionStatement.{u} := by
  intro ht hc hp he hm hf F _ _ L A U i hi
  exact occursOfMarkedIndex hc hp he hf A i hi (hm ht he A U i hi)

end Langlands.Stabilization.TwistedElliptic
