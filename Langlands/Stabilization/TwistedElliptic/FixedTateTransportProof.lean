import Langlands.Stabilization.TwistedElliptic.FixedTateClasses

/-! # The fixed-torus arrows on matching Tate classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus Adelic TorusResolution
open Endoscopy Endoscopy.LocalDuality Endoscopy.TwistedConjugacy

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace FixedTate

/-- On a middle cocycle, the two identities for a homotopy give a boundary
with trivial degree minus one component in the middle group. -/
theorem compare_middle {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [CommGroup M]
    [MulDistribMulAction Γ M] {D E : CoeffComplex Γ} (φ : D.Transport E)
    (p : M → D.B) (q : M → E.B) (h : M →* E.A)
    (hp : ∀ m, φ.b (p m) = q m * E.f (h m))
    (hq : ∀ σ m, E.α σ (h m) = h (σ • m) * φ.U σ (p m))
    (z : Cocycle Γ M) (hz : IsLocallyConstant z.val)
    (x : D.cycles) (y : E.cycles)
    (hx : x.val = (1,fun σ => p (z.val σ),1)) (hy : y.val = (1,fun σ => q (z.val σ),1)) :
    φ.onH0 (D.classOf x) = E.classOf y := by
  rw [φ.onH0_classOf]
  apply QuotientGroup.eq_iff_div_mem.mpr
  let u : LocallyConstant Γ E.A := ⟨fun σ => h (z.val σ),hz.comp h⟩
  refine ⟨(u,1),?_⟩
  change E.boundary (u,1) = φ.triples x.val / y.val
  rw [hx,hy]
  refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun σ => ?_) ?_)
  · change E.α t.1 (h (z.val t.2)) * h (z.val t.1) / h (z.val (t.1 * t.2)) =
      φ.a 1 * φ.U t.1 (p (z.val t.2)) * φ.W t.1 t.2 1 / 1
    rw [hq, z.property, map_mul, map_one, map_one, mul_one, one_mul, div_one]
    apply div_eq_iff_eq_mul.mpr
    ac_rfl
  · change E.f (h (z.val σ)) * E.β σ 1 / 1 = φ.b (p (z.val σ)) * φ.V σ 1 / q (z.val σ)
    rw [hp, map_one, map_one, mul_one, mul_one, div_one, mul_div_cancel_left]
  · change E.g 1 = φ.c 1 / 1
    rw [map_one, map_one, div_one]

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

theorem middle_class (I : PreIndex L) (p : S.toGrp ⟶ I.T.Usc.toGrp)
    (z : Cocycle (Gal F) (Classes S)) (hz : IsLocallyConstant z.val) :
    ∃ x : (preClasses I.P).cycles,
      x.val = (1,fun σ => classMap I.T.j (classMap p (z.val σ)),1) ∧
      toPre I.P (I.T.fromFixed (mapContinuousH1Hom (classMap p) (classMap_action p) (lcClass z hz))) =
        (preClasses I.P).classOf x := by
  change ∃ x : (preClasses I.P).cycles, _ ∧
    toPre I.P (I.T.R.tori.classes.fromH1 (classMap I.T.j) (classMap_action I.T.j) I.T.classMap_zero
      (lcClass (mapCocycle (classMap p) (classMap_action p) z) (hz.comp _))) = _
  rw [CoeffComplex.fromH1_lcClass]
  let inc := I.T.R.tori.classes.inclusion (classMap (I.P.i ≫ I.T.j)) (classMap_action (I.P.i ≫ I.T.j))
    (pre_zero I.P) I.T.trivial_classes
  let v := I.T.R.tori.classes.middleCycle (classMap I.T.j) (classMap_action I.T.j)
    I.T.classMap_zero (mapCocycle (classMap p) (classMap_action p) z) (hz.comp _)
  exact ⟨inc.cycles v,rfl,rfl⟩

theorem compare_from_common {I J : PreIndex L} {w : I.TorusMap J} (b : I.Lift J w)
    (B : b.Correction) (φ : (preClasses I.P).Transport (preClasses J.P)) (hφ : b.Induces B φ)
    (p : S.toGrp ⟶ I.T.Usc.toGrp) (q : S.toGrp ⟶ J.T.Usc.toGrp)
    (k : geometric S ⟶ geometric J.P.A)
    (hk : geomTorusMap p ≫ move b = geomTorusMap q ≫ geomTorusMap J.T.j + k ≫ step J)
    (hk' : ∀ σ, conjugate σ k = k + geomTorusMap p ≫ correction b B σ)
    (t : First S) :
    φ.onH0 (toPre I.P (I.T.fromFixed (mapContinuousH1Hom (classMap p) (classMap_action p) t))) =
      toPre J.P (J.T.fromFixed (mapContinuousH1Hom (classMap q) (classMap_action q) t)) := by
  obtain ⟨z,hz,h⟩ := t.property
  rw [← (Subtype.ext h : lcClass z hz = t)]
  obtain ⟨x,hx,hx'⟩ := middle_class I p z hz
  obtain ⟨y,hy,hy'⟩ := middle_class J q z hz
  rw [hx',hy']
  exact compare_middle (M := Classes S) φ (fun m => classMap I.T.j (classMap p m))
    (fun m => classMap J.T.j (classMap q m)) (onClasses k)
    (first_identity b B φ hφ p q k hk) (second_identity b B φ hφ p k hk') z hz x y hx hy

theorem image_eq (hc : GeometricCharacterStatement.{u}) (hp : PreCharacterStatement.{u})
    (hS : IsTorus S.toGrp) (ha : IsAnisotropic S.toGrp) (x : X S) (t : First S)
    (ht : TateImage S x t) (I : PreIndex L) (hI : I.Good) (p : S.toGrp ⟶ I.T.Usc.toGrp)
    (ν : X I.T.Usc) (hν : x ≫ geomTorusMap p = ν) (c : First I.T.Usc) (h : TateImage I.T.Usc ν c) :
    c = mapContinuousH1Hom (classMap p) (classMap_action p) t := by
  have hq := (hp S hS ha).2 I.T.Usc p I.T.torusUsc hI.1 x t ht
  rw [hν] at hq
  exact ((I.T.tateEquiv_iff hc hI.1 ν c).mpr h).symm.trans
    ((I.T.tateEquiv_iff hc hI.1 ν _).mpr hq)

end FixedTate

open FixedTate

/-- A matching pair of cocharacters lifts to one anisotropic torus. Functoriality of
its Tate class and the cochain homotopy give the asserted comparison. -/
theorem fixedTateTransport : FixedTateTransportStatement.{u} := by
  intro hc hp F _ _ L I J hI hJ w C hC b ν ν' hν c d hc' hd
  obtain ⟨B⟩ := (hC.2.2 b).1
  obtain ⟨φ,hφ⟩ := ((hC.2.2 b).2 B).1
  obtain ⟨S,p,q,x,k,hS,ha,hx,hx',hk,hk'⟩ := common b B hI hJ ν ν' hν
  obtain ⟨e,he,-⟩ := (hc S hS ha).2
  let t := e (coinvariant S (ofAdd x))
  have ht : TateImage S x t := (he x t).mp rfl
  rw [image_eq hc hp hS ha x t ht I hI p ν hx c hc',
    image_eq hc hp hS ha x t ht J hJ q ν' hx' d hd, ← ((hC.2.2 b).2 B).2 φ hφ]
  exact compare_from_common b B φ hφ p q k hk hk' t

end Langlands.Stabilization.TwistedElliptic
