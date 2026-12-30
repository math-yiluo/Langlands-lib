import Langlands.Stabilization.TwistedElliptic.SpecialMeasureReduction
import Langlands.Stabilization.TwistedElliptic.SpecialSections
import Langlands.Stabilization.TwistedElliptic.InnerAction
import Langlands.Global.AdelicCoverTorusProductNhdsProof

/-! # Common projections from individual maps of central enlargements -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P U : Enlargement M R} {Q : Enlargement N S}

namespace Enlargement

/-- A change of auxiliary torus fixing the original group. -/
structure CentralMap (P : Enlargement M R) (Q : Enlargement N S) where
  hom : P.H ⟶ Q.H
  aux : P.Z.toGrp ⟶ Q.Z.toGrp
  onGroup : P.j ≫ hom = Q.j
  onTorus : P.z ≫ hom = aux ≫ Q.z
  surjective : Surjective aux.hom.hom.left
  connected : GeometricallyConnected aux.hom.hom.left

theorem CentralMap.aligned (f : CentralMap P Q) (x : WidePoints P.H) :
    Aligned P Q x (wideMap f.hom x) := by
  intro T v g h
  change (v ≫ x) * (g ≫ P.j.hom.hom)⁻¹ ∈ (SubgroupFunctor.range P.z).carrier T at h
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp h
  change (v ≫ x ≫ f.hom.hom.hom) * (g ≫ Q.j.hom.hom)⁻¹ ∈ (SubgroupFunctor.range Q.z).carrier T
  refine SubgroupFunctor.mem_range.mpr ⟨z ≫ f.aux.hom.hom, ?_⟩
  have hj : P.j.hom.hom ≫ f.hom.hom.hom = Q.j.hom.hom :=
    congrArg (fun i => i.hom.hom) f.onGroup
  have ht : P.z.hom.hom ≫ f.hom.hom.hom = f.aux.hom.hom ≫ Q.z.hom.hom :=
    congrArg (fun i => i.hom.hom) f.onTorus
  rw [Category.assoc, ← ht, ← Category.assoc, hz, MonObj.mul_comp, GrpObj.inv_comp,
    Category.assoc, Category.assoc, hj]

/-- An inner form of a central map, with the relative geometric properties
that give openness on adelic points. -/
structure InnerProjection (Y : P.Inner D) (Z : Q.Inner D) where
  base : CentralMap P Q
  hom : Y.B ⟶ Z.B
  smooth : Smooth hom.hom.hom.left
  surjective : Surjective hom.hom.hom.left
  connected : GeometricallyConnected hom.hom.hom.left
  jointKernel : ∃ (K : CommGroupScheme (Spec (CommRingCat.of F))) (k : K.toGrp ⟶ Y.B)
    (i : K.toGrp ⟶ P.H),
    IsTorus K.toGrp ∧ IsClosedSubgroup k ∧ SubgroupFunctor.range k ≤ center Y.B ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range k) hom ∧
      IsClosedSubgroup i ∧ SubgroupFunctor.range i ≤ center P.H ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) base.hom ∧
      SubgroupFunctor.range i ≤ SubgroupFunctor.range P.i ∧
      (GroupScheme.baseChange (toAlgebraicClosure F)).map k ≫ Y.e.hom =
        (GroupScheme.baseChange (toAlgebraicClosure F)).map i
  geometric : (GroupScheme.baseChange (toAlgebraicClosure F)).map hom ≫ Z.e.hom =
    Y.e.hom ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map base.hom
  compatible : ∀ c : AdelicGroupPoints F Y.B,
    Z.wide (extend Z.B (AdelicGroupPoints.map F Y.B Z.B hom c)) =
      wideMap base.hom (Y.wide (extend Y.B c))

namespace InnerProjection

variable {Y : P.Inner D} {Z : Q.Inner D} (f : InnerProjection Y Z)
  {a : P.Space D} {b : Q.Space D} {x : WidePoints P.H} {z : WidePoints Q.H}

theorem aligned (c : AdelicGroupPoints F Y.B) :
    Aligned P Q (Y.wide (extend Y.B c))
      (Z.wide (extend Z.B (AdelicGroupPoints.map F Y.B Z.B f.hom c))) := by
  rw [f.compatible]
  exact f.base.aligned _

/-- The projection on adelic points with its exact inverse-image subgroup. -/
def projection (hy : D.Identifies q r y) (h : Related D P Q y a b)
    (hx : Quotient.mk _ x = a.val) (hz : Quotient.mk _ z = b.val) :
    OpenProjection (Y.stabilizer x) (Z.stabilizer z) where
  hom := (AdelicGroupPoints.map F Y.B Z.B f.hom).toMonoidHom
  continuous := (AdelicGroupPoints.map F Y.B Z.B f.hom).continuous
  isOpenMap := by
    have := Y.reductive.isAffineHom
    have := Z.reductive.isAffineHom
    have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
    have : IsAffine Z.B.X.left := isAffine_of_isAffineHom Z.B.X.hom
    have := Y.reductive.smooth
    have := Z.reductive.smooth
    have := f.smooth
    have := f.surjective
    have := f.connected
    exact isOpenMap_adelic_postcomp (G := Y.B) (H := Z.B) f.hom.hom.hom
  comap := by
    ext c
    exact h.stabilizes hy hx hz (f.aligned c)

end InnerProjection

/-- Change the source by a comparison with identity conjugator. -/
theorem Related.change_source {a : P.Space D} {b : Q.Space D} {t : U.Space D}
    (h : Related D P Q y a b) (k : Related D U P 1 t a) : Related D U Q y t b := by
  intro w z hw hz T v g
  obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
  rw [h x z hx hz, k w x hw hx, map_one, MonObj.comp_one, one_mul]

end Enlargement

/-- Common refinement at the level of groups with their inner structures. -/
def SpecialCommonEnlargementStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R) (_hq : D.IsSpecialPoint q)
    {r : Geom L.group} {N : StableModel L r} {S : TorusResolution N.i}
    (Q : Enlargement N S) (y : Geom L.group) (_hy : D.Identifies q r y)
    (Y : P.Inner D) (Z : Q.Inner D),
    ∃ (U : Enlargement M R) (W : U.Inner D),
      Nonempty (Enlargement.InnerProjection W Y) ∧ Nonempty (Enlargement.InnerProjection W Z)

/-- Individual central quotient formula on the ambient group and the
transported stabilizer with one and the same fiber measure. -/
def SpecialProjectionKernelStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R)
    {r : Geom L.group} {N : StableModel L r} {S : TorusResolution N.i}
    (Q : Enlargement N S) (y : Geom L.group) (hy : D.Identifies q r y)
    (Y : P.Inner D) (Z : Q.Inner D) (f : Enlargement.InnerProjection Y Z)
    (a : P.Space D) (b : Q.Space D) (h : Enlargement.Related D P Q y a b)
    (x : WidePoints P.H) (z : WidePoints Q.H)
    (hx : Quotient.mk _ x = a.val) (hz : Quotient.mk _ z = b.val)
    (db : AdelicMeasure Y.B) (db' : AdelicMeasure Z.B)
    (m : Measure (Y.stabilizer x)) (m' : Measure (Z.stabilizer z)),
    IsConnectedTamagawa db → IsConnectedTamagawa db' → Y.IsTransport x m → Z.IsTransport z m' →
      (f.projection hy h hx hz).SameKernel db m db' m'

/-- Assemble the projections by putting connected and transported measures
on a third enlargement and using the individual formulas twice. -/
theorem specialEnlargementProjection_of_kernel
    (hc : SpecialCommonEnlargementStatement.{u}) (hk : SpecialProjectionKernelStatement.{u})
    (ht : ConnectedTamagawaStatement.{u}) (hs : SpecialTransportStatement.{u}) :
    SpecialEnlargementProjectionStatement.{u} := by
  intro F _ _ G hG θ L D q M R P hq r N S Q y hy
  obtain ⟨e, he, hend⟩ := Enlargement.Related.exists_equiv hG hy P Q
  refine ⟨e, he, hend, ?_⟩
  intro Y Z a x z hx hz db db' m m' hb hb' hm hm'
  obtain ⟨U, W, ⟨p⟩, ⟨s⟩⟩ := hc hG D P hq Q y hy Y Z
  have h1 : D.Identifies q q 1 := by
    obtain ⟨A, ha, hA⟩ := hq
    refine ⟨?_, A, A, ha, ha, hA, hA, fun σ => ?_⟩
    · rw [Endoscopy.TwistedSpace.conj, inv_one, Endoscopy.TwistedSpace.one_left,
        Endoscopy.TwistedSpace.right_one]
    · simp
  obtain ⟨t, hat, -⟩ := Enlargement.Related.exists_endpoint hG h1 U a
  have hta : Enlargement.Related D U P 1 t a := by simpa only [inv_one] using hat.symm
  have htb := ((he a (e a)).mpr rfl).change_source hta
  obtain ⟨w, hw⟩ := Quotient.exists_rep t.val
  have had := t.property w hw
  obtain ⟨dc, hdc, -⟩ := (ht W.reductive).2.2.2
  obtain ⟨dj, hdj, -⟩ := ((hs hG D U hq).2 W w had).2
  refine ⟨W.B, W.reductive, W.stabilizer w, p.projection h1 hta hw hx,
    s.projection hy htb hw hz, dc, dj, hdj.1, hdj.2.1,
    hk hG D U P 1 h1 W Y p t a hta w x hw hx dc db dj m hdc hb hdj hm,
    hk hG D U Q y hy W Z s t (e a) htb w z hw hz dc db' dj m' hdc hb' hdj hm', ?_⟩
  intro c a' b' ha' hb'
  obtain ⟨t', ht'⟩ := ((specialSpaceStatement hG D U hq).1.1 _).mp (admissible_acts W had c)
  have hta' := hta.translate (a' := t') (b' := a') h1 hw hx (p.aligned c) ht' ha'.symm
  have htb' := htb.translate (a' := t') (b' := b') hy hw hz (s.aligned c) ht' hb'.symm
  have hat' : Enlargement.Related D P U 1 a' t' := by simpa only [inv_one] using hta'.symm
  exact (he a' b').mp (htb'.change_source hat')

end Langlands.Stabilization.TwistedElliptic
