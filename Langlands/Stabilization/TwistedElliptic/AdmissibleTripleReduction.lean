import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleInputs
import Langlands.Stabilization.TwistedElliptic.SpecialIndex
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof

/-! # The comparison of elliptic admissible triples from its geometric inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

private theorem geom_conj (y p : Geom L.group) :
    (geomChart L.twist).conj y p = y⁻¹ * p * geomAut L.twist y := rfl

namespace EndoscopicTorus

variable {T S : EndoscopicTorus L} {x : Geom L.group} {w : T.Target ≃* S.Target}

/-- Multiplying a conjugator on the left by a point of the target torus changes neither
the conjugated torus nor the induced map of quotient tori. -/
theorem Carries.incl_mul (h : T.Carries S x w) (b : S.Points) :
    T.Carries S (S.incl b * x) w := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · obtain ⟨c, e, f, g⟩ := h.1 a
    refine ⟨c, ?_, ?_, g⟩
    · calc S.incl b * x * T.incl a * (S.incl b * x)⁻¹
            = S.incl b * (x * T.incl a * x⁻¹) * (S.incl b)⁻¹ := by group
        _ = S.incl c := by
          rw [e, ← map_inv, ← map_mul, ← map_mul, mul_comm b c, mul_assoc, mul_inv_cancel,
            mul_one]
    · calc S.incl b * x * T.incl (T.twist a) * (S.incl b * x)⁻¹
            = S.incl b * (x * T.incl (T.twist a) * x⁻¹) * (S.incl b)⁻¹ := by group
        _ = S.incl (S.twist c) := by
          rw [f, ← map_inv, ← map_mul, ← map_mul, mul_comm b, mul_assoc, mul_inv_cancel,
            mul_one]
  · obtain ⟨c, e, f, g⟩ := h.2 a
    refine ⟨c, ?_, ?_, g⟩
    · calc (S.incl b * x)⁻¹ * S.incl a * (S.incl b * x)⁻¹⁻¹
            = x⁻¹ * ((S.incl b)⁻¹ * S.incl a * S.incl b) * x⁻¹⁻¹ := by group
        _ = T.incl c := by
          rw [← map_inv, ← map_mul, ← map_mul, mul_comm b⁻¹ a, inv_mul_cancel_right, e]
    · calc (S.incl b * x)⁻¹ * S.incl (S.twist a) * (S.incl b * x)⁻¹⁻¹
            = x⁻¹ * ((S.incl b)⁻¹ * S.incl (S.twist a) * S.incl b) * x⁻¹⁻¹ := by group
        _ = T.incl (T.twist c) := by
          rw [← map_inv, ← map_mul, ← map_mul, mul_comm b⁻¹, inv_mul_cancel_right, f]

end EndoscopicTorus

variable [NumberField F]

namespace EllipticEndoscopy

variable {A B : EllipticEndoscopy L} {w : A.I.TorusMap B.I} {e : A.M.group ≅ B.M.group}

/-- A geometric conjugator `y` in a compatibility for `e` gives the displacement
`y⁻¹ σ(y)`, which acts on the marked torus of `B` by the discrepancy of `w`. -/
theorem compatible_discrepancy {y : Geom B.M.group}
    (hy : ∀ a, onPoints e.hom (A.M.incl a) = y * B.M.incl (w a) * y⁻¹) (σ : Gal F)
    (b : B.I.T.Target) :
    (y⁻¹ * (σ • y)) * B.M.incl b * (y⁻¹ * (σ • y))⁻¹ =
      B.M.incl (A.I.discrepancy B.I w σ b) := by
  have k : σ • onPoints e.hom (A.M.incl (w.symm (σ⁻¹ • b))) =
      onPoints e.hom (A.M.incl (σ • w.symm (σ⁻¹ • b))) := by
    rw [A.M.incl_smul, onPoints_smul]
  rw [hy, hy, smul_mul', smul_mul', smul_inv', ← B.M.incl_smul, w.apply_symm_apply,
    smul_inv_smul] at k
  change _ = B.M.incl (w (σ • w.symm (σ⁻¹ • b)))
  calc (y⁻¹ * (σ • y)) * B.M.incl b * (y⁻¹ * (σ • y))⁻¹
      = y⁻¹ * ((σ • y) * B.M.incl b * (σ • y)⁻¹) * y := by group
    _ = B.M.incl (w (σ • w.symm (σ⁻¹ • b))) := by rw [k]; group

/-- Elements of the Weyl group of the stable centralizer lie in the endoscopic Weyl group. -/
theorem centralWeyl_le (hw : EndoscopicWeylStatement.{u}) (A : EllipticEndoscopy L)
    (c : A.I.T.Target) {r : MulAut A.I.T.Target} (hr : r ∈ A.centralWeyl c) : r ∈ A.I.Weyl := by
  obtain ⟨z, -, hz⟩ := hr
  exact (((hw A.I.T A.geometric A.orbits).2 A.D.κ A.system).2.2 A.H r).mpr ⟨z, hz⟩

/-- If the action of `y⁻¹ σ(y)` on the marked torus lies in the Weyl group of the
stable centralizer of the marked point, then `y⁻¹ σ(y)` lies in that centralizer. -/
theorem displacement_mem (hm : AdmissibleTriple.MarkedTorusStatement.{u}) {y : Geom B.M.group}
    (hy : ∀ a, onPoints e.hom (A.M.incl a) = y * B.M.incl (w a) * y⁻¹) (c : B.I.T.Target)
    (σ : Gal F) (hd : A.I.discrepancy B.I w σ ∈ B.centralWeyl c) :
    y⁻¹ * (σ • y) ∈ B.stableGroup (B.M.incl c) := by
  obtain ⟨z, hz, hza⟩ := hd
  have hn := compatible_discrepancy hy σ
  have hc : ∀ a, (z⁻¹ * (y⁻¹ * (σ • y))) * B.M.incl a * (z⁻¹ * (y⁻¹ * (σ • y)))⁻¹ =
      B.M.incl a := by
    intro a
    calc (z⁻¹ * (y⁻¹ * (σ • y))) * B.M.incl a * (z⁻¹ * (y⁻¹ * (σ • y)))⁻¹
        = z⁻¹ * ((y⁻¹ * (σ • y)) * B.M.incl a * (y⁻¹ * (σ • y))⁻¹) * z := by group
      _ = z⁻¹ * (z * B.M.incl a * z⁻¹) * z := by rw [hn, ← hza]
      _ = B.M.incl a := by group
  obtain ⟨a, ha⟩ := (hm B).1 _ hc
  have hn' : y⁻¹ * (σ • y) = z * B.M.incl a := by rw [ha]; group
  rw [hn']
  exact Subgroup.mul_mem _ hz ((hm B).2.1 c a)

end EllipticEndoscopy

namespace AdmissibleTriple

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

set_option maxHeartbeats 1500000 in
/-- The second assertion: a conjugator of triples fixes the marked conorm, and every
compatibility of the marked tori has displacement in the stable centralizer. -/
theorem stableMarking_of_carries (ha : AmbientToriStatement.{u})
    (hy : AdmissibleTriple.WeylComparisonStatement.{u}) (hm : AdmissibleTriple.MarkedTorusStatement.{u})
    (hG : IsConnectedReductive G) (U V : AdmissibleTriple D) (x : Geom L.group)
    (w : U.A.I.TorusMap V.A.I) (h : U.Carries V x w) (e : U.A.M.group ≅ V.A.M.group)
    (he : U.A.Compatible V.A w e) : U.StableMarking V w e := by
  obtain ⟨hp, hx, -⟩ := h
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb⟩ := (ha U.A.E.torus V.A.E.torus U.A.geometric V.A.geometric).2 x⁻¹ w hx
    have hq : (geomChart L.twist).conj x U.pair.base.point = V.pair.base.point := by
      obtain ⟨C, hC, -⟩ := hp
      exact hC.1.1
    obtain ⟨t, ht, hc⟩ : V.A.E.torus.Represents (x⁻¹ * U.pair.base.point * x⁻¹⁻¹) (w U.c) :=
      hx.represents U.represents
    refine V.A.E.torus.represents_unique V.A.geometric
      ⟨t * (b⁻¹ * V.A.E.torus.twist b), ?_, ?_⟩ V.represents
    · rw [map_mul, map_inv] at hb
      have hθ : geomAut L.twist x = x * (V.A.E.torus.incl b)⁻¹ *
          geomAut L.twist (V.A.E.torus.incl b) := by
        have k : geomAut L.twist x = (geomAut L.twist (V.A.E.torus.incl b) *
            (geomAut L.twist x)⁻¹)⁻¹ * geomAut L.twist (V.A.E.torus.incl b) := by group
        rw [hb] at k
        rw [k]
        group
      rw [map_mul, ht, map_mul, map_inv, V.A.geometric.2.2.1, ← hq, geom_conj, hθ]
      group
    · rw [map_mul, map_mul, map_inv, V.A.E.torus.conorm_twist V.A.geometric, inv_mul_cancel,
        mul_one, hc]
  · obtain ⟨y, hy'⟩ := he
    exact ⟨y, hy', fun σ =>
      EllipticEndoscopy.displacement_mem hm hy' V.c σ (((hy hG U V x w hx).1 hp).2 σ)⟩

set_option maxHeartbeats 1500000 in
/-- A correspondence of the conorms is adjusted by an element `r` of the endoscopic Weyl
group so that it fixes the marked point and has discrepancy in the Weyl group of its stable
centralizer. -/
theorem corresponds_weyl (hw : EndoscopicWeylStatement.{u}) (hm : AdmissibleTriple.MarkedTorusStatement.{u})
    (U V : AdmissibleTriple D) (w : U.A.I.TorusMap V.A.I) (e : U.A.M.group ≅ V.A.M.group)
    (y : Geom V.A.M.group)
    (hy0 : ∀ a, onPoints e.hom (U.A.M.incl a) = y * V.A.M.incl (w a) * y⁻¹)
    (z : Geom V.A.M.group) (hz : z⁻¹ * V.A.M.incl V.c * z = y * V.A.M.incl (w U.c) * y⁻¹)
    (hσ : ∀ σ : Gal F, z * (σ • z)⁻¹ ∈ V.A.stableGroup (V.A.M.incl V.c)) :
    ∃ r : MulAut V.A.I.T.Target, r ∈ V.A.I.Weyl ∧ r (w U.c) = V.c ∧
      ∀ σ, U.A.I.discrepancy V.A.I (w.trans r) σ ∈ V.A.centralWeyl V.c := by
  have hm1 : (z * y) * V.A.M.incl (w U.c) * (z * y)⁻¹ = V.A.M.incl V.c := by
    calc (z * y) * V.A.M.incl (w U.c) * (z * y)⁻¹
        = z * (y * V.A.M.incl (w U.c) * y⁻¹) * z⁻¹ := by group
      _ = z * (z⁻¹ * V.A.M.incl V.c * z) * z⁻¹ := by rw [hz]
      _ = V.A.M.incl V.c := by group
  obtain ⟨h, hh, r, hr'⟩ := (hm V.A).2.2.2.2.2 V.c (w U.c) (z * y) hm1
  have hrc : r (w U.c) = V.c := by
    apply V.A.M.incl_injective
    have e1 : h * (z * y) * V.A.M.incl (w U.c) * (h * (z * y))⁻¹ =
        h * ((z * y) * V.A.M.incl (w U.c) * (z * y)⁻¹) * h⁻¹ := by group
    rw [← hr', e1, hm1, (hm V.A).2.2.1 _ h hh, mul_inv_cancel_right]
  have hrE : r ∈ V.A.I.Weyl :=
    (((hw V.A.I.T V.A.geometric V.A.orbits).2 V.A.D.κ V.A.system).2.2 V.A.H r).mpr
      ⟨h * (z * y), hr'⟩
  refine ⟨r, hrE, hrc, fun σ => ?_⟩
  have hy' : ∀ a, onPoints e.hom (U.A.M.incl a) =
      (z⁻¹ * h⁻¹) * V.A.M.incl ((w.trans r) a) * (z⁻¹ * h⁻¹)⁻¹ := by
    intro a
    rw [hy0 a]
    change _ = _ * V.A.M.incl (r (w a)) * _
    rw [← hr' (w a)]
    group
  refine ⟨(z⁻¹ * h⁻¹)⁻¹ * (σ • (z⁻¹ * h⁻¹)), ?_,
    EllipticEndoscopy.compatible_discrepancy hy' σ⟩
  have e2 : (z⁻¹ * h⁻¹)⁻¹ * (σ • (z⁻¹ * h⁻¹)) = h * (z * (σ • z)⁻¹) * (σ • h)⁻¹ := by
    rw [smul_mul', smul_inv', smul_inv']
    group
  rw [e2]
  have hs : σ • h ∈ V.A.stableGroup (V.A.M.incl V.c) := by
    have k := (hm V.A).2.2.2.1 σ _ h hh
    have hpt : σ • V.A.M.incl V.c = V.A.M.z D σ * V.A.M.incl V.c := by
      have k' := (V.A.M.rational_incl D V.c).mpr V.rational σ
      change (V.A.M.z D σ)⁻¹ * (σ • V.A.M.incl V.c) = V.A.M.incl V.c at k'
      rw [inv_mul_eq_iff_eq_mul] at k'
      exact k'
    rw [hpt, (hm V.A).2.2.2.2.1 _ _ (V.A.M.z_central D σ)] at k
    exact k
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hh (hσ σ)) (Subgroup.inv_mem _ hs)

set_option maxHeartbeats 1500000 in
/-- A conjugator of the tori whose map fixes the marked point is corrected, first to a
twist-fixed element and then by a torus point, into a conjugator of the special points. -/
theorem conj_of_conorm (ha : AmbientToriStatement.{u}) (U V : AdmissibleTriple D)
    (w : U.A.I.TorusMap V.A.I) (x0 : Geom L.group) (hx0 : U.A.I.T.Carries V.A.I.T x0 w)
    (hc : w U.c = V.c) : ∃ x : Geom L.group,
      (geomChart L.twist).conj x U.pair.base.point = V.pair.base.point ∧
        U.A.I.T.Carries V.A.I.T x⁻¹ w := by
  obtain ⟨b, hb⟩ := (ha U.A.I.T V.A.I.T U.A.good.2.1 V.A.good.2.1).2 x0 w hx0
  have hu := hx0.incl_mul b
  generalize V.A.I.T.incl b * x0 = u at hb hu
  obtain ⟨t1, ht1, hc1⟩ :=
    hu.represents (show U.A.I.T.Represents U.pair.base.point U.c from U.represents)
  obtain ⟨t2, ht2, hc2⟩ := (show V.A.I.T.Represents V.pair.base.point V.c from V.represents)
  obtain ⟨a, haa⟩ := (V.A.I.T.conorm_eq_iff V.A.good.2.1 t1 t2).mp
    (by rw [hc1, hc2]; exact hc)
  refine ⟨u⁻¹ * V.A.I.T.incl a, ?_, ?_⟩
  · rw [geom_conj] at haa ⊢
    rw [ht1, ht2] at haa
    rw [← haa, map_mul, map_inv, hb]
    group
  · have k := hu.incl_mul a⁻¹
    rw [map_inv] at k
    rw [mul_inv_rev, inv_inv]
    exact k

variable (hG : IsConnectedReductive G) (hr : EndoscopicRestrictionStatement.{u})
  (hn : TransportNaturalityStatement.{u})

include hG hr hn

set_option maxHeartbeats 1500000 in
/-- Characters of the pairs agree once those of the endoscopic data agree. -/
theorem pair_character (U V : AdmissibleTriple D) (x : Geom L.group) (w : U.A.I.TorusMap V.A.I)
    (C' : U.pair.base.R.ClassH0 ≃ₜ* V.pair.base.R.ClassH0) (C : U.A.I.Space ≃ₜ* V.A.I.Space)
    (hC' : U.pair.base.Transports V.pair.base x C') (hx : U.A.I.T.Carries V.A.I.T x⁻¹ w)
    (hC : U.A.I.Transports V.A.I w C) (hχ : ∀ z, V.A.D.character (C z) = U.A.D.character z) :
    ∀ s, V.pair.eval (C' s) = U.pair.eval s := by
  obtain ⟨la⟩ := (hr hG D U.pair.base U.elliptic).2 U.A U.alignment U.pair.character U.restricts
  obtain ⟨lb⟩ := (hr hG D V.pair.base V.elliptic).2 V.A V.alignment V.pair.character V.restricts
  have hsU := (((hr hG D U.pair.base U.elliptic).1 U.A.E.torus U.A.D.elliptic
    U.alignment.contains).2 U.alignment).2.1
  have hsV := (((hr hG D V.pair.base V.elliptic).1 V.A.E.torus V.A.D.elliptic
    V.alignment.contains).2 V.alignment).2.1
  intro s
  have k := hn hG U.pair.base V.pair.base U.A V.A U.alignment V.alignment la lb x C' w C hC' hx
    hC s
  calc V.pair.eval (C' s) = V.A.D.character (lb.toEndoscopic (C' s)) :=
        (V.A.factor_character V.alignment hsV lb V.restricts (C' s)).symm
    _ = V.A.D.character (C (la.toEndoscopic s)) := by rw [k]
    _ = U.A.D.character (la.toEndoscopic s) := hχ _
    _ = U.pair.eval s := U.A.factor_character U.alignment hsU la U.restricts s

set_option maxHeartbeats 1500000 in
/-- Characters of the endoscopic data agree once those of the pairs agree; this direction
uses that every adelic class of the pre-endoscopic torus comes from the special point. -/
theorem endoscopic_character (hc : PreCharacterStatement.{u}) (U V : AdmissibleTriple D)
    (x : Geom L.group) (w : U.A.I.TorusMap V.A.I)
    (C' : U.pair.base.R.ClassH0 ≃ₜ* V.pair.base.R.ClassH0) (C : U.A.I.Space ≃ₜ* V.A.I.Space)
    (hC' : U.pair.base.Transports V.pair.base x C') (hx : U.A.I.T.Carries V.A.I.T x⁻¹ w)
    (hC : U.A.I.Transports V.A.I w C) (hev : ∀ s, V.pair.eval (C' s) = U.pair.eval s) :
    ∀ z, V.A.D.character (C z) = U.A.D.character z := by
  obtain ⟨la⟩ := (hr hG D U.pair.base U.elliptic).2 U.A U.alignment U.pair.character U.restricts
  obtain ⟨lb⟩ := (hr hG D V.pair.base V.elliptic).2 V.A V.alignment V.pair.character V.restricts
  have hsU := (((hr hG D U.pair.base U.elliptic).1 U.A.E.torus U.A.D.elliptic
    U.alignment.contains).2 U.alignment).2.1
  have hsV := (((hr hG D V.pair.base V.elliptic).1 V.A.E.torus V.A.D.elliptic
    V.alignment.contains).2 V.alignment).2.1
  intro z
  obtain ⟨t, rfl⟩ := EndoscopicTorus.toPre_surjective U.A.D.torus adelicCoefficient
    (hc _ U.A.D.torus.torus U.A.D.anisotropic).1 z
  rw [← la.factor t]
  have k := hn hG U.pair.base V.pair.base U.A V.A U.alignment V.alignment la lb x C' w C hC' hx
    hC (U.alignment.toSpecial t)
  calc V.A.D.character (C (la.toEndoscopic (U.alignment.toSpecial t)))
      = V.A.D.character (lb.toEndoscopic (C' (U.alignment.toSpecial t))) := by rw [k]
    _ = V.pair.eval (C' (U.alignment.toSpecial t)) :=
        V.A.factor_character V.alignment hsV lb V.restricts _
    _ = U.pair.eval (U.alignment.toSpecial t) := hev _
    _ = U.A.D.character (la.toEndoscopic (U.alignment.toSpecial t)) :=
        (U.A.factor_character U.alignment hsU la U.restricts _).symm

set_option maxHeartbeats 1500000 in
/-- The first assertion: a conjugator of the pairs, corrected inside the stable centralizer
of the target point so that it also carries the tori, carries the triples. -/
theorem equivalent_of_pair (hp : SpecialPairsStatement.{u}) (hi : SpecialIndexStatement.{u})
    (ht : EndoscopicTransportStatement.{u}) (hw : EndoscopicWeylStatement.{u})
    (hc : PreCharacterStatement.{u}) (ha : AmbientToriStatement.{u})
    (hy : AdmissibleTriple.WeylComparisonStatement.{u}) (U V : AdmissibleTriple D)
    (h : U.pair.Equivalent V.pair) : U.Equivalent V := by
  obtain ⟨y, hy0⟩ := h
  have hq : (geomChart L.twist).conj y U.pair.base.point = V.pair.base.point := by
    obtain ⟨C, hC, -⟩ := hy0
    exact hC.1.1
  obtain ⟨g, hg, w, hT⟩ := (ha U.A.E.torus V.A.E.torus U.A.geometric V.A.geometric).1 _ _ y
    U.alignment.contains V.alignment.contains hq
  have hgc : V.pair.Carries V.pair g := ⟨_, (hi hG D V.pair.base).2.1 g hg, fun _ => rfl⟩
  have hx := AdmissiblePair.carries_mul hG hp hy0 hgc
  obtain ⟨hR, hd⟩ := (hy hG U V (y * g) w hT).1 hx
  have hRel : U.A.I.Related V.A.I w :=
    ⟨⟨_, hT⟩, hR, fun σ => EllipticEndoscopy.centralWeyl_le hw V.A V.c (hd σ)⟩
  obtain ⟨C, hC⟩ := ((ht U.A.I U.A.good).2 V.A.I V.A.good).1 w hRel
  obtain ⟨C', hC', hev⟩ := hx
  exact ⟨y * g, w, ⟨C', hC', hev⟩, hT, C, ⟨hRel, hC⟩,
    endoscopic_character hG hr hn hc U V (y * g) w C' C hC' hT ⟨hRel, hC⟩ hev⟩

set_option maxHeartbeats 1500000 in
/-- The third assertion: a correspondence of the conorms gives an equivalence of pairs. -/
theorem pair_equivalent_of_corresponds (hp : SpecialPairsStatement.{u})
    (ht : EndoscopicTransportStatement.{u}) (hw : EndoscopicWeylStatement.{u})
    (ha : AmbientToriStatement.{u}) (hm : AdmissibleTriple.MarkedTorusStatement.{u})
    (hy : AdmissibleTriple.WeylComparisonStatement.{u}) (U V : AdmissibleTriple D) (h : U.Corresponds V) :
    U.pair.Equivalent V.pair := by
  obtain ⟨w, hwc, e, ⟨y, hy0⟩, ⟨z, hz, hσ⟩⟩ := h
  obtain ⟨r, hrE, hrc, hd⟩ := corresponds_weyl hw hm U V w e y hy0 z (hz.trans (hy0 U.c)) hσ
  obtain ⟨x0, hx0⟩ := hwc.geometric
  obtain ⟨xr, hxr⟩ := ((hw V.A.I.T V.A.geometric V.A.orbits).2 V.A.D.κ V.A.system).2.1 hrE
  obtain ⟨x, hconj, hxc⟩ := conj_of_conorm ha U V (w.trans r) _ (hx0.trans hxr) hrc
  have hA := hwc.trans (V.A.carries_weyl ht r hrE) ht
  have hId := (hy hG U V x (w.trans r) hxc).2 hA hconj hd
  obtain ⟨C', hC'⟩ := ((hp hG D U.pair.base).2 V.pair.base x).1 hId
  obtain ⟨C, hC, hχ⟩ := hA
  exact ⟨x, C', hC', pair_character hG hr hn U V x (w.trans r) C' C hC' hxc hC hχ⟩

end AdmissibleTriple

/-- `AdmissibleTripleStatement` from the statements on special pairs, endoscopic
restriction, transport and Weyl groups, and the four geometric inputs of
`AdmissibleTripleInputs`. -/
theorem admissibleTriple_of_inputs (hp : SpecialPairsStatement.{u})
    (hi : SpecialIndexStatement.{u}) (hr : EndoscopicRestrictionStatement.{u})
    (ht : EndoscopicTransportStatement.{u}) (hw : EndoscopicWeylStatement.{u})
    (hc : PreCharacterStatement.{u}) (ha : AmbientToriStatement.{u})
    (hm : AdmissibleTriple.MarkedTorusStatement.{u}) (hy : AdmissibleTriple.WeylComparisonStatement.{u})
    (hn : TransportNaturalityStatement.{u}) : AdmissibleTripleStatement.{u} := by
  intro F _ _ L G hG θ D U V
  exact ⟨AdmissibleTriple.equivalent_of_pair hG hr hn hp hi ht hw hc ha hy U V,
    fun x w h e he => AdmissibleTriple.stableMarking_of_carries ha hy hm hG U V x w h e he,
    AdmissibleTriple.pair_equivalent_of_corresponds hG hr hn hp ht hw ha hm hy U V⟩

end Langlands.Stabilization.TwistedElliptic
