import Langlands.Stabilization.TwistedElliptic.PeriodicityDescent
import Langlands.Stabilization.TwistedElliptic.PeriodicityOpen
import Langlands.GroupScheme.NormalSubgroupQuotientProof

/-! # Lifting small torus points modulo the original group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints Periodicity GeometricTransport Endoscopy.Weighted

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F]
  {G Q : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

namespace Enlargement.Inner.Model

variable {Y : P.Inner D} (N : Y.Model)

/-- The geometric composite from the enlarged torus to the quotient of the inner
group by `G` descends. Conjugation disappears in this quotient because the
conjugating elements themselves come from `G`. -/
theorem exists_torus_map [IsAffineHom Q.X.hom] {p : Y.B ⟶ Q}
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range N.j) p) :
    ∃ k : P.T.toGrp ⟶ Q, (bc).map k = (bc).map P.t ≫ Y.e.inv ≫ (bc).map p := by
  let b := (bc).map P.t ≫ Y.e.inv
  have hb (x : Geom P.T.toGrp) :
      geomIso Y.e (diagramExtensionPoints b x) = GaloisH1.onPoints P.t x := by
    change diagramExtensionPoints Y.e.hom (diagramExtensionPoints b x) = _
    rw [← geom_comp, show b ≫ Y.e.hom = (bc).map P.t by simp [b], geom_map]
  have hj (x : Geom G) : geomIso Y.e (GaloisH1.onPoints N.j x) =
      GaloisH1.onPoints P.j (geomIso D.groupIso x) := by
    rw [← geom_map N.j, ← geom_iso Y.e, ← geom_comp, N.embed, geom_comp, geom_map, geom_iso]
  have hker (x : Geom G) : GaloisH1.onPoints p (GaloisH1.onPoints N.j x) = 1 := by
    apply (mem_range_kernelι_iff p _).mp
    rw [hp.2.2.2]
    exact ⟨x, rfl⟩
  have he (σ : Gal F) (x : Geom P.T.toGrp) :
      diagramExtensionPoints (b ≫ (bc).map p) (σ • x) =
        σ • diagramExtensionPoints (b ≫ (bc).map p) x := by
    obtain ⟨u, hu⟩ := (geomIso D.groupIso).surjective (D.u σ)
    have h : σ • diagramExtensionPoints b x = GaloisH1.onPoints N.j u *
        diagramExtensionPoints b (σ • x) * (GaloisH1.onPoints N.j u)⁻¹ := by
      apply (geomIso Y.e).injective
      rw [Y.descent, hb, map_mul, map_mul, map_inv, hj, hu, hb, geom_smul]
    simp only [geom_comp b ((bc).map p), geom_map p]
    rw [← geom_smul, h, map_mul, map_mul,
      map_inv, hker, one_mul, inv_one, mul_one]
  obtain ⟨k, hk⟩ := descend P.maxT.1.isConnectedReductive_of_fieldSplitting (b ≫ (bc).map p) he
  exact ⟨k, hk.trans (Category.assoc _ _ _)⟩

/-- Agreement in the quotient implies that the two geometric adelic points
differ by a point of the original quasi-split group. -/
theorem difference_mem {p : Y.B ⟶ Q}
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range N.j) p)
    {k : P.T.toGrp ⟶ Q} (hk : (bc).map k = (bc).map P.t ≫ Y.e.inv ≫ (bc).map p)
    {t : Adelic.Points P.T 𝔸[F]} {g : AdelicGroupPoints F Y.B}
    (h : map F _ _ p g = map F _ _ k t) :
    Y.wide (Adelic.extend Y.B g) * (wideMap P.t (Adelic.extend P.T.toGrp t))⁻¹ ∈
      (wideMap P.j).range := by
  let a := wideMap P.t (Adelic.extend P.T.toGrp t)
  let w := Adelic.extend Y.B g * (wideTransport Y.e.inv a)⁻¹
  have hw : wideMap p w = 1 := by
    have hh := congrArg (Adelic.extend Q) h
    rw [extend_map, extend_map, ← wide_map k, hk, wide_comp, wide_comp, wide_map p,
      wide_map P.t] at hh
    unfold w
    rw [map_mul, map_inv, hh, mul_inv_cancel]
  have hm : w ∈ (SubgroupFunctor.range N.j).carrier _ := by
    rw [← hp.2.2.2, mem_range_kernelι_iff]
    exact hw
  obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp hm
  refine ⟨D.psiAdelic u, ?_⟩
  rw [← N.wide_embed, show wideMap N.j u = w from hu]
  unfold w
  rw [map_mul, map_inv, wide_eq_wideTransport, ← wide_comp Y.e.inv, Iso.inv_hom_id, wide_id]

include N in
/-- For every neighbourhood of `1` in the enlarged inner form, all sufficiently
small points of the enlarged torus trivial at infinity have a matching point in
that neighbourhood, also trivial at infinity. -/
theorem small_lift (hG : IsConnectedReductive G) {W : Set (AdelicGroupPoints F Y.B)}
    (hW : W ∈ 𝓝 1) :
    letI := P.maxT.1.isConnectedReductive_of_fieldSplitting.isAffineHom
    letI := Y.reductive.isAffineHom
    letI : IsAffine P.T.toGrp.X.left := isAffine_of_isAffineHom P.T.toGrp.X.hom
    letI : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
    ∀ᶠ t in 𝓝 (1 : Adelic.Points P.T 𝔸[F]), infinite F P.T.toGrp t = 1 →
      ∃ g ∈ W, infinite F Y.B g = 1 ∧
        Y.wide (Adelic.extend Y.B g) * (wideMap P.t (Adelic.extend P.T.toGrp t))⁻¹ ∈
          (wideMap P.j).range := by
  have := P.maxT.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := Y.reductive.isAffineHom
  have := Y.reductive.smooth
  have : IsAffine P.T.toGrp.X.left := isAffine_of_isAffineHom P.T.toGrp.X.hom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  obtain ⟨Q, p, hQ, hQa, hp⟩ := normalSubgroupQuotient F Y.B G N.j N.closed N.normal
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  obtain ⟨k, hk⟩ := N.exists_torus_map hp
  have hopen := adelic_open Y.reductive hG N.closed hp
  have hfin : Filter.Tendsto (fun g => ofFinite F Y.B (finite F Y.B g)) (𝓝 1) (𝓝 1) :=
    ((ofFinite F _).continuous.comp (finite F _).continuous).tendsto' _ _
      (by
        change ofFinite F Y.B (finite F Y.B 1) = 1
        rw [map_one, map_one])
  have hU := hopen.image_mem_nhds (hfin hW)
  rw [map_one] at hU
  have hcont : Filter.Tendsto (map F _ _ k) (𝓝 1) (𝓝 1) :=
    (map F _ _ k).continuous.tendsto' 1 1 (map_one (map F _ _ k))
  filter_upwards [hcont hU] with t ht
  intro hinf
  obtain ⟨g, hg, he⟩ := ht
  refine ⟨ofFinite F Y.B (finite F Y.B g), hg, infinite_ofFinite _ _ _,
    N.difference_mem hp hk ?_⟩
  rw [map_finitePart, he, ← map_finitePart]
  have hpart := infinitePart_mul_finitePart (G := P.T.toGrp) t
  rw [hinf, map_one, one_mul] at hpart
  rw [hpart]

end Enlargement.Inner.Model

end Langlands.Stabilization.TwistedElliptic
