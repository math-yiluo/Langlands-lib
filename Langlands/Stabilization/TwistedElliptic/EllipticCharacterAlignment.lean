import Langlands.Stabilization.TwistedElliptic.OrbitalNeutralComparison
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.GroupScheme.Absolute.BorelPairConjugacyProof
import Langlands.GroupScheme.Absolute.WeylBorelSimplyTransitiveProof
import Langlands.GroupScheme.Derived.RelativeMaximalTorusProduct
import Langlands.GroupScheme.QuasiSemisimpleFixedProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # Geometric alignment of tori in twisted centralizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EllipticCharacters

open GroupScheme Centralizer Endoscopy.SimultaneousTransfer

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

section Geometric

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G B B' C : GroupScheme (Spec (CommRingCat.of k))}
  {T T' S : CommGroupScheme (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] in
/-- If `Int(x)` carries one invariant subgroup to the other, so does the
inner automorphism obtained by twisting the conjugation on both sides. -/
private theorem transport_range {i : B ⟶ G} {i' : B' ⟶ G} {a b : G ≅ G}
    (hi : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i)
    (hi' : SubgroupFunctor.range (i' ≫ b.hom) = SubgroupFunctor.range i')
    {x y : rationalPoints G}
    (he : (G.innerIso x).hom ≫ b.hom = a.hom ≫ (G.innerIso y).hom)
    (hx : x • SubgroupFunctor.range i = SubgroupFunctor.range i') :
    y • SubgroupFunctor.range i = x • SubgroupFunctor.range i := by
  rw [hx, SubgroupFunctor.basePoint_smul_range]
  rw [SubgroupFunctor.basePoint_smul_range] at hx
  have h := SubgroupFunctor.range_comp_eq_of_range_eq _ _ b.hom hx
  rw [Category.assoc, he, ← Category.assoc,
    SubgroupFunctor.range_comp_eq_of_range_eq _ _ _ hi, hi'] at h
  exact h

/-- For automorphisms differing by an inner automorphism, a conjugation
of preserved pairs intertwines their actions on the pair tori. -/
private theorem intertwine (hG : IsConnectedReductive G) (a b : G ≅ G)
    (d : rationalPoints G) (hd : b.hom = a.hom ≫ (G.innerIso d).hom)
    {i : B ⟶ G} {t : T.toGrp ⟶ G} {i' : B' ⟶ G} {t' : T'.toGrp ⟶ G}
    (h : IsBorelPair i t) (h' : IsBorelPair i' t')
    (hi : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i)
    (ht : SubgroupFunctor.range (t ≫ a.hom) = SubgroupFunctor.range t)
    (hi' : SubgroupFunctor.range (i' ≫ b.hom) = SubgroupFunctor.range i')
    (ht' : SubgroupFunctor.range (t' ≫ b.hom) = SubgroupFunctor.range t') :
    ∃ x : rationalPoints G, t ≫ (G.innerIso x).hom ≫ b.hom =
      t ≫ a.hom ≫ (G.innerIso x).hom := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨x, φ, w, hx, hw⟩ := borelPairConjugacy k G B B' T T' i t i' t' h h'
  let y := d * (x ≫ a.hom.hom.hom)
  have he : (G.innerIso x).hom ≫ b.hom = a.hom ≫ (G.innerIso y).hom := by
    dsimp only [y]
    rw [hd, ← Category.assoc, innerIso_hom_comp, Category.assoc, innerIso_mul_hom]
  have hb := transport_range hi hi' he (by
    rw [SubgroupFunctor.basePoint_smul_range, hx, SubgroupFunctor.range_iso_comp])
  have htor := transport_range ht ht' he (by
    rw [SubgroupFunctor.basePoint_smul_range, hw]
    exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso w) t')
  have : IsClosedImmersion t.hom.hom.left := h.2.1.2.1
  have hti : SubgroupFunctor.range t ≤ SubgroupFunctor.range i := by
    obtain ⟨f, hf⟩ := h.2.2
    rw [← hf]
    exact SubgroupFunctor.range_comp_le f i
  have hc : x⁻¹ * y ∈ centralizerPoints t := by
    apply (weylBorelSimplyTransitive k G T t h.2.1 B i h.1 hti).2.2
    · rw [← stabilizer_range_eq_normalizerPoints, MulAction.mem_stabilizer_iff, mul_smul,
        htor, inv_smul_smul]
    · rw [← SubgroupFunctor.basePoint_smul_range, mul_smul, hb, inv_smul_smul]
  rw [mem_centralizerPoints, innerIso_mul_hom, innerIso_inv_hom, ← Category.assoc,
    Iso.comp_inv_eq] at hc
  have hr : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨h.2.1.2.1.mono_overHom, rfl⟩
  have hf := hr.liftOfLE_comp (t ≫ a.hom) ht.le
  refine ⟨x, ?_⟩
  rw [he, ← Category.assoc, ← Category.assoc, ← hf, Category.assoc, Category.assoc, hc]

/-- Conjugate the supplied maximal torus inside the neutral fixed group
until it contains a regular fixed cocharacter of the preserved pair. -/
private theorem move_to_torus (hG : IsConnectedReductive G) (a : G ≅ G)
    {i : B ⟶ G} {t : T.toGrp ⟶ G} (h : IsBorelPair i t)
    (hi : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i)
    (ht : SubgroupFunctor.range (t ≫ a.hom) = SubgroupFunctor.range t)
    [Smooth C.X.hom] [IsAffineHom C.X.hom] (j : C ⟶ G)
    (hj : (endomorphismFixedSubgroup a.hom).IsRepresentedBy j)
    (s : S.toGrp ⟶ identityComponent C) (hs : IsMaximalTorus s) :
    ∃ g : rationalPoints G,
      let f := (s ≫ identityComponentι C ≫ j) ≫ (G.innerIso g).hom
      f ≫ a.hom = f ∧ SubgroupFunctor.range f ≤ SubgroupFunctor.range t := by
  obtain ⟨z, hfix, hz⟩ := QuasiSemisimpleFixed.exists_fixed_cocharacter hG a i t h hi ht
  have hle := (range_le_endomorphismFixedSubgroup_iff a.hom z).mpr hfix
  obtain ⟨z₀, hz₀, -⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus C
    isSplitTorus_gm (hj.liftOfLE z hle)
  obtain ⟨w, g, hg⟩ := exists_homConjugate_of_isMaximalTorus hs z₀
  let J := identityComponentι C ≫ j
  let u := s ≫ ((identityComponent C).innerIso g).inv
  have hwu : w ≫ u ≫ J = z := by
    dsimp only [u, J]
    rw [Category.assoc s, ← Category.assoc w s, ← hg, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, hz₀, hj.liftOfLE_comp]
  have hj' := (range_le_endomorphismFixedSubgroup_iff a.hom j).mp hj.2.le
  refine ⟨g⁻¹ ≫ J.hom.hom, ?_⟩
  dsimp only
  have hu : (s ≫ J) ≫ (G.innerIso (g⁻¹ ≫ J.hom.hom)).hom = u ≫ J := by
    rw [Category.assoc, ← innerIso_hom_comp, innerIso_inv_hom, ← Category.assoc]
  have hJ : J ≫ a.hom = J := by
    unfold J
    rw [Category.assoc, hj']
  rw [hu]
  refine ⟨by rw [Category.assoc, hJ], ?_⟩
  rw [← hz, ← hwu]
  exact (range_le_torusCentralizer (u ≫ J)).trans (torusCentralizer_le_dynamicCentralizer _ w)

/-- The torus of the first neutral fixed group can be conjugated into the
fixed group of the second automorphism. -/
private theorem conjugate_fixed (hG : IsConnectedReductive G) (a b : G ≅ G)
    (d : rationalPoints G) (hd : b.hom = a.hom ≫ (G.innerIso d).hom)
    {i : B ⟶ G} {t : T.toGrp ⟶ G} {i' : B' ⟶ G} {t' : T'.toGrp ⟶ G}
    (h : IsBorelPair i t) (h' : IsBorelPair i' t')
    (hi : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i)
    (ht : SubgroupFunctor.range (t ≫ a.hom) = SubgroupFunctor.range t)
    (hi' : SubgroupFunctor.range (i' ≫ b.hom) = SubgroupFunctor.range i')
    (ht' : SubgroupFunctor.range (t' ≫ b.hom) = SubgroupFunctor.range t')
    [Smooth C.X.hom] [IsAffineHom C.X.hom] (j : C ⟶ G)
    (hj : (endomorphismFixedSubgroup a.hom).IsRepresentedBy j)
    (s : S.toGrp ⟶ identityComponent C) (hs : IsMaximalTorus s) :
    ∃ x : rationalPoints G, ((s ≫ identityComponentι C ≫ j) ≫ (G.innerIso x).hom) ≫ b.hom =
      (s ≫ identityComponentι C ≫ j) ≫ (G.innerIso x).hom := by
  obtain ⟨g, hfix, hle⟩ := move_to_torus hG a h hi ht j hj s hs
  obtain ⟨x, hx⟩ := intertwine hG a b d hd h h' hi ht hi' ht'
  have hr : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨h.2.1.2.1.mono_overHom, rfl⟩
  have hf := hr.liftOfLE_comp _ hle
  refine ⟨x * g, ?_⟩
  rw [innerIso_mul_hom, ← Category.assoc (s ≫ identityComponentι C ≫ j), Category.assoc,
    ← hf, Category.assoc, hx,
    ← Category.assoc, hf, ← Category.assoc, hfix]

end Geometric

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "bc" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

/-- A split torus fixed by the geometric adjoint action factors through
the base change of the rational stable centralizer. -/
private theorem factor_fixed (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    {A : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))} (hA : IsSplitTorus A)
    (f : A ⟶ (bc).obj G) (hf : f ≫ (bc).map (adjointAt θ p).hom = f) :
    ∃ v : A ⟶ (bc).obj (stable hG θ p), v ≫ (bc).map (stableι hG θ p) = f := by
  let C := full hG θ p
  have : Smooth ((bc).obj C.group).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd C.group.X.hom
      (algebraBaseMap F (AlgebraicClosure F))))
  have : IsAffineHom ((bc).obj C.group).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd C.group.X.hom
      (algebraBaseMap F (AlgebraicClosure F))))
  have hj := OrbitalSign.full_represents_baseChange hG θ p (AlgebraicClosure F)
  have hle := (range_le_endomorphismFixedSubgroup_iff ((bc).map (adjointAt θ p).hom) f).mpr hf
  obtain ⟨z, hz, -⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus ((bc).obj C.group)
    hA (hj.liftOfLE f hle)
  have hr : (SubgroupFunctor.range (stableι hG θ p)).IsRepresentedBy (stableι hG θ p) :=
    ⟨(stableCentralizer hG θ p).1.mono_overHom, rfl⟩
  let E := IdentityComponent.baseChangeIso C.group (algebraMap F (AlgebraicClosure F))
  refine ⟨z ≫ E.inv ≫ (bc).map (hr.liftOfLE _ (neutral_le_stable hG θ p)), ?_⟩
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, hr.liftOfLE_comp,
    Functor.map_comp, IdentityComponent.baseChangeIso_inv_comp_assoc, ← Category.assoc,
    hz, hj.liftOfLE_comp]

/-- A maximal torus of the neutral centralizer of `q θ` is conjugate over
the algebraic closure to a subgroup of the stable centralizer of `p θ`. -/
theorem align (hG : IsConnectedReductive G) (θ : G ≅ G) (p q : rationalPoints G)
    (hp : IsQuasiSemisimple θ p) (hq : IsQuasiSemisimple θ q)
    (s : S.toGrp ⟶ identityComponent (full hG θ q).group) (hs : IsMaximalTorus s) :
    ∃ (x : rationalPoints ((bc).obj G)) (v : (bc).obj S.toGrp ⟶ (bc).obj (stable hG θ p)),
      v ≫ (bc).map (stableι hG θ p) =
        (bc).map (s ≫ identityComponentι _ ≫ (full hG θ q).hom) ≫ (((bc).obj G).innerIso x).hom := by
  let l := algebraBaseMap F (AlgebraicClosure F)
  let C := full hG θ q
  have : Smooth ((bc).obj C.group).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd C.group.X.hom l))
  have : IsAffineHom ((bc).obj C.group).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd C.group.X.hom l))
  let E := IdentityComponent.baseChangeIso C.group (algebraMap F (AlgebraicClosure F))
  let S' := (CommGroupScheme.baseChange l).obj S
  have hmax : IsMaximalTorus (T := S') ((bc).map s) :=
    (maximalTorusBaseChange F (AlgebraicClosure F) _ S s hs.1 hs.2.1).mp hs
  have hd : (bc).map (adjointAt θ p).hom = (bc).map (adjointAt θ q).hom ≫
      (((bc).obj G).innerIso (baseChangeBasePoint l G (p * q⁻¹))).hom := by
    rw [← baseChange_innerIso_hom, ← Functor.map_comp, adjointAt, adjointAt, Iso.trans_hom,
      Iso.trans_hom, Category.assoc, ← innerIso_mul_hom, inv_mul_cancel_right]
  obtain ⟨B, T, i, t, h, hi, ht⟩ := hq
  obtain ⟨B', T', i', t', h', hi', ht'⟩ := hp
  obtain ⟨x, hx⟩ := conjugate_fixed (S := S') (hG.baseChange_fieldPoint l)
    ((bc).mapIso (adjointAt θ q)) ((bc).mapIso (adjointAt θ p))
    (baseChangeBasePoint l G (p * q⁻¹)) hd h h' hi ht hi' ht'
    ((bc).map C.hom) (OrbitalSign.full_represents_baseChange hG θ q (AlgebraicClosure F))
    _ (hmax.comp_iso E)
  have he : ((bc).map s ≫ E.hom) ≫ identityComponentι ((bc).obj C.group) ≫ (bc).map C.hom =
      (bc).map (s ≫ identityComponentι C.group ≫ C.hom) := by
    rw [Category.assoc, IdentityComponent.baseChangeIso_hom_identityComponentι_assoc,
      ← Functor.map_comp, ← Functor.map_comp]
  rw [he] at hx
  exact ⟨x, factor_fixed hG θ p hmax.1.isRelativeTorus.isSplitTorus_of_isAlgClosed _ hx⟩

end Langlands.Stabilization.TwistedElliptic.EllipticCharacters
