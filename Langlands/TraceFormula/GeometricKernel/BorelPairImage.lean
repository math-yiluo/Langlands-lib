import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionTorus
import Langlands.GroupScheme.CentralIsogeny.BorelPreimage
import Langlands.GroupScheme.HomImage
import Langlands.GroupScheme.SchematicImageComparison
import Langlands.GroupScheme.Torus.CentralSurjectionMaximalImage
import Langlands.GroupScheme.Torus.SplitOfDomination

/-! # Images of stable Borel pairs and inner iterates of a twist -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme

universe u

section Image

variable {S : Scheme.{u}} {A B C D G H : GroupScheme S}

/-- Equivariance on a source descends to its closed image by uniqueness of
schematically dominant factorizations. -/
theorem stableClosedImage (q : G ⟶ H) (σ : G ≅ G) (τ : H ≅ H)
    (hq : σ.hom ≫ q = q ≫ τ.hom) (i : A ⟶ G) (e : A ≅ A)
    (he : i ≫ σ.hom = e.hom ≫ i) (p : A ⟶ C) (j : C ⟶ H)
    [IsSchemeTheoreticallyDominant p.hom.hom.left] (hj : IsClosedSubgroup j)
    (hp : p ≫ j = i ≫ q) : ∃ d : C ≅ C, j ≫ τ.hom = d.hom ≫ j := by
  have : IsIso e.hom.hom.hom.left := (Over.forget _).map_isIso ((Grp.forget _).map e.hom)
  have : IsSchemeTheoreticallyDominant (e.hom ≫ p).hom.hom.left := by
    change IsSchemeTheoreticallyDominant (e.hom.hom.hom.left ≫ p.hom.hom.left)
    infer_instance
  have h : p ≫ j ≫ τ.hom = (e.hom ≫ p) ≫ j := by
    rw [← Category.assoc, hp, Category.assoc, ← hq, ← Category.assoc, he,
      Category.assoc, Category.assoc, hp]
  exact ⟨_, (SchematicImage.isoOfDominantFactorizations_hom_comp
    p (e.hom ≫ p) (j ≫ τ.hom) j (hj.comp_iso τ) hj h).symm⟩

/-- A closed subgroup containing the composite with a schematically dominant
map also contains the image subgroup. -/
theorem closedImageFactors (p : B ⟶ D) (j : D ⟶ H) (i : C ⟶ H)
    [IsSchemeTheoreticallyDominant p.hom.hom.left] (hi : IsClosedSubgroup i)
    (f : B ⟶ C) (hf : p ≫ j = f ≫ i) : ∃ g : D ⟶ C, g ≫ i = j := by
  have h : SubgroupFunctor.range j ≤ SubgroupFunctor.range i := by
    apply (SubgroupFunctor.range_comp_le_iff_of_isSchemeTheoreticallyDominant p j i hi).mp
    rw [hf]
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ f.hom.hom, Category.assoc _ _ _⟩
  let : IsClosedImmersion i.hom.hom.left := hi
  have hr : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨Over.mono_of_mono_left _, rfl⟩
  exact ⟨hr.factorHom j h, hr.factorHom_comp j h⟩

end Image

/-- The images of a stable Borel pair under an equivariant central fppf
surjection form a stable Borel pair. -/
theorem stableBorelPair_image {F : Type u} [Field F] [IsAlgClosed F]
    {H J : GroupScheme (Spec (CommRingCat.of F))}
    (q : J ⟶ H) (hJ : IsConnectedReductive J) (hH : IsConnectedReductive H)
    [Flat q.hom.hom.left] [Surjective q.hom.hom.left]
    [LocallyOfFinitePresentation q.hom.hom.left] (hq : IsCentral (kernelι q))
    (σ : J ≅ J) (τ : H ≅ H) (hστ : σ.hom ≫ q = q ≫ τ.hom)
    {B : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : B ⟶ J) (j : T.toGrp ⟶ J) (hij : IsBorelPair i j)
    (e : B ≅ B) (d : T.toGrp ≅ T.toGrp)
    (he : i ≫ σ.hom = e.hom ≫ i) (hd : j ≫ σ.hom = d.hom ≫ j) :
    ∃ (C : GroupScheme (Spec (CommRingCat.of F))) (D : CommGroupScheme (Spec (CommRingCat.of F)))
      (a : C ⟶ H) (b : D.toGrp ⟶ H),
      IsBorelPair a b ∧ ∃ (e' : C ≅ C) (d' : D.toGrp ≅ D.toGrp),
        a ≫ τ.hom = e'.hom ≫ a ∧ b ≫ τ.hom = d'.hom ≫ b := by
  obtain ⟨hi, hj, f, hf⟩ := hij
  let : Smooth J.X.hom := hJ.smooth
  let : IsAffineHom J.X.hom := hJ.isAffineHom
  let : Smooth H.X.hom := hH.smooth
  let : IsAffineHom H.X.hom := hH.isAffineHom
  let : Smooth B.X.hom := hi.smooth
  let : IsAffineHom B.X.hom := hi.isClosedSubgroup.isAffineHom
  let : ConnectedSpace B.X.left := hi.connectedSpace
  let : Smooth T.X.hom := hj.1.smooth
  let : IsAffineHom T.X.hom := hj.2.1.isAffineHom
  let : ConnectedSpace T.X.left := hj.1.connectedSpace
  obtain ⟨C, a, p, ha, hp, _, hpSurj, _, hpLfp, hCsm, hCconn, _⟩ :=
    HomImage.exists_image (i ≫ q)
  obtain ⟨D, b, r, hb, hr, hrFlat, hrSurj, _, hrLfp, hDsm, _, hDaff⟩ :=
    HomImage.exists_image (j ≫ q)
  let : IsReduced C.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F C.X.left C.X.hom
  let : IsReduced D.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F D.X.left D.X.hom
  let : IsSchemeTheoreticallyDominant p.hom.hom.left :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  let : IsSchemeTheoreticallyDominant r.hom.hom.left :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  have hT := hj.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  have hD := hT.of_schematicallyDominant_hom r inferInstance
  let D' : CommGroupScheme (Spec (CommRingCat.of F)) := { D with comm := hD.isCommMonObj }
  have ha' := CentralIsogenyBorelPreimage.isBorelSubgroup_image i hi q hq p a ha hp.symm
  have hb' : IsMaximalTorus (T := D') b :=
    @IsMaximalTorus.image_of_centralFppfHom F _ J H T D' j hj q hJ hH
      inferInstance inferInstance inferInstance hq b hb hD.isTorus (Additive.ofMul r)
      hrFlat hrSurj hrLfp hr
  obtain ⟨e', he'⟩ := stableClosedImage q σ τ hστ i e he p a ha hp
  obtain ⟨d', hd'⟩ := stableClosedImage q σ τ hστ j d hd r b hb hr
  refine ⟨C, D', a, b, ⟨ha', hb', ?_⟩, e', d', he', hd'⟩
  exact closedImageFactors r b a ha (f ≫ p) (by
    rw [hr, Category.assoc, hp, ← Category.assoc, hf])

/-- Every iterate `τ^n`, written as the `n`-th iterate of `e ↦ e ≪≫ τ` on the
identity, preserves a Borel pair that `τ` preserves. -/
theorem iterate_preserves_borelPair {S : Scheme.{u}} {H C D : GroupScheme S}
    (τ : H ≅ H) (a : C ⟶ H) (b : D ⟶ H) (e : C ≅ C) (d : D ≅ D)
    (he : a ≫ τ.hom = e.hom ≫ a) (hd : b ≫ τ.hom = d.hom ≫ b) (n : ℕ) :
    ∃ (e' : C ≅ C) (d' : D ≅ D),
      a ≫ ((fun e : H ≅ H => e ≪≫ τ)^[n] (Iso.refl _)).hom = e'.hom ≫ a ∧
      b ≫ ((fun e : H ≅ H => e ≪≫ τ)^[n] (Iso.refl _)).hom = d'.hom ≫ b := by
  induction n with
  | zero => exact ⟨Iso.refl _, Iso.refl _, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨e', d', he', hd'⟩ := ih
    refine ⟨e' ≪≫ e, d' ≪≫ d, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', Iso.trans_hom, ← Category.assoc, he',
        Category.assoc, he, Iso.trans_hom, Category.assoc]
    · rw [Function.iterate_succ_apply', Iso.trans_hom, ← Category.assoc, hd',
        Category.assoc, hd, Iso.trans_hom, Category.assoc]

/-- Let `q : J → H` be a central fppf surjection of connected reductive groups
over an algebraically closed field, intertwining `σ` with `τ`, and let `σ`
preserve a Borel pair of `J`. If `τ^m` is the inner automorphism of a point `w`,
then `w` lies in a maximal torus of `H`. -/
theorem exists_maximalTorus_of_iterate_eq_innerIso {K : Type u} [Field K] [IsAlgClosed K]
    {J H : GroupScheme (Spec (CommRingCat.of K))}
    (hJ : IsConnectedReductive J) (hH : IsConnectedReductive H) (q : J ⟶ H)
    [Flat q.hom.hom.left] [Surjective q.hom.hom.left] [LocallyOfFinitePresentation q.hom.hom.left]
    (hq : IsCentral (kernelι q)) (σ : J ≅ J) (τ : H ≅ H) (hστ : σ.hom ≫ q = q ≫ τ.hom)
    {B : GroupScheme (Spec (CommRingCat.of K))} {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (i : B ⟶ J) (j : T.toGrp ⟶ J) (hij : IsBorelPair i j) (e : B ≅ B) (d : T.toGrp ≅ T.toGrp)
    (he : i ≫ σ.hom = e.hom ≫ i) (hd : j ≫ σ.hom = d.hom ≫ j)
    (m : ℕ) (w : rationalPoints H)
    (hw : (fun e : H ≅ H => e ≪≫ τ)^[m] (Iso.refl _) = H.innerIso w) :
    ∃ (D : CommGroupScheme (Spec (CommRingCat.of K))) (b : D.toGrp ⟶ H), IsMaximalTorus b ∧
      ∃ t : rationalPoints D.toGrp, w = t ≫ b.hom.hom := by
  obtain ⟨C, D, a, b, hab, e', d', he', hd'⟩ :=
    stableBorelPair_image q hJ hH hq σ τ hστ i j hij e d he hd
  obtain ⟨e'', d'', he'', hd''⟩ := iterate_preserves_borelPair τ a b e' d' he' hd' m
  rw [hw] at he'' hd''
  obtain ⟨t, ht⟩ :=
    Langlands.Endoscopy.SimultaneousTransfer.mem_torus_of_preserves_borelPair hH hab w e'' d''
      he'' hd''
  exact ⟨D, b, hab.2.1, t, ht⟩

end Langlands.TraceFormula.GeometricKernel
