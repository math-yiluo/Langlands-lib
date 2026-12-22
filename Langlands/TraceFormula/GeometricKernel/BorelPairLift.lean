import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionSemisimple
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Absolute.QuotientNormalizer
import Langlands.GroupScheme.Torus.ExistenceProof

/-! # Lifting stable Borel pairs along homomorphisms with central kernel -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme

section General

variable {S : Scheme.{u}} {J H P C : GroupScheme S}

/-- A subgroup that is the preimage of a `τ`-stable subgroup is carried into itself by every
endomorphism `σ` lying over `τ`. -/
theorem range_comp_le_of_range_eq_comap (q : J ⟶ H) (σ : J ⟶ J) (τ : H ⟶ H)
    (hστ : σ ≫ q = q ≫ τ) (i : P ⟶ J) (a : C ⟶ H)
    (hrange : SubgroupFunctor.range i = (SubgroupFunctor.range a).comap q)
    (f : C ⟶ C) (hf : a ≫ τ = f ≫ a) :
    SubgroupFunctor.range (i ≫ σ) ≤ SubgroupFunctor.range i := by
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy : y ≫ i.hom.hom ∈ ((SubgroupFunctor.range a).comap q).carrier U := by
    rw [← hrange]
    exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp (SubgroupFunctor.mem_comap.mp hy)
  rw [hrange]
  refine SubgroupFunctor.mem_comap.mpr (SubgroupFunctor.mem_range.mpr ⟨z ≫ f.hom.hom, ?_⟩)
  have h1 : σ.hom.hom ≫ q.hom.hom = q.hom.hom ≫ τ.hom.hom := by
    rw [← Grp.comp_hom_hom, hστ, Grp.comp_hom_hom]
  have h2 : f.hom.hom ≫ a.hom.hom = a.hom.hom ≫ τ.hom.hom := by
    rw [← Grp.comp_hom_hom, ← hf, Grp.comp_hom_hom]
  rw [Grp.comp_hom_hom]
  simp only [Category.assoc]
  rw [h1, h2, ← Category.assoc z, hz]
  simp only [Category.assoc]

/-- A closed subgroup that is the preimage of a `τ`-stable subgroup is stable under every
automorphism `σ` lying over `τ`. -/
theorem exists_iso_of_range_eq_comap (q : J ⟶ H) (σ : J ≅ J) (τ : H ≅ H)
    (hστ : σ.hom ≫ q = q ≫ τ.hom) (i : P ⟶ J) (hi : IsClosedSubgroup i) (a : C ⟶ H)
    (hrange : SubgroupFunctor.range i = (SubgroupFunctor.range a).comap q)
    (e : C ≅ C) (he : a ≫ τ.hom = e.hom ≫ a) :
    ∃ e' : P ≅ P, i ≫ σ.hom = e'.hom ≫ i := by
  have h₁ := range_comp_le_of_range_eq_comap q σ.hom τ.hom hστ i a hrange e.hom he
  have hστ' : σ.inv ≫ q = q ≫ τ.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← hστ, Iso.inv_hom_id_assoc]
  have he' : a ≫ τ.inv = e.inv ≫ a := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h₂ := range_comp_le_of_range_eq_comap q σ.inv τ.inv hστ' i a hrange e.inv he'
  have hσσ : σ.inv.hom.hom ≫ σ.hom.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, Iso.inv_hom_id]
    rfl
  have heq : SubgroupFunctor.range (i ≫ σ.hom) = SubgroupFunctor.range i := by
    apply le_antisymm h₁
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp
      (h₂ U (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩))
    refine SubgroupFunctor.mem_range.mpr ⟨z, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, hz, Grp.comp_hom_hom]
    simp only [Category.assoc]
    rw [hσσ, Category.comp_id]
  exact ⟨(hi.comp_iso σ).sourceIsoOfRangeEq hi heq,
    (IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp _ _ _).symm⟩

/-- The fppf image criterion: a closed subgroup containing the kernel, mapping onto a closed
subgroup of the target by a flat surjection of finite presentation, is the preimage of that
subgroup. -/
theorem range_eq_comap_of_fppf (q : J ⟶ H) (i : P ⟶ J) (hi : IsClosedSubgroup i)
    (a : C ⟶ H) (ha : IsClosedSubgroup a) (p : P ⟶ C) [Flat p.hom.hom.left]
    [Surjective p.hom.hom.left] [LocallyOfFinitePresentation p.hom.hom.left]
    (hsq : i ≫ q = p ≫ a)
    (hker : SubgroupFunctor.range (kernelι q) ≤ SubgroupFunctor.range i) :
    SubgroupFunctor.range i = (SubgroupFunctor.range a).comap q := by
  have : IsClosedImmersion i.hom.hom.left := hi
  have : IsClosedImmersion a.hom.hom.left := ha
  have hr : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨Over.mono_of_mono_left _, rfl⟩
  have hra : (SubgroupFunctor.range a).IsRepresentedBy a := ⟨Over.mono_of_mono_left _, rfl⟩
  have himg : SubgroupFunctor.IsFppfImage (SubgroupFunctor.range i)
      (SubgroupFunctor.range a) q :=
    ⟨P, C, i, a, p, hr, hra, hsq, inferInstance, inferInstance, inferInstance⟩
  exact (himg.comap_eq_of_kernel_le hker).symm

end General

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] {J H : GroupScheme (Spec (CommRingCat.of k))}

/-- Over an algebraically closed field, the preimage of a Borel subgroup under a flat surjection
of finite presentation with central kernel between connected reductive groups is a Borel
subgroup. -/
theorem exists_borel_range_eq_comap (hJ : IsConnectedReductive J)
    (hH : IsConnectedReductive H) (q : J ⟶ H) [Flat q.hom.hom.left]
    [Surjective q.hom.hom.left] [LocallyOfFinitePresentation q.hom.hom.left]
    (hq : IsCentral (kernelι q)) {C : GroupScheme (Spec (CommRingCat.of k))} (a : C ⟶ H)
    (ha : IsBorelSubgroup a) :
    ∃ (P : GroupScheme (Spec (CommRingCat.of k))) (i : P ⟶ J), IsBorelSubgroup i ∧
      SubgroupFunctor.range i = (SubgroupFunctor.range a).comap q := by
  have := hJ.smooth
  have := hJ.isAffineHom
  have := hJ.connectedSpace
  have := hH.smooth
  have := hH.isAffineHom
  have := hH.connectedSpace
  -- A Borel subgroup of `J` containing the centre, hence the kernel.
  obtain ⟨B₁, i₁, hi₁, hcen⟩ := CentralIsogenyBorelPreimage.exists_isBorelSubgroup_center_le hJ
  have hker : SubgroupFunctor.range (kernelι q) ≤ SubgroupFunctor.range i₁ :=
    ((isCentral_iff_range_le_center _).mp hq).trans hcen
  -- Its image in `H` is a Borel subgroup.
  have : IsClosedImmersion i₁.hom.hom.left := hi₁.isClosedSubgroup
  have : Smooth B₁.X.hom := hi₁.smooth
  have : ConnectedSpace B₁.X.left := hi₁.connectedSpace
  have : IsAffineHom B₁.X.hom := hi₁.isClosedSubgroup.isAffineHom
  obtain ⟨I, jI, p, hjI, hfac, hpf, hps, _, hpl, hIs, hIc, _⟩ :=
    HomImage.exists_image (i₁ ≫ q)
  have : Flat p.hom.hom.left := hpf
  have : Surjective p.hom.hom.left := hps
  have : LocallyOfFinitePresentation p.hom.hom.left := hpl
  have : Smooth I.X.hom := hIs
  have : ConnectedSpace I.X.left := hIc
  have hjIB : IsBorelSubgroup jI :=
    CentralIsogenyBorelPreimage.isBorelSubgroup_image i₁ hi₁ q hq p jI hjI hfac.symm
  -- Conjugate the image onto `a` by a rational point of `H`, lifted to `J`.
  obtain ⟨x, φ, hx⟩ := (borelConjugacy k H).2 I C jI a hjIB ha
  let g := rationalPointLift q x
  have hg : g ≫ q.hom.hom = x := rationalPointLift_comp q x
  let i₀ := i₁ ≫ (J.innerIso g).hom
  have hi₀ : IsBorelSubgroup i₀ := hi₁.comp_iso (J.innerIso g)
  let p₀ := p ≫ φ.hom
  have hsq : i₀ ≫ q = p₀ ≫ a := by
    calc i₀ ≫ q = i₁ ≫ ((J.innerIso g).hom ≫ q) := Category.assoc _ _ _
      _ = i₁ ≫ (q ≫ (H.innerIso (g ≫ q.hom.hom)).hom) := by rw [innerIso_hom_comp]
      _ = (p ≫ jI) ≫ (H.innerIso x).hom := by rw [hg, ← Category.assoc, hfac]
      _ = p₀ ≫ a := by rw [Category.assoc, hx, ← Category.assoc]
  -- The conjugate still contains the central kernel.
  have hker₀ : SubgroupFunctor.range (kernelι q) ≤ SubgroupFunctor.range i₀ := by
    intro U y hy
    obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp (hker U hy)
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    refine SubgroupFunctor.mem_range.mpr ⟨w, ?_⟩
    change w ≫ i₁.hom.hom ≫ (J.innerIso g).hom.hom.hom = z ≫ (kernelι q).hom.hom
    rw [← Category.assoc, hw, Category.assoc, ← Grp.comp_hom_hom, hq.comp_innerIso_hom]
  have : IsIso φ.hom.hom.hom.left :=
    (inferInstance : IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso φ)).hom)
  have : Flat p₀.hom.hom.left := by
    change Flat (p.hom.hom.left ≫ φ.hom.hom.hom.left)
    infer_instance
  have : Surjective p₀.hom.hom.left := by
    change Surjective (p.hom.hom.left ≫ φ.hom.hom.hom.left)
    infer_instance
  have : LocallyOfFinitePresentation p₀.hom.hom.left := by
    change LocallyOfFinitePresentation (p.hom.hom.left ≫ φ.hom.hom.hom.left)
    infer_instance
  exact ⟨B₁, i₀, hi₀,
    range_eq_comap_of_fppf q i₀ hi₀.isClosedSubgroup a ha.isClosedSubgroup p₀ hsq hker₀⟩

/-- Over an algebraically closed field, the preimage of a maximal torus under a flat surjection
of finite presentation with central kernel between connected reductive groups is a maximal
torus. -/
theorem exists_torus_range_eq_comap (hJ : IsConnectedReductive J)
    (hH : IsConnectedReductive H) (q : J ⟶ H) [Flat q.hom.hom.left]
    [Surjective q.hom.hom.left] [LocallyOfFinitePresentation q.hom.hom.left]
    (hq : IsCentral (kernelι q)) {D : CommGroupScheme (Spec (CommRingCat.of k))}
    (b : D.toGrp ⟶ H) (hb : IsMaximalTorus b) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (j : T.toGrp ⟶ J), IsMaximalTorus j ∧
      SubgroupFunctor.range j = (SubgroupFunctor.range b).comap q := by
  have := hJ.smooth
  have := hJ.isAffineHom
  have := hJ.connectedSpace
  have := hH.smooth
  have := hH.isAffineHom
  have := hH.connectedSpace
  -- A maximal torus of `J` and its image in `H`, a maximal torus.
  obtain ⟨T₁, j₁, hj₁⟩ := maximalTorusExistence k J
  have : Smooth T₁.X.hom := hj₁.1.smooth
  have : IsAffineHom T₁.X.hom := hj₁.2.1.isAffineHom
  have : ConnectedSpace T₁.X.left := hj₁.1.connectedSpace
  obtain ⟨D₁, b₁, r, hb₁, hr, hrFlat, hrSurj, _, hrLfp, hDsm, _, _⟩ :=
    HomImage.exists_image (j₁ ≫ q)
  have : IsReduced D₁.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k D₁.X.left
      D₁.X.hom
  have : IsSchemeTheoreticallyDominant r.hom.hom.left :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  have hT := hj₁.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  have hD := hT.of_schematicallyDominant_hom r inferInstance
  let D' : CommGroupScheme (Spec (CommRingCat.of k)) := { D₁ with comm := hD.isCommMonObj }
  have hb₁' : IsMaximalTorus (T := D') b₁ :=
    @IsMaximalTorus.image_of_centralFppfHom k _ J H T₁ D' j₁ hj₁ q hJ hH
      inferInstance inferInstance inferInstance hq b₁ hb₁ hD.isTorus (Additive.ofMul r)
      hrFlat hrSurj hrLfp hr
  -- Conjugate the image onto `b` by a rational point of `H`, lifted to `J`.
  obtain ⟨x, φ, hx⟩ := maximalTorusConjugacy k H D' D b₁ b hb₁' hb
  let ψ : D'.toGrp ≅ D.toGrp :=
    { hom := CommGroupScheme.groupHom φ.hom
      inv := CommGroupScheme.groupHom φ.inv
      hom_inv_id := congrArg Additive.toMul φ.hom_inv_id
      inv_hom_id := congrArg Additive.toMul φ.inv_hom_id }
  let g := rationalPointLift q x
  have hg : g ≫ q.hom.hom = x := rationalPointLift_comp q x
  let j₀ := j₁ ≫ (J.innerIso g).hom
  have hj₀ : IsMaximalTorus j₀ := hj₁.comp_iso (J.innerIso g)
  let p₀ : T₁.toGrp ⟶ D.toGrp := r ≫ ψ.hom
  have hsq : j₀ ≫ q = p₀ ≫ b := by
    calc j₀ ≫ q = j₁ ≫ ((J.innerIso g).hom ≫ q) := Category.assoc _ _ _
      _ = j₁ ≫ (q ≫ (H.innerIso (g ≫ q.hom.hom)).hom) := by rw [innerIso_hom_comp]
      _ = (r ≫ b₁) ≫ (H.innerIso x).hom := by rw [hg, ← Category.assoc, hr]
      _ = p₀ ≫ b := by rw [Category.assoc, hx, ← Category.assoc]
  -- The kernel is central, hence lies in every maximal torus.
  have hker₀ : SubgroupFunctor.range (kernelι q) ≤ SubgroupFunctor.range j₀ := by
    rw [← maximalTorusCentralizer k J hJ T₁ j₀ hj₀]
    exact ((isCentral_iff_range_le_center _).mp hq).trans (center_le_torusCentralizer j₀)
  have : IsIso ψ.hom.hom.hom.left :=
    (inferInstance : IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso ψ)).hom)
  have : Flat r.hom.hom.left := hrFlat
  have : Surjective r.hom.hom.left := hrSurj
  have : LocallyOfFinitePresentation r.hom.hom.left := hrLfp
  have : Flat p₀.hom.hom.left := by
    change Flat (r.hom.hom.left ≫ ψ.hom.hom.hom.left)
    infer_instance
  have : Surjective p₀.hom.hom.left := by
    change Surjective (r.hom.hom.left ≫ ψ.hom.hom.hom.left)
    infer_instance
  have : LocallyOfFinitePresentation p₀.hom.hom.left := by
    change LocallyOfFinitePresentation (r.hom.hom.left ≫ ψ.hom.hom.hom.left)
    infer_instance
  exact ⟨T₁, j₀, hj₀,
    range_eq_comap_of_fppf q j₀ hj₀.2.1 b hb.2.1 p₀ hsq hker₀⟩

/-- **Lifting stable Borel pairs.** Over an algebraically closed field, let `q : J ⟶ H` be a
flat surjection of finite presentation with central kernel between connected reductive groups,
and let automorphisms `σ` of `J` and `τ` of `H` satisfy `σ ≫ q = q ≫ τ`. If `τ` preserves a
Borel pair of `H`, then `σ` preserves a Borel pair of `J`, namely the preimage pair. -/
theorem exists_stableBorelPair_lift (hJ : IsConnectedReductive J)
    (hH : IsConnectedReductive H) (q : J ⟶ H) [Flat q.hom.hom.left]
    [Surjective q.hom.hom.left] [LocallyOfFinitePresentation q.hom.hom.left]
    (hq : IsCentral (kernelι q)) (σ : J ≅ J) (τ : H ≅ H) (hστ : σ.hom ≫ q = q ≫ τ.hom)
    {C : GroupScheme (Spec (CommRingCat.of k))} {D : CommGroupScheme (Spec (CommRingCat.of k))}
    (a : C ⟶ H) (b : D.toGrp ⟶ H) (hab : IsBorelPair a b)
    (e : C ≅ C) (d : D.toGrp ≅ D.toGrp)
    (he : a ≫ τ.hom = e.hom ≫ a) (hd : b ≫ τ.hom = d.hom ≫ b) :
    ∃ (B : GroupScheme (Spec (CommRingCat.of k))) (T : CommGroupScheme (Spec (CommRingCat.of k)))
      (i : B ⟶ J) (j : T.toGrp ⟶ J),
      IsBorelPair i j ∧ ∃ (e' : B ≅ B) (d' : T.toGrp ≅ T.toGrp),
        i ≫ σ.hom = e'.hom ≫ i ∧ j ≫ σ.hom = d'.hom ≫ j := by
  obtain ⟨ha, hb, f, hf⟩ := hab
  obtain ⟨B, i, hi, hir⟩ := exists_borel_range_eq_comap hJ hH q hq a ha
  obtain ⟨T, j, hj, hjr⟩ := exists_torus_range_eq_comap hJ hH q hq b hb
  have hle : SubgroupFunctor.range j ≤ SubgroupFunctor.range i := by
    rw [hir, hjr]
    intro U x hx
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp (SubgroupFunctor.mem_comap.mp hx)
    refine SubgroupFunctor.mem_comap.mpr (SubgroupFunctor.mem_range.mpr ⟨y ≫ f.hom.hom, ?_⟩)
    rw [Category.assoc, ← Grp.comp_hom_hom, hf, hy]
  have : IsClosedImmersion i.hom.hom.left := hi.isClosedSubgroup
  have hr : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨Over.mono_of_mono_left _, rfl⟩
  obtain ⟨e', he'⟩ := exists_iso_of_range_eq_comap q σ τ hστ i hi.isClosedSubgroup a hir e he
  obtain ⟨d', hd'⟩ := exists_iso_of_range_eq_comap q σ τ hστ j hj.2.1 b hjr d hd
  exact ⟨B, T, i, j, ⟨hi, hj, hr.factorHom j hle, hr.factorHom_comp j hle⟩, e', d', he', hd'⟩

end AlgClosed

end Langlands.TraceFormula.GeometricKernel
