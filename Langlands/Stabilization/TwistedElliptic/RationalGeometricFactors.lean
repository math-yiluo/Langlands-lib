import Langlands.Stabilization.TwistedElliptic.PreservedPairCentre
import Langlands.Stabilization.TwistedElliptic.EnlargementToralLift
import Langlands.Stabilization.TwistedElliptic.EnlargementCoverPoints

/-! # Geometric factorizations of the rational transporter -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Adelic
universe u
namespace RationalGeometric

set_option backward.isDefEq.respectTransparency false
variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

private abbrev geomBase (F : Type u) [Field F] :=
  (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))

local notation "pt" => geomBase F

omit [NumberField F] in
/-- Specialize a local lift to a lift over the algebraic closure. -/
theorem geometric_lift {π : G ⟶ H} {Z : SubgroupFunctor H} {x : Geom H}
    (h : ∃ (W : Over (Spec (CommRingCat.of F))) (p : W ⟶ pt) (k : W ⟶ G.X),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      (p ≫ x) * (k ≫ π.hom.hom)⁻¹ ∈ Z.carrier W) :
    ∃ k : Geom G, x * (k ≫ π.hom.hom)⁻¹ ∈ Z.carrier pt := by
  obtain ⟨W, p, k, -, hs, hf, hk⟩ := h
  obtain ⟨w, hw⟩ := exists_lift_of_surjective (K := AlgebraicClosure F) p.left (𝟙 _)
  have hw' : w ≫ p.left = 𝟙 (pt).left := hw
  let a : pt ⟶ W := Over.homMk w (by
    rw [← Over.w p, reassoc_of% hw']
    exact Category.id_comp (pt).hom)
  have ha : a ≫ p = 𝟙 _ := Over.OverMorphism.ext hw'
  refine ⟨a ≫ k, ?_⟩
  have h' := Z.comp_mem a hk
  rwa [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, ha, Category.id_comp,
    ← Category.assoc] at h'

/-- A closed inclusion reflects the property of being geometric. -/
theorem diagonal_of_map {f : G ⟶ H} (hf : IsClosedSubgroup f) {x : WidePoints G}
    (hx : wideMap f x ∈ (diagonal H).range) : x ∈ (diagonal G).range := by
  obtain ⟨y, hy⟩ := hx
  let K := AlgebraicClosure F
  let inc : K →ₐ[F] GeomAdeles F := Algebra.TensorProduct.includeLeft
  let u := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom inc).op
  have hinj : Function.Injective inc := Algebra.TensorProduct.includeLeft_injective
    (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F)
  have : Nontrivial (GeomAdeles F) := hinj.nontrivial
  obtain ⟨a⟩ := (inferInstance : Nonempty (PrimeSpectrum (GeomAdeles F)))
  have hu : u.left a = IsLocalRing.closedPoint K :=
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  change u ≫ y = x ≫ f.hom.hom at hy
  have ha : f.hom.hom.left (x.left a) = y.left (IsLocalRing.closedPoint K) := by
    rw [← hu]
    exact congrArg (fun g => g.left a) hy.symm
  have : IsClosedImmersion f.hom.hom.left := hf
  obtain ⟨t, ht⟩ := TorsionDetermination.exists_lift_of_mem_range f.hom.hom.left y.left ha
  have hgeom : ∃ r : Geom G, G.affinePointsTarget f _ r = y := by
    refine ⟨Over.homMk t ?_, Over.OverMorphism.ext ht⟩
    rw [← Over.w f.hom.hom]
    exact (Category.assoc t f.hom.hom.left H.X.hom).symm.trans
      ((congrArg (· ≫ H.X.hom) ht).trans (Over.w y))
  obtain ⟨r, rfl⟩ := hgeom
  refine ⟨r, ?_⟩
  have := hf.mono_overHom
  apply (cancel_mono f.hom.hom).mp
  change wideMap f (diagonal G r) = wideMap f x
  rw [wideMap_diagonal]
  exact hy

variable (P : Enlargement M R)

private theorem stable_mem {c : Geom L.group} (hc : c ∈ L.I q) :
    c ≫ P.j.hom.hom ∈ (SubgroupFunctor.range P.i).carrier pt := by
  obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hc
  have hmem : rationalPoints.map (L.stableInclusion q) r ∈
      (SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map M.i)).carrier
        (Over.mk (𝟙 _)) := by
    rw [M.geometric]
    exact ⟨r, rfl⟩
  obtain ⟨r', hr'⟩ := SubgroupFunctor.mem_range.mp hmem
  change geomEquiv L.group (rationalPoints.map (L.stableInclusion q) r) ∈
    ((SubgroupFunctor.range P.i).comap P.j).carrier pt
  rw [P.restrict, ← hr']
  exact ⟨geomEquiv M.I r', (GaloisPointComparison.baseChangeCoeffEquiv_map F
    (AlgebraicClosure F) M.i r').symm⟩

private theorem toral_of_centralizes {r : Geom L.group}
    (h : r ≫ P.j.hom.hom ∈ (SubgroupFunctor.range P.i).centralizer.carrier pt) :
    r ≫ P.j.hom.hom ∈ (SubgroupFunctor.range P.t).carrier pt := by
  change r ∈ ((SubgroupFunctor.range P.t).comap P.j).carrier pt
  rw [P.restrictT, R.centralizes]
  intro V f g hg
  have hg' := hg.1
  rw [← P.restrict] at hg'
  have := P.closedJ.mono_overHom
  unfold Commute SemiconjBy
  apply (cancel_mono P.j.hom.hom).mp
  rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc]
  exact (h V f _ hg').eq

/-- Split a stable geometric point using a geometric stable lift. -/
theorem stable_factor {c : Geom L.group} (hc : c ∈ L.I q) :
    ∃ (k : Geom R.CI) (s : Geom P.S.toGrp), P.constantPoint c =
      wideMap P.stableCover (diagonal R.CI k) * wideMap P.stableTorus (diagonal P.S.toGrp s) := by
  have hc' := stable_mem P hc
  obtain ⟨k, hk⟩ := geometric_lift (π := P.stableCover) (x := c ≫ P.j.hom.hom)
    (Z := (SubgroupFunctor.range P.i).centralizer) (P.local_stable_lift hc')
  let y := k ≫ P.stableCover.hom.hom
  let r := c * (k ≫ (R.lift ≫ R.πG ≫ R.dG).hom.hom)⁻¹
  have hr : r ≫ P.j.hom.hom = (c ≫ P.j.hom.hom) * y⁻¹ := by
    simp only [r, y, MonObj.mul_comp, GrpObj.inv_comp, Enlargement.stableCover,
      Enlargement.ambientCover, Grp.comp_hom_hom, Category.assoc]
  rw [← hr] at hk
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp (toral_of_centralizes P hk)
  have ht' : t ∈ (SubgroupFunctor.range P.s).carrier pt := by
    rw [P.intersection, SubgroupFunctor.mem_comap, ht, hr]
    exact mul_mem hc' (inv_mem (P.stableCover_mem k))
  obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp ht'
  have he : s ≫ P.stableTorus.hom.hom = r ≫ P.j.hom.hom := by
    rw [Enlargement.stableTorus, Grp.comp_hom_hom, ← Category.assoc, ht]
  have hcomm : Commute (r ≫ P.j.hom.hom) y := by
    simpa only [Category.id_comp] using hk _ (𝟙 _) y (P.stableCover_mem k)
  refine ⟨k, s, ?_⟩
  change wideMap P.j (diagonal _ c) = _
  rw [wideMap_diagonal, wideMap_diagonal, wideMap_diagonal, ← map_mul]
  apply congrArg (diagonal P.H)
  change c ≫ P.j.hom.hom = y * (s ≫ P.stableTorus.hom.hom)
  rw [he, ← hcomm.eq, hr, inv_mul_cancel_right]

/-- The geometric central factor of a lift lies in the maximal torus. -/
theorem ambient_factor (w : Geom L.group) : ∃ (X : Geom R.CG) (t : Geom P.T.toGrp),
    P.constantPoint w = wideMap P.ambientCover (diagonal R.CG X) *
      wideMap P.t (diagonal P.T.toGrp t) := by
  obtain ⟨X, z, hz, hX⟩ := geometricCoverFactorization R w
  have ht : z ∈ ((SubgroupFunctor.range P.t).comap P.j).carrier pt := by
    rw [P.restrictT, R.centralizes]
    exact fun V f x _ => mem_center.mp hz V f x
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp (SubgroupFunctor.mem_comap.mp ht)
  refine ⟨X, t, ?_⟩
  change wideMap P.j (diagonal _ w) = _
  rw [wideMap_diagonal, wideMap_diagonal, wideMap_diagonal, ← map_mul]
  apply congrArg (diagonal P.H)
  rw [hX]
  simp only [affinePointsTarget_apply, MonObj.mul_comp, ht, Enlargement.ambientCover,
    Grp.comp_hom_hom, Category.assoc]

end RationalGeometric
end Langlands.Stabilization.TwistedElliptic
