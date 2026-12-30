import Langlands.Stabilization.TwistedElliptic.SpecialTranslatedFactors
import Langlands.Stabilization.TwistedElliptic.DiagonalFactors
import Langlands.Stabilization.TwistedElliptic.CoverTestConjugation

/-! # Galois comparison on the covers of a special pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialComparison

open GroupScheme Adelic Global TorusResolution GaloisH1 TestIso Enlargement.Factorization

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {F : Type u} [Field F] [NumberField F]
  {L : QuasiSplitChart F} {q r w : Geom L.group} {M : StableModel L q} {N : StableModel L r}
  {T : TorusResolution M.i} {R : TorusResolution N.i}
  {Q : Enlargement M T} {P : Enlargement N R}
  {e : Geom L.group → Geom L.group} {A : T.Alignment R e}

private theorem stable_inner {s : WidePoints P.S.toGrp} (hs : s ∈ (diagonal P.S.toGrp).range) :
    ∃ l : WidePoints R.CI, wideMap P.stableTorus s * (wideMap P.stableCover l)⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F) ∧
      ∀ g, (P.toAdelicPair.stable_action liftedConjugation).act _ (P.toAdelicPair.torus_mem s) g =
        l * g * l⁻¹ := by
  obtain ⟨v, rfl⟩ := hs
  obtain ⟨l, hl⟩ := RationalGeometric.geometric_lift (π := P.stableCover)
    (x := v ≫ P.stableTorus.hom.hom) (Z := (SubgroupFunctor.range P.i).centralizer)
    (P.local_stable_lift (TransporterConcrete.stableTorus_mem P v))
  have hh : wideMap P.stableTorus (diagonal P.S.toGrp v) *
      (wideMap P.stableCover (diagonal R.CI l))⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F) := by
    rw [wideMap_diagonal, wideMap_diagonal, ← map_inv, ← map_mul]
    exact (SubgroupFunctor.range P.i).centralizer.comp_mem _ hl
  refine ⟨_, hh, fun g => ?_⟩
  apply (P.toAdelicPair.stable_action liftedConjugation).of_rel
  have h := TransporterConcrete.lifted_neutral P.stableCover (SubgroupFunctor.range P.i).centralizer hh
    (TransporterConcrete.lifted_inner _ _ (diagonal R.CI l) g)
  rwa [inv_mul_cancel_right] at h

private theorem ratio_mul {B : Type*} [Group B] (d k s l : B) (h : Commute (s * l⁻¹) k) :
    d * (k * l)⁻¹ = d * (k * s)⁻¹ * (s * l⁻¹) := by
  calc
    _ = d * (k * s)⁻¹ * (k * (s * l⁻¹) * k⁻¹) := by group
    _ = _ := by rw [← h.eq, mul_inv_cancel_right]

variable (J : A.TestMaps (identityForm L) w)

local notation "f₀" => (onPoints N.i A.k * w)

private theorem comparison_gal (σ : Gal F) : J.group.Conjugates σ
    (diagonal L.group (f₀ * (σ • f₀)⁻¹)) := by
  have he : (identityForm L).translatedCochain f₀ σ = f₀ * (σ • f₀)⁻¹ := by
    change f₀ * 1 * (σ • f₀)⁻¹ = _
    rw [mul_one]
  rw [← he]
  exact J.gal σ

/-- The stable Galois discrepancy can be factored modulo the centralizer of
   the stable subgroup. Only its toral factor needs to be geometric. -/
theorem stable_galois (σ : Gal F) (k : WidePoints R.CI) (s : WidePoints P.S.toGrp)
    (hs : s ∈ (diagonal P.S.toGrp).range)
    (hd : P.constantPoint (f₀ * (σ • f₀)⁻¹) * (wideMap P.stableCover k * wideMap P.stableTorus s)⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F)) (g : WidePoints T.CI) :
    J.covers.stable (action T.CI σ g) = k *
      (P.toAdelicPair.stable_action liftedConjugation).act _ (P.toAdelicPair.torus_mem s)
        (action R.CI σ (J.covers.stable g)) * k⁻¹ := by
  obtain ⟨l, hl, he⟩ := stable_inner (P := P) hs
  have hc := hl _ (𝟙 _) _ (TransporterConcrete.stableCover_mem P k)
  rw [Category.id_comp] at hc
  change Commute (wideMap P.stableTorus s * (wideMap P.stableCover l)⁻¹) (wideMap P.stableCover k) at hc
  have hr : P.constantPoint (f₀ * (σ • f₀)⁻¹) * (wideMap P.stableCover (k * l))⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F) := by
    rw [map_mul (wideMap P.stableCover), ratio_mul _ _ _ _ hc]
    exact mul_mem hd hl
  have hk : ∀ (W : Over (Spec (CommRingCat.of F))) (x : W ⟶ R.CI.X),
      x ≫ ((R.lift ≫ R.πG ≫ R.dG) ≫ P.j).hom.hom = 1 → x ∈ (center R.CI).carrier W := by
    intro W x hx
    apply (enlargementCoverKernel P W).1 x
    simp only [Category.assoc] at hx
    change x ≫ (R.lift ≫ R.πG ≫ R.dG ≫ P.j).hom.hom ∈ _
    rw [hx]
    exact one_mem _
  have hh : J.stable.Conjugates σ (k * l) := by
    apply (comparison_gal J σ).lift (J.squareG.comp J.squareI)
      T.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple hk
    rw [Category.assoc, Category.assoc]
    intro V p y hy
    apply hr V p y
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    exact TransporterConcrete.stableCover_mem P x
  rw [he]
  change J.stable.wide _ = _ * (_ * action R.CI σ (J.stable.wide g) * _) * _
  rw [hh.wide]
  group

/-- On the ambient cover the unmodified comparison point acts directly. -/
theorem ambient_galois (P : Enlargement N R) (σ : Gal F) (g : WidePoints T.CG) :
    J.covers.ambient (action T.CG σ g) =
      (P.toAdelicPair.ambient_action liftedConjugation).act (P.constantPoint (f₀ * (σ • f₀)⁻¹))
        (Subgroup.mem_top _) (action R.CG σ (J.covers.ambient g)) := by
  have hd : P.constantPoint (f₀ * (σ • f₀)⁻¹) ∈ (diagonal P.H).range := by
    unfold Enlargement.constantPoint
    rw [MonoidHom.comp_apply, wideMap_diagonal]
    exact ⟨_, rfl⟩
  obtain ⟨l, -, hl, he⟩ := Diagonal.ambient_inner (P := P) hd
  have hk : ∀ (W : Over (Spec (CommRingCat.of F))) (x : W ⟶ R.CG.X),
      x ≫ ((R.πG ≫ R.dG) ≫ P.j).hom.hom = 1 → x ∈ (center R.CG).carrier W := by
    intro W x hx
    apply (enlargementCoverKernel P W).2.1 x
    rw [Category.assoc] at hx
    change x ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom ∈ _
    rw [hx]
    exact one_mem _
  have hh : J.ambient.Conjugates σ l := by
    apply (comparison_gal J σ).lift J.squareG
      T.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple hk
    rw [Category.assoc]
    exact fun V p y _ => hl V p y
  rw [he]
  exact hh.wide g

end Langlands.Stabilization.TwistedElliptic.SpecialComparison
