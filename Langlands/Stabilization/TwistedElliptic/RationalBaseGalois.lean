import Langlands.Stabilization.TwistedElliptic.RationalBasePointProof
import Langlands.Stabilization.TwistedElliptic.DiagonalFactors
import Langlands.Stabilization.TwistedElliptic.CoverTestConjugation

/-! # The two Galois discrepancies at the rational base point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment.TestMaps
open GroupScheme Adelic Global GaloisH1 Enlargement.Factorization
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
    {e : Geom G → Geom L.group} {A : T.Alignment R e} {w : Geom L.group}
    (N : A.TestMaps D w) {O : P.Factorization D (P.constantPoint (onPoints M.i A.k * w))}

private theorem stable_comm {s : WidePoints P.H} (hs : s ∈
    (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F)) (k : WidePoints R.CI) :
    Commute s (wideMap P.stableCover k) := by
  have h := hs _ (𝟙 _) _ (TransporterConcrete.stableCover_mem P k)
  rwa [Category.id_comp] at h

private theorem ratio_eq {K : Type*} [Group K] (b k s l : K) (h : Commute (s * l⁻¹) k) :
    b * k * s * (k * l)⁻¹ = b * (s * l⁻¹) := by
  calc
    _ = b * (k * (s * l⁻¹) * k⁻¹) := by group
    _ = _ := by rw [← h.eq, mul_inv_cancel_right]

private theorem stable_ratio (σ : Gal F) (l : WidePoints R.CI)
    (hl : wideMap P.stableTorus (O.s σ) * (wideMap P.stableCover l)⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F)) :
    P.discrepancy D (P.constantPoint (onPoints M.i A.k * w)) σ *
      (wideMap P.stableCover (O.k σ * l))⁻¹ ∈
        (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F) := by
  have hb := (enlargementCentre P).2.2 _ (O.centerJ σ)
  rw [O.discrepancy_eq, map_mul (wideMap P.stableCover), ratio_eq _ _ _ _ (stable_comm hl (O.k σ))]
  exact mul_mem hb hl

private theorem ambient_ratio (σ : Gal F) (l : WidePoints R.CG)
    (hl : O.residual σ * (wideMap P.ambientCover l)⁻¹ ∈ (center P.H).carrier (geomAdelicSpec F)) :
    P.discrepancy D (P.constantPoint (onPoints M.i A.k * w)) σ *
      (wideMap P.ambientCover (wideMap R.lift (O.k σ) * l))⁻¹ ∈
        (center P.H).carrier (geomAdelicSpec F) := by
  have hz := (enlargementCentre P).1 _ (O.central σ)
  have hb := stable_comm ((enlargementCentre P).2.2 _ (O.centerJ σ)) (O.k σ)
  have ha : Commute (O.residual σ * (wideMap P.ambientCover l)⁻¹)
      (wideMap P.stableCover (O.k σ)) := commute_of_mem_center hl _
  have he : wideMap P.ambientCover (wideMap R.lift (O.k σ)) = wideMap P.stableCover (O.k σ) :=
    (wideMap_comp _ _ _).symm
  have hd : P.discrepancy D (P.constantPoint (onPoints M.i A.k * w)) σ =
      P.constantPoint (O.z σ) * wideMap P.stableCover (O.k σ) * O.residual σ := by
    rw [O.discrepancy_eq, hb.eq, (commute_of_mem_center hz _).eq,
      mul_assoc _ (P.constantPoint (O.z σ)),
      (commute_of_mem_center hz _).eq, Enlargement.Factorization.residual, inv_mul_cancel_right,
      mul_assoc]
  rw [hd, map_mul (wideMap P.ambientCover), he, ratio_eq _ _ _ _ ha]
  exact mul_mem hz hl

private theorem conjugates (σ : Gal F) : N.group.Conjugates σ
    (diagonal L.group (D.translatedCochain (onPoints M.i A.k * w) σ)) := N.gal σ

private theorem discrepancy_eq (P : Enlargement M R) (D : TwistedInnerForm θ L)
    (w : Geom L.group) (σ : Gal F) :
    wideMap P.j (diagonal L.group (D.translatedCochain w σ)) =
      P.discrepancy D (P.constantPoint w) σ := by
  rw [RationalGeometric.discrepancy]
  rfl

theorem stable_gal (h : O.Diagonal) (σ : Gal F) (g : WidePoints T.CI) :
    N.covers.stable (action T.CI σ g) =
      O.k σ * O.stableTwist σ (N.covers.stable g) * (O.k σ)⁻¹ := by
  obtain ⟨l, -, hl, he⟩ := h.stable_inner σ
  have hk : ∀ (W : Over (Spec (CommRingCat.of F))) (x : W ⟶ R.CI.X),
      x ≫ ((R.lift ≫ R.πG ≫ R.dG) ≫ P.j).hom.hom = 1 → x ∈ (center R.CI).carrier W := by
    intro W x hx
    apply (enlargementCoverKernel P W).1 x
    simp only [Category.assoc] at hx
    change x ≫ (R.lift ≫ R.πG ≫ R.dG ≫ P.j).hom.hom ∈ _
    rw [hx]
    exact one_mem _
  have hr := stable_ratio σ l hl
  have hh : N.stable.Conjugates σ (O.k σ * l) := by
    apply (N.conjugates σ).lift (N.squareG.comp N.squareI)
      T.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple hk
    rw [discrepancy_eq, Category.assoc, Category.assoc]
    intro V p y hy
    apply hr V p y
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    exact TransporterConcrete.stableCover_mem P x
  rw [he]
  change N.stable.wide _ = _ * (_ * action R.CI σ (N.stable.wide g) * _) * _
  rw [hh.wide]
  group

theorem ambient_gal (h : O.Diagonal) (σ : Gal F) (g : WidePoints T.CG) :
    N.covers.ambient (action T.CG σ g) =
      wideMap R.lift (O.k σ) * O.ambientTwist σ (N.covers.ambient g) *
        (wideMap R.lift (O.k σ))⁻¹ := by
  obtain ⟨l, -, hl, he⟩ := Diagonal.ambient_inner (P := P) (h.residual_diag σ)
  have hk : ∀ (W : Over (Spec (CommRingCat.of F))) (x : W ⟶ R.CG.X),
      x ≫ ((R.πG ≫ R.dG) ≫ P.j).hom.hom = 1 → x ∈ (center R.CG).carrier W := by
    intro W x hx
    apply (enlargementCoverKernel P W).2.1 x
    rw [Category.assoc] at hx
    change x ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom ∈ _
    rw [hx]
    exact one_mem _
  have hr := ambient_ratio σ l hl
  have hh : N.ambient.Conjugates σ (wideMap R.lift (O.k σ) * l) := by
    apply (N.conjugates σ).lift N.squareG
      T.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple hk
    rw [discrepancy_eq, Category.assoc]
    exact fun V p y _ => hr V p y
  change N.ambient.wide _ = _ * ((P.toAdelicPair.ambient_action liftedConjugation).act
    (O.residual σ) (Subgroup.mem_top _) (action R.CG σ (N.ambient.wide g))) * _
  rw [he, hh.wide]
  group

theorem base (h : O.Diagonal) (hr : O.Represents 1) : N.covers.Base O := by
  obtain ⟨d, b, -, -, hd, hb, -⟩ := hr
  exact ⟨h.stable_defect hd, h.ambient_defect hb, N.stable_gal h, N.ambient_gal h⟩

end Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment.TestMaps
