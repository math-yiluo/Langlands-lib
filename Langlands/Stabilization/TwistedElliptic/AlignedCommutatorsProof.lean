import Langlands.Stabilization.TwistedElliptic.AlignedLiftedActions
import Langlands.Stabilization.TwistedElliptic.EnlargedTorusParts
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain

/-! # The commutators of a diagonal cover point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution Centralizer GaloisH1

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace AlignedCommutators

variable {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i} (Q : AdelicPair T)
    {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} {e : Geom G → Geom L.group} {A : T.Alignment R e}
    (B : A.Correction)

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

private theorem conjugate {H : Type*} [Group H] (a b x : H)
    (h : Commute (a * b⁻¹) (b * x * b⁻¹)) :
    a * x * a⁻¹ = b * x * b⁻¹ := by
  calc
    _ = a * b⁻¹ * (b * x * b⁻¹) * (a * b⁻¹)⁻¹ := by group
    _ = _ := by rw [h.eq, mul_inv_cancel_right]

private theorem rearrange {H : Type*} [Group H] {a g c : H}
    (h : g * (c * a) * g⁻¹ = a) : a * g * a⁻¹ = g * c := by
  calc
    _ = (g * (c * a) * g⁻¹) * g * a⁻¹ := by rw [h]
    _ = _ := by group

private theorem original (d : Geom G ≃* Geom L.group)
    (hd : ∀ x, d (onPoints T.t x) = onPoints R.t (geomIso A.t x))
    (σ : Gal F) (u : Geom G)
    (hg : ∀ x, d u * onPoints R.t (σ • geomIso A.t x) * (d u)⁻¹ =
      onPoints R.t (geomIso A.t (σ • x))) (x : Geom T.T.toGrp) :
    onPoints T.t x * u * (onPoints T.t x)⁻¹ =
      u * onPoints T.t (onPoints T.r ((geomIso A.b).symm
        (onPoints R.f (atGeom (B.Z σ) x) * atGeom (B.V σ) (onPoints T.v x)))) := by
  apply d.injective
  rw [map_mul, map_mul, map_inv, map_mul, hd, hd, ← A.cover, MulEquiv.apply_symm_apply]
  have h := hg (σ⁻¹ • x)
  rw [B.actT, smul_inv_smul, ← onPoints_smul, smul_inv_smul,
    mul_comm (geomIso A.t x), map_mul] at h
  exact rearrange h

private theorem ambient (d : Geom G ≃* Geom L.group)
    (hd : ∀ x, d (onPoints T.t x) = onPoints R.t (geomIso A.t x))
    (σ : Gal F) (m : Geom T.CI)
    (hg : let g := d (onPoints (T.lift ≫ T.πG ≫ T.dG) m)
          ∀ x, g * onPoints R.t (σ • geomIso A.t x) * g⁻¹ = onPoints R.t (geomIso A.t (σ • x)))
    (Z : overClosure Q.T.toGrp ⟶ overClosure R.Ssc.toGrp)
    (hZ : ∀ y x, Q.HasPart (onPoints Q.t y) (onPoints T.t x) → atGeom Z y = atGeom (B.Z σ) x)
    (y : Geom Q.T.toGrp) :
    onPoints Q.t y * onPoints Q.stableCover m * (onPoints Q.t y)⁻¹ =
      onPoints Q.ambientCover (onPoints T.lift m * onPoints T.tsc (atGeom
        (((Z ≫ (bc).map R.f) * ((bc).map Q.v ≫ B.V σ)) ≫ A.b.inv) y)) := by
  obtain ⟨x, hx⟩ := Q.exists_torus_part y
  have hv : onPoints Q.v y = onPoints T.v x := AdelicPair.HasPart.quotient hx
  have hz : onPoints Q.t y * (onPoints Q.j (onPoints T.t x))⁻¹ ∈
      (center Q.H).carrier _ := Q.central _ hx
  rw [conjugate _ (onPoints Q.j (onPoints T.t x)) _ (commute_of_mem_center hz _),
    WeylPoints.atGeom_comp', atGeom_mul, WeylPoints.atGeom_comp', WeylPoints.atGeom_comp',
    ← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom, hZ y x hx, hv]
  have he := congrArg (onPoints Q.j) (original B d hd σ (onPoints (T.lift ≫ T.πG ≫ T.dG) m) hg x)
  rw [map_mul, map_mul, map_inv, map_mul, ← StableIndexCount.onPoints_comp T.r T.t,
    T.r_spec] at he
  have hi (v : Geom R.Tsc.toGrp) : atGeom A.b.inv v = (geomIso A.b).symm v :=
    InnerFormCochain.geomIso_symm_apply A.b v
  rw [hi, map_mul]
  simpa only [AdelicPair.stableCover, AdelicPair.ambientCover, StableIndexCount.onPoints_comp] using he

private theorem stable (σ : Gal F) (m : Geom T.CI)
    (Z : overClosure Q.T.toGrp ⟶ overClosure R.Ssc.toGrp)
    (h : ∀ y, onPoints Q.t y * onPoints Q.stableCover m * (onPoints Q.t y)⁻¹ =
      onPoints Q.ambientCover (onPoints T.lift m * onPoints T.tsc (atGeom
        (((Z ≫ (bc).map R.f) * ((bc).map Q.v ≫ B.V σ)) ≫ A.b.inv) y)))
    (s : Geom Q.S.toGrp) :
    onPoints (Q.s ≫ Q.t) s * onPoints Q.stableCover m * (onPoints (Q.s ≫ Q.t) s)⁻¹ =
      onPoints Q.stableCover (m * onPoints T.s (atGeom (((bc).map Q.s ≫ Z) ≫ A.a.inv) s)) := by
  have hv : onPoints Q.v (onPoints Q.s s) = 1 := by
    have hs : onPoints Q.s s ∈ (SubgroupFunctor.range Q.s).carrier _ := ⟨s, rfl⟩
    rw [← Q.quotient.2.2.2, mem_range_kernelι_iff] at hs
    exact hs
  have hone : atGeom (B.V σ) 1 = 1 := by simp only [atGeom, map_one]
  have hi (v : Geom R.Ssc.toGrp) :
      atGeom A.b.inv (onPoints R.f v) = onPoints T.f (atGeom A.a.inv v) := by
    change geomIso A.b.symm _ = onPoints T.f (geomIso A.a.symm v)
    rw [InnerFormCochain.geomIso_symm_apply, InnerFormCochain.geomIso_symm_apply]
    apply (geomIso A.b).injective
    rw [MulEquiv.apply_symm_apply, ← A.stable, MulEquiv.apply_symm_apply]
  rw [StableIndexCount.onPoints_comp Q.s Q.t, h]
  simp only [WeylPoints.atGeom_comp', atGeom_mul, ← WeylPoints.onPoints_eq_atGeom,
    hv, hone, mul_one, hi]
  rw [← StableIndexCount.onPoints_comp T.f T.tsc, T.f_spec, StableIndexCount.onPoints_comp,
    ← map_mul, ← StableIndexCount.onPoints_comp]
  rfl

end AlignedCommutators

theorem alignedCommutators : AlignedCommutatorsStatement.{u} := by
  intro ext F _ _ G I _ _ i T L q M R e A B φ hφ Q E d hd k hk
  obtain ⟨Z, K, -, hZ, hK⟩ := ext A B φ hφ Q
  refine ⟨K, ?_, ?_⟩
  · intro σ s
    obtain ⟨m, hm, hg⟩ := hk σ
    have ht := AlignedCommutators.ambient Q B d hd σ m hg (Z σ) (hZ σ)
    have hs := AlignedCommutators.stable Q B σ m (Z σ) ht
    rw [← hm]
    refine ⟨_, E.stable_of_projected Q m
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map Q.s ≫ Z σ) hs _, ?_⟩
    rw [hK, atWide_comp, atWide_baseChange, wideMap_action]
  · intro σ t
    obtain ⟨m, hm, hg⟩ := hk σ
    have ht := AlignedCommutators.ambient Q B d hd σ m hg (Z σ) (hZ σ)
    let bc := GroupScheme.baseChange (toAlgebraicClosure F)
    rw [← hm]
    refine ⟨_, E.ambient_of_projected Q m
      ((Z σ ≫ bc.map R.f) * (bc.map Q.v ≫ B.V σ)) ht _, ?_⟩
    dsimp only [bc]
    rw [hK, hφ.2.2.2.2.1, atWide_mul, atWide_comp, atWide_comp,
      atWide_baseChange, atWide_baseChange, wideMap_action, map_mul]
    rfl

end Langlands.Stabilization.TwistedElliptic
