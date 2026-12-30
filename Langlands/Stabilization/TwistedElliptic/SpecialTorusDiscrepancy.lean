import Langlands.Stabilization.TwistedElliptic.SpecialTranslationActions

/-! # Conjugation on the original torus by the translating cover element -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialComparison

open GroupScheme Adelic Global TorusResolution GaloisH1 TestIso InnerFormTransport SpecialPrenormInner

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q r w : Geom L.group} {M : StableModel L q} {N : StableModel L r}
  {T : TorusResolution M.i} {R : TorusResolution N.i}
  {Q : Enlargement M T} {P : Enlargement N R} {x : WidePoints Q.H} {z : WidePoints P.H}
  {e : Geom L.group → Geom L.group} {A : T.Alignment R e}

private theorem torus_mem (P : Enlargement N R) (u : Geom R.T.toGrp) :
    P.constantPoint (onPoints R.t u) ∈ (wideMap P.t).range := by
  refine ⟨wideMap P.incl (diagonal R.T.toGrp u), ?_⟩
  rw [← wideMap_comp, P.incl_spec, wideMap_comp, wideMap_diagonal]
  rfl

private theorem commute (P : Enlargement N R) {a b : WidePoints P.H}
    (ha : a ∈ (wideMap P.t).range) (hb : b ∈ (wideMap P.t).range) : Commute a b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  change wideMap P.t u * wideMap P.t v = wideMap P.t v * wideMap P.t u
  rw [← map_mul, ← map_mul, mul_comm]

private theorem remove_torus {B : Type*} [Group B] {c d b k t x y : B}
    (h : c * d = b * k * t) (hd : d * x * d⁻¹ = y)
    (hc : Commute c y) (hb : Commute b y) (ht : Commute t x) : k * x * k⁻¹ = y := by
  have e : b * (k * x * k⁻¹) * b⁻¹ = y := by
    calc
      _ = b * k * (t * x * t⁻¹) * (b * k)⁻¹ := by rw [ht.eq, mul_inv_cancel_right]; group
      _ = (b * k * t) * x * (b * k * t)⁻¹ := by group
      _ = c * (d * x * d⁻¹) * c⁻¹ := by rw [← h]; group
      _ = y := by rw [hd, hc.eq, mul_inv_cancel_right]
  calc
    _ = b⁻¹ * (b * (k * x * k⁻¹) * b⁻¹) * b := by group
    _ = y := by rw [e, mul_assoc, ← hb.eq, inv_mul_cancel_left]

variable {f : Geom L.group} {J : A.TestMaps (identityForm L) w}

private theorem cover_projection (P : Enlargement N R)
    (hg : J.group = ofClosure (transport (identityForm L) f)) (m : Geom T.CI) :
    P.constantPoint (f * onPoints (T.lift ≫ T.πG ≫ T.dG) m * f⁻¹) =
      wideMap P.stableCover (J.covers.stable (diagonal T.CI m)) := by
  have h := (J.squareG.comp J.squareI).wide (diagonal T.CI m)
  have hc (v : Geom L.group) : J.group.wide (diagonal L.group v) =
      diagonal L.group (f * v * f⁻¹) := by
    rw [hg, TestIso.wide, test_conj, Category.id_comp, map_mul, map_mul, map_inv]
  rw [wideMap_diagonal, hc] at h
  change wideMap P.j (diagonal L.group _) = _
  erw [h]
  rw [← wideMap_comp, Category.assoc, Category.assoc]
  rfl

namespace Translation

variable {E : A.Covers} {H : E.Matching Q.toAdelicPair P (identityForm L) w (P.constantPoint f)}
  {C : Q.Factorization D x} {O : P.Factorization D (z * P.constantPoint f)}
  (V : Translation H C O)

private theorem torus_action (ha : ∀ u, f * onPoints T.t u * f⁻¹ = onPoints R.t (geomIso A.t u))
    (σ : Gal F) (u : Geom T.T.toGrp) :
    wideMap P.stableCover (V.k σ) * P.constantPoint (onPoints R.t (σ • geomIso A.t u)) *
      (wideMap P.stableCover (V.k σ))⁻¹ = P.constantPoint (onPoints R.t (geomIso A.t (σ • u))) := by
  obtain ⟨v, hv⟩ := (enlargementCentre Q).2.1 _ (C.centerJ σ)
  obtain ⟨v', hv'⟩ := (enlargementCentre P).2.1 _ (O.centerJ σ)
  change onPoints T.t v = C.b σ at hv
  change onPoints R.t v' = O.b σ at hv'
  apply remove_torus (V.change σ)
  · rw [← map_mul, ← map_inv, ← map_mul]
    apply congrArg P.constantPoint
    rw [onPoints_smul, ← ha, ← ha, onPoints_smul, smul_mul', smul_mul', smul_inv']
    group
  · rw [← hv, ha]
    exact commute P (torus_mem P _) (torus_mem P _)
  · rw [← hv']
    exact commute P (torus_mem P _) (torus_mem P _)
  · apply commute P _ (torus_mem P _)
    exact ⟨wideMap P.s (V.s₀ σ), (wideMap_comp _ _ _).symm⟩

end Translation

local notation "f₀" => (onPoints N.i A.k * w)

/-- The lifted comparison gives a geometric element on the source stable
cover representing the Galois conjugator of the original ambient torus. -/
theorem torus_discrepancy {C : Q.Factorization D x}
    {O : P.Factorization D (z * P.constantPoint f₀)}
    (V : Translation (J.matching Q.toAdelicPair P) C O)
    (hg : J.group = ofClosure (transport (identityForm L) f₀))
    (ha : ∀ u, f₀ * onPoints T.t u * f₀⁻¹ = onPoints R.t (geomIso A.t u))
    (hs : ∀ g, J.covers.stable g ∈ (diagonal R.CI).range ↔ g ∈ (diagonal T.CI).range)
    (σ : Gal F) :
    ∃ m : Geom T.CI, J.covers.stable (diagonal T.CI m) = V.k σ ∧
      ∀ u, let a := MulAut.conj f₀ (onPoints (T.lift ≫ T.πG ≫ T.dG) m)
           a * onPoints R.t (σ • geomIso A.t u) * a⁻¹ = onPoints R.t (geomIso A.t (σ • u)) := by
  obtain ⟨g, he⟩ := J.covers.stable.surjective (V.k σ)
  obtain ⟨m, rfl⟩ := (hs g).mp (he.symm ▸ V.geom_k σ)
  refine ⟨m, he, fun u => ?_⟩
  have hinj : Function.Injective P.constantPoint := by
    intro a b h
    have : Mono P.j.hom.hom := P.closedJ.mono_overHom
    apply (adelicChartDescent D).2.2.2
    exact (cancel_mono P.j.hom.hom).mp h
  apply hinj
  dsimp only [MulAut.conj_apply]
  have hp := cover_projection P (J := J) hg m
  rw [he] at hp
  rw [map_mul, map_mul, map_inv, hp]
  exact V.torus_action ha σ u

end Langlands.Stabilization.TwistedElliptic.SpecialComparison
