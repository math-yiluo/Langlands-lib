import Langlands.Stabilization.TwistedElliptic.SpecialMatchedDiscrepancy
import Langlands.Stabilization.TwistedElliptic.TransporterClassProof

/-! # Translating factorizations between special representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialComparison

open GroupScheme Adelic Global TorusResolution GaloisH1 TestIso InnerFormTransport SpecialPrenormInner

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q r y : Geom L.group} {M : StableModel L q} {N : StableModel L r}
  {T : TorusResolution M.i} {R : TorusResolution N.i}
  {Q : Enlargement M T} {P : Enlargement N R} {x : WidePoints Q.H} {z : WidePoints P.H}
  {e : Geom L.group → Geom L.group} {A : T.Alignment R e}

theorem descent_factorization (hd : Q.Descent D)
    {a : Q.Space D} (hx : Quotient.mk _ x = a.val) :
    ∃ C : Q.Factorization D x, D.Descent q C.b := by
  obtain ⟨ht, C₀, _⟩ := (hd.2.2 a).2 x hx
  obtain ⟨b, hb, hq', hz, hr⟩ := a.property x hx
  obtain ⟨C, _, _, he⟩ := Enlargement.exists_factorization_with C₀ ((ht _).mpr rfl) hb hz hr
  exact ⟨C, by rw [he]; exact hq'⟩

variable {E : A.Covers} {f : Geom L.group}
  {H : E.Matching Q.toAdelicPair P (identityForm L) y (P.constantPoint f)}
  {C : Q.Factorization D x} {O : P.Factorization D (z * P.constantPoint f)}

/-- The two torus points matched by the test maps and the geometric
corrections to be multiplied into them. -/
structure Translation (H : E.Matching Q.toAdelicPair P (identityForm L) y (P.constantPoint f))
    (C : Q.Factorization D x) (O : P.Factorization D (z * P.constantPoint f)) where
  t : WidePoints P.T.toGrp
  ht : H.rel (wideMap Q.t C.t) (wideMap P.t t)
  point : z = wideMap P.ambientCover (E.ambient C.X) * wideMap P.t t
  s : Gal F → WidePoints P.S.toGrp
  hs : ∀ σ, H.rel (wideMap Q.stableTorus (C.s σ)) (wideMap P.stableTorus (s σ))
  s_cont : IsLocallyConstant s
  discrepancy : ∀ σ, P.discrepancy D (z * P.constantPoint f) σ =
    wideMap P.stableCover (E.stable (C.k σ)) * wideMap P.stableTorus (s σ) *
      P.constantPoint (f * C.b σ * (σ • f)⁻¹)
  p : WidePoints R.CG
  t₀ : WidePoints P.T.toGrp
  geom_p : p ∈ (diagonal R.CG).range
  geom_t : t₀ ∈ (diagonal P.T.toGrp).range
  ambient : P.constantPoint f = wideMap P.ambientCover p * wideMap P.t t₀
  k : Gal F → WidePoints R.CI
  s₀ : Gal F → WidePoints P.S.toGrp
  k_cont : IsLocallyConstant k
  s₀_cont : IsLocallyConstant s₀
  geom_k : ∀ σ, k σ ∈ (diagonal R.CI).range
  geom_s : ∀ σ, s₀ σ ∈ (diagonal P.S.toGrp).range
  stable : ∀ σ, P.constantPoint (f * C.b σ * (σ • f)⁻¹) =
    P.constantPoint (O.b σ) * wideMap P.stableCover (k σ) * wideMap P.stableTorus (s₀ σ)

namespace Translation

variable (V : Translation H C O)

private theorem point_eq : z * P.constantPoint f =
    wideMap P.ambientCover (E.ambient C.X * E.ambientAct Q.toAdelicPair C.t V.p) *
      wideMap P.t (V.t * V.t₀) := by
  have h : wideMap P.ambientCover (E.ambientAct Q.toAdelicPair C.t V.p) =
      wideMap P.t V.t * wideMap P.ambientCover V.p * (wideMap P.t V.t)⁻¹ := by
    rw [← H.ambientAct _ _ V.ht]
    exact P.toAdelicPair.ambient_project _ _ _
      ((P.toAdelicPair.ambient_action liftedConjugation).spec _ (Subgroup.mem_top _) _)
  conv_lhs => rw [V.point, V.ambient]
  rw [map_mul, map_mul, h]
  group

private theorem discrepancy_eq (σ : Gal F) : P.discrepancy D (z * P.constantPoint f) σ =
    P.constantPoint (O.b σ) * wideMap P.stableCover
      (E.stable (C.k σ) * E.stableAct Q.toAdelicPair (C.s σ) (V.k σ)) *
      wideMap P.stableTorus (V.s σ * V.s₀ σ) := by
  have h : wideMap P.stableCover (E.stableAct Q.toAdelicPair (C.s σ) (V.k σ)) =
      wideMap P.stableTorus (V.s σ) * wideMap P.stableCover (V.k σ) *
        (wideMap P.stableTorus (V.s σ))⁻¹ := by
    rw [← H.stableAct _ _ (V.hs σ)]
    exact P.toAdelicPair.stable_project _ (P.toAdelicPair.torus_mem _) _ _
      ((P.toAdelicPair.stable_action liftedConjugation).spec _ (P.toAdelicPair.torus_mem _) _)
  have hc := (enlargementCentre P).2.2 _ (O.centerJ σ) _ (𝟙 _) _
    (mul_mem (P.toAdelicPair.stableCover_mem_range (E.stable (C.k σ)))
      (P.toAdelicPair.torus_mem (V.s σ)))
  rw [Category.id_comp] at hc
  rw [V.discrepancy, V.stable, map_mul, map_mul, h, ← mul_assoc, ← mul_assoc]
  erw [← hc.eq]
  group
  rfl

/-- Keep the target lift of the twist and its central descent cochain, and
translate both cover factors using the source torus actions. -/
def product : P.Factorization D (z * P.constantPoint f) where
  U := O.U
  z := O.z
  U_cont := O.U_cont
  z_cont := O.z_cont
  central := O.central
  twist_eq := O.twist_eq
  X := E.ambient C.X * E.ambientAct Q.toAdelicPair C.t V.p
  t := V.t * V.t₀
  point_eq := V.point_eq
  b := O.b
  k := fun σ => E.stable (C.k σ) * E.stableAct Q.toAdelicPair (C.s σ) (V.k σ)
  s := fun σ => V.s σ * V.s₀ σ
  b_cont := O.b_cont
  k_cont := by
    apply (C.k_cont.comp E.stable).mul
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [C.s_cont.eventually_eq σ, V.k_cont.eventually_eq σ] with τ h₁ h₂
    rw [h₁, h₂]
  s_cont := V.s_cont.mul V.s₀_cont
  centerJ := O.centerJ
  discrepancy_eq := V.discrepancy_eq

theorem quotient {φ : T.tori.classes.Transport R.tori.classes} {B : A.Correction}
    (hφ : A.Induces B φ) : proj R.V (wideMap P.v V.product.t) = φ.c (proj T.V (wideMap Q.v C.t)) := by
  change proj R.V (wideMap P.v (V.t * V.t₀)) = _
  obtain ⟨t₀, ht⟩ := V.geom_t
  rw [map_mul, ← ht, wideMap_diagonal, Adelic.proj_mul_diagonal, H.quotient _ _ V.ht, hφ.2.2.1]
  rfl

end Translation

/-- Choose the matched representative before taking either of the two
defects. -/
theorem exists_translation {a : Q.Space D} {b : P.Space D}
    (hab : Enlargement.Related D Q P y a b) (h : D.Identifies q r y)
    (hQ : Q.Descent D) (hP : P.Descent D) (hx : Quotient.mk _ x = a.val)
    (J : A.TestMaps (identityForm L) y⁻¹)
    (hg : J.group = ofClosure (transport (identityForm L) (onPoints N.i A.k * y⁻¹))) :
    let f := onPoints N.i A.k * y⁻¹
    ∃ (C : Q.Factorization D x) (z : WidePoints P.H),
      Quotient.mk _ (z * P.constantPoint f) = b.val ∧
      ∃ O : P.Factorization D (z * P.constantPoint f),
        Nonempty (Translation (J.matching Q.toAdelicPair P) C O) := by
  let f := onPoints N.i A.k * y⁻¹
  let H := J.matching Q.toAdelicPair P
  obtain ⟨C, hb⟩ := descent_factorization hQ hx
  obtain ⟨t, ht⟩ := H.torus C.t
  let z := wideMap P.ambientCover (J.covers.ambient C.X) * wideMap P.t t
  have hz : H.rel x z := by
    have hh := H.mul (H.cover C.X) ht
    change H.rel (wideMap Q.ambientCover C.X * wideMap Q.t C.t) z at hh
    rwa [← C.point_eq] at hh
  have hz' : Quotient.mk _ (z * P.constantPoint f) = b.val := by
    apply matched_coset hab hx A.k
    rw [← hg]
    exact hz
  obtain ⟨O, hb'⟩ := descent_factorization hP hz'
  have hl := Enlargement.discrepancy_locallyConstant (((hP.2.2 b).2 _ hz').1 _ |>.mpr rfl)
  obtain ⟨s, hs, hm, hd⟩ := matched_stable H (matching_constants J hg Q P) C hz hl
  obtain ⟨p, t₀, hp⟩ := RationalGeometric.ambient_factor P f
  obtain ⟨k, s₀, hk, hs₀, hkg, hsg, he⟩ :=
    h.adjusted_factors P A.k C.b_cont hb C.centerJ O.b_cont hb' O.centerJ
  exact ⟨C, z, hz', O, ⟨⟨t, ht, rfl, s, hm, hs, hd, diagonal R.CG p, diagonal P.T.toGrp t₀,
    ⟨p, rfl⟩, ⟨t₀, rfl⟩, hp, k, s₀, hk, hs₀, hkg, hsg, he⟩⟩⟩

end Langlands.Stabilization.TwistedElliptic.SpecialComparison
