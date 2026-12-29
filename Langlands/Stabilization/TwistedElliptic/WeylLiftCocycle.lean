import Langlands.Stabilization.TwistedElliptic.WeylTwistedLattice
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsProof

/-! # The cocycle on the lifted torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.WeylLift

open GroupScheme GaloisH1 GeometricRoot TorusResolution FixedTate WeylPoints EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {S : EndoscopicTorus L}
  {D : GroupScheme (Spec (CommRingCat.of F))} {C U : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem moves_gal {x : Geom L.group} {r : MulAut S.Target} (h : S.Moves S x r)
    (σ : Gal F) : S.Moves S (σ • x) (S.gal σ * r * (S.gal σ)⁻¹) := by
  intro a
  obtain ⟨a,rfl⟩ := MulAction.surjective σ a
  obtain ⟨b,hb,ht,hn⟩ := h a
  refine ⟨σ • b,?_,?_,?_⟩
  · rw [incl_smul, incl_smul, ← smul_inv', ← smul_mul', ← smul_mul', hb]
  · have e (c : S.Points) : S.twist (σ • c) = σ • S.twist c :=
      (InnerFormTransport.smul_geomAut S.twistT σ c).symm
    rw [e, e, incl_smul, incl_smul, ← smul_inv', ← smul_mul', ← smul_mul', ht]
  · change σ • r (σ⁻¹ • S.conorm (σ • a)) = S.conorm (σ • b)
    rw [conorm_smul, conorm_smul, inv_smul_smul, hn]

private theorem carries_gal {x : Geom L.group} {r : MulAut S.Target} (h : S.Carries S x r)
    (σ : Gal F) : S.Carries S (σ • x) (S.gal σ * r * (S.gal σ)⁻¹) := by
  refine ⟨moves_gal h.1 σ,?_⟩
  rw [← smul_inv']
  exact moves_gal h.2 σ

variable {p : Geom D →* Geom L.group} {i : C.toGrp ⟶ D}

private theorem carries_of_lift (hi : IsMaximalTorus i)
    (hpre : ∀ t, p t ∈ S.incl.range ↔ t ∈ (onPoints i).range) {n : Geom D}
    {r : MulAut S.Target} (hr : S.Carries S (p n) r) :
    ∃ d : geometric C ≅ geometric C, ∀ a,
      n * onPoints i a * n⁻¹ = onPoints i (torusMulAut d a) := by
  have hnorm (t : Geom D) : t ∈ (onPoints i).range ↔ n * t * n⁻¹ ∈ (onPoints i).range := by
    rw [← hpre, ← hpre, map_mul, map_mul, map_inv]
    exact hr.normalizes (p t)
  obtain ⟨d,hd⟩ := mem_normalizerPoints_of_normalizes
    (Elliptic.DualRealization.isSplitTorus_algebraicClosure _ hi.1) i hi.2.1 hnorm
  refine ⟨d,fun a => ?_⟩
  have h := conj_onPoints_of_isNormalizingPoint i _ d hd a
  rw [MulEquiv.apply_symm_apply] at h
  exact h

private theorem same_action (hS : S.WeylProperties)
    (hpre : ∀ t, p t ∈ S.incl.range ↔ t ∈ (onPoints i).range) {m n : Geom D}
    {r : MulAut S.Target} (hm : S.Carries S (p m) r) (hn : S.Carries S (p n) r) (a) :
    m * onPoints i a * m⁻¹ = n * onPoints i a * n⁻¹ := by
  have he := hm.trans hn.symm
  rw [MulEquiv.self_trans_symm, ← map_inv, ← map_mul] at he
  obtain ⟨b,hb⟩ := (hpre _).mp ((hS.2 _).mp he)
  have hc : n⁻¹ * m * onPoints i a = onPoints i a * (n⁻¹ * m) := by
    rw [← hb, ← map_mul, ← map_mul, mul_comm b a]
  calc
    _ = n * (n⁻¹ * m * onPoints i a) * m⁻¹ := by group
    _ = _ := by rw [hc]; group

variable [NumberField F]

theorem twist_of_lifts (hS : S.Geometric) (hi : IsMaximalTorus i)
    (hpre : ∀ t, p t ∈ S.incl.range ↔ t ∈ (onPoints i).range)
    (hgal : ∀ (σ : Gal F) g, p (σ • g) = σ • p g)
    (hU : IsTorus U.toGrp) (u : geometric U ≅ geometric S.coinv)
    (n : Gal F → Geom D) (r : Gal F → MulAut S.Target)
    (hn : ∀ σ, S.Carries S (p (n σ)) (r σ))
    (hw : ∀ σ a, r σ (σ • geomIso (CommGroupScheme.groupIso u) a) =
      geomIso (CommGroupScheme.groupIso u) (σ • a)) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus T.toGrp)
      (f : geometric T ≅ geometric C), ∀ (σ : Gal F) t,
      n σ * (σ • onPoints i (geomIso (CommGroupScheme.groupIso f) t)) * (n σ)⁻¹ =
        onPoints i (geomIso (CommGroupScheme.groupIso f) (σ • t)) := by
  let w := geomIso (CommGroupScheme.groupIso u)
  have hs := S.weylProperties hS (endoscopicRoots S).1
  have hc := Elliptic.DualRealization.isSplitTorus_algebraicClosure _ hi.1
  have : Mono i.hom.hom := hi.2.1.mono_overHom
  have hinj := StableIndexCount.onPoints_injective i
  choose d hd using fun σ => carries_of_lift hi hpre (hn σ)
  have htriv (σ : Gal F) (he : ∀ a, σ • w a = w (σ • a)) : (d σ).hom = 𝟙 _ := by
    have hr : r σ = MulEquiv.refl _ := by
      apply MulEquiv.ext
      intro a
      obtain ⟨a,rfl⟩ := w.surjective a
      obtain ⟨a,rfl⟩ := MulAction.surjective σ a
      exact (congrArg (r σ) (he a).symm).trans (hw σ a)
    have h := hn σ
    rw [hr] at h
    have h' : S.Carries S (p 1) (MulEquiv.refl _) := by rw [map_one]; exact S.carries_one
    apply hom_ext_atGeom hc hc
    intro a
    rw [GeometricRoot.atGeom_id]
    apply hinj
    change onPoints i (torusMulAut (d σ) a) = _
    rw [← hd, same_action hs hpre h h', one_mul, inv_one, mul_one]
  have h1 := htriv 1 (fun a => by rw [one_smul, one_smul])
  have hm (σ τ : Gal F) : (d (σ * τ)).hom = conjugate σ (d τ).hom ≫ (d σ).hom := by
    have h : S.Carries S (p (n σ * σ • n τ)) (r (σ * τ)) := by
      rw [map_mul, hgal]
      have e : ((S.gal σ * r τ * (S.gal σ)⁻¹).trans (r σ)) = r (σ * τ) := by
        apply MulEquiv.ext
        intro a
        obtain ⟨a,rfl⟩ := MulAction.surjective (σ * τ) a
        obtain ⟨a,rfl⟩ := w.surjective a
        change r σ (σ • r τ (σ⁻¹ • (σ * τ) • w a)) = r (σ * τ) ((σ * τ) • w a)
        rw [hw, mul_smul, inv_smul_smul, hw, hw, mul_smul]
      rw [← e]
      exact (carries_gal (hn τ) σ).trans (hn σ)
    apply hom_ext_atGeom hc hc
    intro a
    obtain ⟨a,rfl⟩ := MulAction.surjective σ a
    rw [at_comp, conjugate_at]
    apply hinj
    change onPoints i (torusMulAut (d (σ * τ)) (σ • a)) =
      onPoints i (torusMulAut (d σ) (σ • torusMulAut (d τ) a))
    rw [← hd, ← hd, same_action hs hpre (hn (σ * τ)) h, onPoints_smul, onPoints_smul,
      ← hd, smul_mul', smul_mul', smul_inv', mul_inv_rev]
    group
  obtain ⟨H,hH,hfix⟩ := open_equivariant
    (Elliptic.DualRealization.isSplitTorus_algebraicClosure _ hU) S.isSplitTorus_coinv u
  obtain ⟨T,hT,f,hf⟩ := exists_twist d h1 hm hi.1 H hH (fun σ h => htriv σ (hfix σ h))
  refine ⟨T,hT,f,fun σ t => ?_⟩
  rw [← onPoints_smul, hd, hf]

end Langlands.Stabilization.TwistedElliptic.WeylLift
