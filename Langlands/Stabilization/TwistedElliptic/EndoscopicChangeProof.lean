import Langlands.Stabilization.TwistedElliptic.EndoscopicCoverChange
import Langlands.Stabilization.TwistedElliptic.EndoscopicCochainChange
import Langlands.Stabilization.TwistedElliptic.StableGroupTransport

/-! # Naturality of the stable centralizer and ambient edge -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TorusResolution GaloisH1 GeometricEvaluation

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

namespace PreIndex

variable {I J : PreIndex L} {w : I.TorusMap J} {l : I.Lift J w}

local notation "T₁" => I.T.R.T.toGrp
local notation "S₁" => I.T.R.Tsc.toGrp
local notation "S₂" => J.T.R.Tsc.toGrp
local notation "p₁" => I.T.R.πG ≫ I.T.R.dG
local notation "p₂" => J.T.R.πG ≫ J.T.R.dG

private theorem mul_adjust {M : Type*} [Group M] {X y U Y b Z a k : M}
    (hy : X * y = U * Y * b) (hb : b * k = Z * a) :
    X * k * (k⁻¹ * y * k) = U * (Y * Z) * a := by
  calc
    _ = X * y * k := by group
    _ = U * (Y * Z) * a := by rw [hy, mul_assoc (U * Y), hb]; group

/-- The adjusted covering representative satisfies the inner twist equation. -/
theorem Lift.Correction.pull_twist (q : l.Correction) (m : CommutatorLift (p₁))
    {e : J.T.R.CG ⟶ I.T.R.CG} (he : e ≫ (p₁) = (p₂)) (σ : Gal F)
    (X : WidePoints J.T.R.CG) (U : Geom J.T.R.CG) (t : WidePoints T₁)
    (a : WidePoints S₁) (b : WidePoints S₂) (ht : action T₁ σ t = wideMap I.T.R.r a * t)
    (ha : b = atWide l.b.hom a * q.dw σ (action T₁ σ t))
    (h : ∃ y, LiftedConjugation (p₂) (GroupScheme.center L.group) (wideMap J.T.R.t (atWide l.t.hom t))
      (diagonal J.T.R.CG U) y ∧ X * y = diagonal J.T.R.CG U * action J.T.R.CG σ X *
        wideMap J.T.R.tsc b) :
    ∃ y, LiftedConjugation (p₁) (GroupScheme.center L.group) (wideMap I.T.R.t t)
      (diagonal I.T.R.CG (onPoints e U)) y ∧
      wideMap e X * l.adjust m t * y = diagonal I.T.R.CG (onPoints e U) *
        action I.T.R.CG σ (wideMap e X * l.adjust m t) * wideMap I.T.R.tsc a := by
  obtain ⟨y, hy, hxy⟩ := h
  rw [diagonal_onPoints]
  refine ⟨_, liftedConjugation_adjust (l.wide_adjust m t) (liftedConjugation_map e he hy), ?_⟩
  have h' := congrArg (wideMap e) hxy
  rw [map_mul, map_mul, map_mul, wideMap_action, wideMap_comp_apply] at h'
  rw [map_mul]
  apply mul_adjust h'
  rw [ha]
  exact q.cover_change m he σ a t ht

/-- Transport of the two-term ambient cocycle, together with equality on its three-term edge. -/
theorem edge_naturality {C : I.Space ≃ₜ* J.Space} (h : I.Transports J w C)
    (g : AdelicGroupPoints F G) (z : J.T.R.AmbientH0) (hz : J.T.HasInnerAb D g z) :
    ∃ x, I.T.HasInnerAb D g x ∧ C (I.edge x) = J.edge z := by
  obtain ⟨l⟩ := h.2.1
  obtain ⟨q⟩ := (h.2.2 l).1
  obtain ⟨φ, hφ⟩ := ((h.2.2 l).2 q).1
  obtain ⟨e, he⟩ := CommutatorLift.compare_cover J.T.R.coverG I.T.R.coverG
  obtain ⟨m⟩ := CommutatorLift.exists_of_cover I.T.R.coverG
  obtain ⟨X, t', b, U, hX, hU, hcent, hy, hb, rfl⟩ := hz
  obtain ⟨t, rfl⟩ : ∃ t, atWide l.t.hom t = t' := ⟨atWide l.t.inv t', wideIso_cancel l.t t'⟩
  let a := fun σ => atWide l.b.inv (b σ / q.dw σ (action T₁ σ t))
  have ha : ∀ σ, b σ = atWide l.b.hom (a σ) * q.dw σ (action T₁ σ t) := by
    intro σ
    unfold a
    rw [wideIso_cancel, div_mul_cancel]
  have hc := q.pull_cycle hb ha
  refine ⟨I.T.R.ambient.classOf ⟨(1, a, t), hc⟩, ?_, ?_⟩
  · refine ⟨wideMap e.hom X * l.adjust m t, t, a, onPoints e.hom ∘ U, ?_, hU.comp _, ?_,
      ?_, hc, rfl⟩
    · rw [map_mul, wideMap_comp_apply, he, mul_assoc, l.wide_adjust, hX]
    · intro σ
      rw [Function.comp_apply, onPoints_comp_apply, he]
      exact hcent σ
    · intro σ
      exact q.pull_twist m he σ X (U σ) t (a σ) (b σ) (hc.2.2.2.2 σ) (ha σ) (hy σ)
  · exact (((h.2.2 l).2 q).2 φ hφ _).symm.trans (q.pull_edge φ hφ hb ha)

end PreIndex

/-- Naturality of both the geometric stable centralizer and the ambient edge in IV.3. -/
theorem endoscopicChange : EndoscopicChangeStatement.{u} := by
  intro F _ _ L A B
  constructor
  · exact fun e p x hx => (A.mem_stableGroup_iso B e x p).mp hx
  · intro G _ θ D w C h g z hz
    exact PreIndex.edge_naturality (I := A.I) (J := B.I) (D := D) h g z hz

end Langlands.Stabilization.TwistedElliptic
