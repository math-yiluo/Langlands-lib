import Langlands.Stabilization.TwistedElliptic.ToralLocal
import Langlands.Stabilization.TwistedElliptic.ToralGood

/-! # Adelic toral neutralization with prescribed infinite components -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter NumberField
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.Neutralization

open Global GroupScheme Elliptic.AdelicLocalization Adelic
open Approximation (Level res lc onto)
open scoped Approximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]

namespace ToralData

variable {C H : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (A : ToralData C H T)

private def Solutions (p : Pl F) (f : Gal F → Gal F → At p C) : Prop :=
  IsLocallyConstant f ∧ (∀ h, IsLocallyConstant (f h)) ∧
  (∀ (σ : Γ F p) g h, σ • f h g = f h (down F p σ * g)) ∧
  ∀ g h l, f h g * A.B p g h (f l (g * h)) * A.V p g h l = f (h * l) g

private abbrev family (p : Pl F) (x : Gal F → WidePoints C) := fun h g => ev p C g (x h)

private theorem projected (hC : IsSimplyConnected C) (p : Pl F) (x : Gal F → WidePoints C)
    (hx : IsLocallyConstant x)
    (he : ∀ g h l, ev p C g (x h) * A.B p g h (ev p C (g*h) (x l)) * A.V p g h l =
      ev p C g (x (h*l))) : A.Solutions p (family p x) := by
  have hred := hC.isSemisimple.isConnectedReductive
  have := hred.smooth
  have := hred.isAffineHom
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  exact ⟨hx.comp (fun t g => ev p C g t), fun h => ev_lc p C (x h),
    fun σ g h => ev_act p C σ g (x h), he⟩

private theorem almost_all (hC : IsSimplyConnected C) (hT : IsTorus T.toGrp) :
    ∃ x : Gal F → WidePoints C, IsLocallyConstant x ∧
      ∀ᶠ v in cofinite, A.Solutions (.inl v) (family (.inl v) x) := by
  obtain ⟨b,hl,hb⟩ := good_solution T hT A.z A.zlc A.coc
  refine ⟨fun h => wideMap A.j (b h), hl.comp (wideMap A.j), ?_⟩
  filter_upwards [hb] with v hv
  apply A.projected hC _ _ (hl.comp (wideMap A.j))
  intro g h l
  unfold V
  simp only [Function.comp_apply]
  rw [ev_map, ev_map, ev_map, B_torus, ← map_mul, ← map_mul, hv]

private theorem specialize (p : Pl F) (x : Gal F → WidePoints C) (g h l : Gal F)
    {y : WidePoints C} (hy : LiftedConjugation A.π A.I.centralizer (A.s h) (Adelic.action C h (x l)) y) :
    ev p C g (x h * y * wideMap A.j (A.z (h,l))) =
      ev p C g (x h) * A.B p g h (ev p C (g*h) (x l)) * A.V p g h l := by
  rw [map_mul, map_mul, A.ev_lifted p g h hy, ev_action, ev_map]
  rfl

private theorem assemble (hC : IsSimplyConnected C) (hT : IsTorus T.toGrp)
    (k₀ : Gal F → WidePoints C) (hl : IsLocallyConstant k₀)
    (h₀ : ∀ σ τ, ∃ y, LiftedConjugation A.π A.I.centralizer (A.s σ) (Adelic.action C σ (k₀ τ)) y ∧
      ∀ v, atInfinity C v (k₀ σ * y * wideMap A.j (A.z (σ, τ))) = atInfinity C v (k₀ (σ * τ))) :
    ∃ k : Gal F → WidePoints C, IsLocallyConstant k ∧
      (∀ σ v, atInfinity C v (k σ) = atInfinity C v (k₀ σ)) ∧
      ∀ σ τ, ∃ y, LiftedConjugation A.π A.I.centralizer (A.s σ) (Adelic.action C σ (k τ)) y ∧
        k σ * y * wideMap A.j (A.z (σ, τ)) = k (σ * τ) := by
  classical
  have := hC.isSemisimple.isConnectedReductive.isAffineHom
  obtain ⟨x,hx,hgood⟩ := A.almost_all hC hT
  have hfin (v : FinPl F) : ∃ f, A.Solutions (.inl v) f := A.finite_place v hC
  choose b hb using hfin
  let f : ∀ p, Gal F → Gal F → At p C
    | .inl v => if A.Solutions (.inl v) (family (.inl v) x) then family (.inl v) x else b v
    | .inr v => family (.inr v) k₀
  have hf (p : Pl F) : A.Solutions p (f p) := by
    cases p with
    | inl v =>
      dsimp only [f]
      split
      · assumption
      · exact hb v
    | inr v =>
      apply A.projected hC _ k₀ hl
      intro g h l
      obtain ⟨y,hy,he⟩ := h₀ h l
      exact (A.specialize (.inr v) k₀ g h l hy).symm.trans (ev_of_infinity v (he v) g)
  have he : ∀ᶠ v in cofinite, ∀ h g, f (.inl v) h g = ev (.inl v) C g (x h) := by
    filter_upwards [hgood] with v hv h g
    dsimp only [f]
    rw [ite_eq_left hv]
  obtain ⟨k,hk,hf'⟩ := cochain_glue C x hx (fun h p => f p h) (fun p => (hf p).1)
    (fun h p => (hf p).2.1 h) (fun h p σ g => (hf p).2.2.1 σ g h) he
  refine ⟨k,hk, fun σ => infinity_of_ev (fun v g => hf' σ (.inr v) g), ?_⟩
  intro σ τ
  obtain ⟨y,hy⟩ := A.exists_lifted σ (Adelic.action C σ (k τ))
  refine ⟨y,hy,ev_ext (fun p g => ?_)⟩
  rw [A.specialize p k g σ τ hy, hf', hf', hf']
  exact (hf p).2.2.2 g σ τ

end ToralData
end Langlands.Stabilization.TwistedElliptic.Neutralization

namespace Langlands.Stabilization.TwistedElliptic

/-- Neutralize the toral defect over the geometric adeles while preserving all
prescribed archimedean components. -/
theorem adelicToralNeutralization : AdelicToralNeutralizationStatement.{u} := by
  intro F _ _ C H hC _ T j hj π I hπ hker s z hs hz _ ht hc he k₀ hl h₀
  let A : Neutralization.ToralData C H T := ⟨j,π,I,hπ,hker,s,z,hs,hz,ht,hc,he⟩
  exact A.assemble hC hj.1 k₀ hl h₀

end Langlands.Stabilization.TwistedElliptic
