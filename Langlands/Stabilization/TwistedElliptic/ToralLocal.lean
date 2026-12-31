import Langlands.Stabilization.TwistedElliptic.ToralLifts
import Langlands.Stabilization.TwistedElliptic.ToralCentral
import Langlands.Stabilization.TwistedElliptic.ToralContinuous

/-! # Neutralization at each nonarchimedean place -/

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

private theorem ratio_cocycle {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
    (t : G → M) (z : G → G → M)
    (hz : ∀ σ τ υ, σ • z τ υ * z σ (τ*υ) = z (σ*τ) υ * z σ τ) :
    let c := fun σ τ => t σ * σ • t τ * (z σ τ * t (σ * τ))⁻¹
    ∀ σ τ υ, σ • c τ υ * c σ (τ*υ) = c σ τ * c (σ*τ) υ := by
  intro c σ τ υ
  calc
    _ = t σ * σ • t τ * (σ * τ) • t υ * (σ • z τ υ * z σ (τ*υ) * t ((σ*τ)*υ))⁻¹ := by
      simp only [c, smul_mul', smul_inv', mul_smul, mul_assoc]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    _ = _ := by
      rw [hz]
      apply Additive.ofMul.injective
      simp only [c, ofMul_mul, ofMul_inv]
      abel

private theorem correct {G M : Type*} [Group G] [Group M] [MulDistribMulAction G M]
    (u n : G → M) (z : G → G → M)
    (hn : ∀ σ τ, n σ * σ • n τ = n (σ*τ) * (u σ * σ • u τ * (z σ τ * u (σ*τ))⁻¹))
    (hc : ∀ σ τ x, Commute (u σ * σ • u τ * (z σ τ * u (σ*τ))⁻¹) x)
    (σ τ : G) :
    (n σ * (u σ)⁻¹) * MulAut.conj (u σ) (σ • (n τ * (u τ)⁻¹)) * z σ τ =
      n (σ*τ) * (u (σ*τ))⁻¹ := by
  rw [MulAut.conj_apply, smul_mul', smul_inv']
  calc
    _ = n σ * σ • n τ * (σ • u τ)⁻¹ * (u σ)⁻¹ * z σ τ := by group
    _ = _ := by
      rw [hn, mul_assoc _ _ (σ • u τ)⁻¹, (hc σ τ _).eq, mul_assoc _ _ (u σ)⁻¹]
      rw [mul_assoc (σ • u τ)⁻¹, (hc σ τ _).eq]
      group

variable {C H : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (A : ToralData C H T) (v : FinPl F)
local notation "p" => (Sum.inl v : Pl F)

private theorem u_lc (q : Pl F) : IsLocallyConstant (A.u q 1) :=
  A.slc.comp (fun x => atMap q A.j (A.select q (ev q H 1 x)))

private theorem V_lc (q : Pl F) : IsLocallyConstant (Function.uncurry (A.V q 1)) :=
  A.zlc.comp (fun x => atMap q A.j (ev q T.toGrp 1 x))

private theorem error_lc (hC : IsSimplyConnected C)
    (u : Γ F p → At p C) (z : Γ F p → Γ F p → At p C)
    (hu : IsLocallyConstant u) (hz : IsLocallyConstant (Function.uncurry z)) :
    IsLocallyConstant (fun b : Γ F p × Γ F p =>
      u b.1 * b.1 • u b.2 * (z b.1 b.2 * u (b.1 * b.2))⁻¹) := by
  have hact : IsLocallyConstant (fun b : Γ F p × Γ F p => b.1 • u b.2) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(hu.comp_continuous continuous_snd).eventually_eq x,
      ((local_smul_lc v C hC (u x.2)).comp_continuous continuous_fst).eventually_eq x] with y hy he
    change u y.2 = u x.2 at hy
    rw [hy]
    exact he
  exact ((hu.comp_continuous continuous_fst).mul hact).mul
    (hz.mul (hu.comp_continuous continuous_mul)).inv

private theorem error_cocycle {G M N : Type*} [Group G] [CommGroup M] [Group N]
    [MulDistribMulAction G M] [MulDistribMulAction G N] (m : M →* N)
    (hm : ∀ (σ : G) a, m (σ • a) = σ • m a) (l : G → M) (d : G → G → M)
    (hd : ∀ σ τ υ, σ • d τ υ * d σ (τ*υ) = d (σ*τ) υ * d σ τ) :
    let c (σ τ : G) := m (l σ) * σ • m (l τ) * (m (d σ τ) * m (l (σ*τ)))⁻¹
    ∀ σ τ υ, σ • c τ υ * c σ (τ*υ) = c σ τ * c (σ*τ) υ := by
  intro c σ τ υ
  have h := congrArg m (ratio_cocycle l d hd σ τ υ)
  simp only [map_mul, map_inv, hm] at h
  exact h

local notation "r" => down F p

private def err (σ τ : Γ F p) := A.u p 1 (r σ) * σ • A.u p 1 (r τ) *
  (A.V p 1 (r σ) (r τ) * A.u p 1 (r (σ*τ)))⁻¹

private theorem err_coc (σ τ υ : Γ F p) :
    σ • A.err v τ υ * A.err v σ (τ*υ) = A.err v σ τ * A.err v (σ*τ) υ := by
  let l (σ : Γ F p) := A.t p 1 (r σ)
  let d (σ τ : Γ F p) := ev p T.toGrp 1 (A.z (r σ,r τ))
  have hd (σ τ υ : Γ F p) : σ • d τ υ * d σ (τ*υ) = d (σ*τ) υ * d σ τ := by
    have h := congrArg (ev p T.toGrp 1) (A.coc (r σ) (r τ) (r υ))
    rw [map_mul, map_mul, ev_action, one_mul] at h
    unfold d
    rw [ev_act, mul_one, map_mul, map_mul]
    exact h
  exact error_cocycle (G := Γ F p) (M := At p T.toGrp) (N := At p C)
    (atMap p A.j) (fun σ a => (atMap_act p A.j σ a).symm) l d hd σ τ υ

private theorem err_center (σ τ : Γ F p) : A.err v σ τ ∈ (center C).carrier _ := by
  have h := A.lift_act p σ 1 (r τ)
  rw [mul_one] at h
  unfold err
  rw [map_mul]
  exact A.central p (r σ) (r τ) h

private theorem err_comm (σ τ : Γ F p) (x : At p C) : Commute (A.err v σ τ) x := by
  exact TransporterConcrete.center_commute (G := C) (U := test p) (A.err_center v σ τ) x

private theorem loc_lc : IsLocallyConstant (fun σ : Γ F p => A.u p 1 (r σ)) := by
  have hr : Continuous r := Galois.continuous_decompositionMonoidHom (emb F p)
  exact (A.u_lc p).comp_continuous hr

private theorem lc_pair {G L M : Type*} [TopologicalSpace G] [TopologicalSpace L]
    (b : L → L → M) (q : G → L) (hb : IsLocallyConstant (Function.uncurry b)) (hq : Continuous q) :
    IsLocallyConstant (fun x : G × G => b (q x.1) (q x.2)) :=
  hb.comp_continuous ((hq.comp continuous_fst).prodMk (hq.comp continuous_snd))

private theorem loc_zlc : IsLocallyConstant (fun b : Γ F p × Γ F p => A.V p 1 (r b.1) (r b.2)) := by
  have hr : Continuous r := Galois.continuous_decompositionMonoidHom (emb F p)
  exact lc_pair (A.V p 1) r (A.V_lc p) hr

private theorem loc_hl (hC : IsSimplyConnected C) : IsLocallyConstant (Function.uncurry (A.err v)) := by
  exact error_lc v hC (fun σ => A.u p 1 (r σ)) (fun σ τ => A.V p 1 (r σ) (r τ))
    (A.loc_lc v) (A.loc_zlc v)

private theorem local_solution (hC : IsSimplyConnected C) :
    ∃ a : Γ F p → At p C, IsLocallyConstant a ∧ ∀ σ τ,
      a σ * A.B p 1 (down F p σ) (σ • a τ) * A.V p 1 (down F p σ) (down F p τ) = a (σ * τ) := by
  let u (σ : Γ F p) := A.u p 1 (r σ)
  let z (σ τ : Γ F p) := A.V p 1 (r σ) (r τ)
  obtain ⟨n,hn,hn'⟩ := central_primitive v C hC (A.err v) (A.loc_hl v hC) (A.err_center v) (A.err_coc v)
  refine ⟨fun σ => n σ * (u σ)⁻¹, hn.mul (A.loc_lc v).inv, ?_⟩
  intro σ τ
  change n σ * (u σ)⁻¹ * MulAut.conj (u σ) (σ • (n τ * (u τ)⁻¹)) * z σ τ = n (σ*τ) * (u (σ*τ))⁻¹
  exact correct u n z hn' (A.err_comm v) σ τ

/-- A compatible solution on all conjugate projections at a single finite place. -/
theorem finite_place (hC : IsSimplyConnected C) :
    ∃ k : Gal F → Gal F → At p C, IsLocallyConstant k ∧ (∀ h, IsLocallyConstant (k h)) ∧
      (∀ (σ : Γ F p) g h, σ • k h g = k h (down F p σ * g)) ∧
      ∀ g h l, k h g * A.B p g h (k l (g * h)) * A.V p g h l = k (h * l) g := by
  obtain ⟨a,ha,he⟩ := A.local_solution v hC
  exact extend_local v (A.B p 1) (A.V p 1) (A.B p) (A.V p)
    (A.B_comp p) (A.V_coc p) (A.B_act p) (A.V_act p)
    ((A.u_lc p).comp MulAut.conj) (A.V_lc p) a ha he

end ToralData
end Langlands.Stabilization.TwistedElliptic.Neutralization
