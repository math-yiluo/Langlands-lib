import Langlands.TraceFormula.TwistedDiscrete.SelectedProfileSpan
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Operator

/-! # Fixed-level compact profiles by restriction of realized sections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Langlands.Analysis

namespace Langlands.TraceFormula.Ordinary.SectionProfiles

open TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "A" => AdelicGroupPoints F G

variable {ρ : Representation ℂ (AdelicGroupPoints F G) H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    {Γ : Subgroup (AdelicGroupPoints F G)} (R : Realization ρ Γ)
    (K : Subgroup (InfiniteAdelicGroupPoints F G))
    (J : OpenSubgroup (FiniteAdelicGroupPoints F G))
    (E : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ E]

local notation "X" => profileAtLevel ρ hρ K J E
local notation "W" => R.forms ⊓ X

/-- A profile on a realized vector can be tested by evaluation, although evaluation
is defined only on the dense subspace of forms. -/
theorem eval_mem (x : R.forms) (hx : x.val ∈ X) (g : A) :
    (fun k : K => (R.eval x).val (g * ofInfinite F G k.val)) ∈ E := by
  obtain ⟨n, t, u, hu, h⟩ := exists_orbit_interpolation E
    (fun k : K => ρ (ofInfinite F G k.val) x.val)
    ((mem_profileAtLevel ρ hρ K J E x.val).mp hx).2
  let a (k : K) : R.forms := ⟨_, R.invariant (ofInfinite F G k.val) x.val x.property⟩
  have ha (k : K) : a k = ∑ i, u i k • a (t i) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul]
    exact h k
  let ev : R.forms →ₗ[ℂ] ℂ := (LinearMap.proj g).comp
    ((Langlands.Endoscopy.RationalPullback.Functions Γ).subtype.comp R.eval)
  have hev (k : K) : ev (a k) = (R.eval x).val (g * ofInfinite F G k.val) := by
    change (R.eval ⟨_, R.invariant _ x.val x.property⟩).val g = _
    rw [R.equivariant _ x]
    rfl
  convert E.sum_mem (t := Finset.univ) (fun i _ => E.smul_mem (ev (a (t i))) (hu i)) using 1
  funext k
  rw [← hev, ha k, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_comm]

/-- Restrict a section of the given level and compact profile to one right
archimedean compact orbit. -/
def restrict (g : A) : ↥(W) →ₗ[ℂ] E where
  toFun x := ⟨_, eval_mem hρ R K J E ⟨x.val, x.property.1⟩ x.property.2 g⟩
  map_add' x y := by
    ext k
    change (R.eval ((⟨x.val, x.property.1⟩ : R.forms) + ⟨y.val, y.property.1⟩)).val _ = _
    rw [map_add]
    rfl
  map_smul' c x := by
    ext k
    change (R.eval (c • (⟨x.val, x.property.1⟩ : R.forms))).val _ = _
    rw [map_smul]
    rfl

variable {m : ℕ} (r : Fin m → AdelicGroupPoints F G)
    (hsep : ∀ x : R.forms, (∀ i (k : K) (j : J),
      (R.eval x).val (r i * ofInfinite F G k.val * ofFinite F G j.val) = 0) → x = 0)

include hsep in
theorem finite_forms : FiniteDimensional ℂ ↥(W) := by
  let f := LinearMap.pi (fun i => restrict hρ R K J E (r i))
  refine FiniteDimensional.of_injective f (injective_iff_map_eq_zero f |>.mpr ?_)
  intro x hx
  let v : R.forms := ⟨x.val, x.property.1⟩
  have hv : v = 0 := by
    apply hsep
    intro i k j
    have hj := ((mem_profileAtLevel ρ hρ K J E _).mp x.property.2).1 j.val j.property
    have he : (⟨_, R.invariant (ofFinite F G j.val) v.val v.property⟩ : R.forms) = v :=
      Subtype.ext hj
    have he' := R.equivariant (ofFinite F G j.val) v
    rw [he] at he'
    change (Langlands.Endoscopy.RationalPullback.rightAction Γ (ofFinite F G j.val)
      (R.eval v)).val (r i * ofInfinite F G k.val) = 0
    rw [← he']
    exact congrFun (congrArg Subtype.val (congrFun hx i)) k
  exact Subtype.ext (congrArg (fun y : R.forms => y.val) hv)

omit [FiniteDimensional ℂ E] in
theorem starProjection_mem {V : Submodule ℂ H} [V.HasOrthogonalProjection]
    (hK : ∀ k : K, ∀ x ∈ V, ρ (ofInfinite F G k.val) x ∈ V)
    (hJ : ∀ j : J, ∀ x ∈ V, ρ (ofFinite F G j.val) x ∈ V)
    (x : H) (hx : x ∈ X) : V.starProjection x ∈ X := by
  have hk := starProjection_map_comm (ρ.comp ((ofInfinite F G).toMonoidHom.comp K.subtype))
    (fun k => hρ _) hK
  have hj := starProjection_map_comm (ρ.comp ((ofFinite F G).toMonoidHom.comp J.toSubgroup.subtype))
    (fun j => hρ _) hJ
  rw [mem_profileAtLevel] at hx ⊢
  constructor
  · intro j hj'
    exact (hj ⟨j, hj'⟩ x).symm.trans (congrArg V.starProjection (hx.1 j hj'))
  · intro ℓ
    convert hx.2 (ℓ.comp V.starProjection) using 1
    funext k
    exact congrArg ℓ (hk k x).symm

variable [CompleteSpace H]

include hsep in
/-- Finite restriction on realized forms suffices if these contain a total family
of closed subspaces stable under the two compact actions. -/
theorem finite_profile (S : Set (Submodule ℂ H))
    (hd : (sSup S).topologicalClosure = ⊤)
    (hc : ∀ V ∈ S, IsClosed (V : Set H)) (hf : ∀ V ∈ S, V ≤ R.forms)
    (hK : ∀ V ∈ S, ∀ k : K, ∀ x ∈ V, ρ (ofInfinite F G k.val) x ∈ V)
    (hJ : ∀ V ∈ S, ∀ j : J, ∀ x ∈ V, ρ (ofFinite F G j.val) x ∈ V) :
    FiniteDimensional ℂ ↥(X) := by
  have : FiniteDimensional ℂ ↥(W) := finite_forms hρ R K J E r hsep
  have hw : ∀ V ∈ S, V ⊓ X ≤ W := fun V hV => inf_le_inf_right _ (hf V hV)
  have he := inf_closure_sSup_of_finite S hc X (W) hw
    (fun V hV _ => starProjection_mem hρ K J E (hK V hV) (hJ V hV))
  rw [hd, top_inf_eq] at he
  exact Submodule.finiteDimensional_of_le (S₂ := W) (he.le.trans (iSup_le fun V => hw V V.property))

end Langlands.TraceFormula.Ordinary.SectionProfiles
