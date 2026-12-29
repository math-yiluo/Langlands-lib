import Langlands.Stabilization.Spectral.SharpGlobal
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # The finite set of global extensions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical RestrictedProduct

namespace Langlands.Stabilization.Spectral

open Global GroupScheme Endoscopy.SimultaneousTransfer

universe w

namespace Sharp

theorem LocalAction.finite_extensions {k : Type} [Field k]
    {L : GroupScheme (Spec (CommRingCat.of k))} {θ : L ≅ L}
    {B : Diagram.{0,0,w}} (A : LocalAction θ B) (ω : rationalPoints L →* ℂˣ) :
    Finite (Extension θ ω) := by
  cases isEmpty_or_nonempty (Extension θ ω) with
  | inl h => exact Finite.of_injective (fun _ => ()) (fun x => isEmptyElim x)
  | inr h =>
    obtain ⟨ξ⟩ := h
    let f : Extension θ ω → {ρ : Points θ →* ℂˣ // A.quotientMap.ker ≤ ρ.ker} :=
      fun ψ => ⟨ψ.val / ξ.val, by
        rw [A.kernel]
        rintro _ ⟨x, rfl⟩
        rw [MonoidHom.mem_ker, MonoidHom.div_apply, div_eq_one]
        exact DFunLike.congr_fun (ψ.property.trans ξ.property.symm) x⟩
    let e := A.quotientMap.liftOfSurjective (G₃ := ℂˣ) A.onto
    apply Finite.of_injective (fun ψ => e (f ψ))
    intro ψ ζ h
    have he : ψ.val / ξ.val = ζ.val / ξ.val :=
      congrArg Subtype.val (e.injective h)
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    have hx := DFunLike.congr_fun he x
    rw [MonoidHom.div_apply, MonoidHom.div_apply, div_eq_mul_inv, div_eq_mul_inv] at hx
    exact mul_right_cancel hx

namespace GlobalAction

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} (A : GlobalAction.{w} D) {V U : Finset (Place F)}

@[simp] theorem single_same (u : Place F) (x : Local D u) : A.single u x u = x :=
  RestrictedProduct.mulSingle_eq_same _ _ _

theorem single_ne {u v : Place F} (x : Local D u) (hne : v ≠ u) : A.single u x v = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne _ _ hne

theorem fromG_single (u : Place F)
    (x : rationalPoints (GaloisPointComparison.baseChanged F (Geometric.AtPlace F u) G)) :
    A.fromG (AdelicGroupPoints.ofPlace F G u (AdelicTwist.localPoints G u x)) =
      A.single u (rational (D.localTwist u) x) := by
  apply RestrictedProduct.ext
  intro v
  rw [A.coord]
  by_cases hv : v = u
  · subst v
    rw [AdelicGroupPoints.atPlace_ofPlace_same, MulEquiv.symm_apply_apply, single_same]
  · rw [AdelicGroupPoints.atPlace_ofPlace_of_ne F G u v hv, map_one, map_one, single_ne _ _ hv]

theorem extends_omega (χ : A.C V) (u : Place F) :
    (A.component χ u).comp (rational (D.localTwist u)) = Sharp.omega D u := by
  apply MonoidHom.ext
  intro x
  change χ.val (A.single u (rational (D.localTwist u) x)) = _
  rw [← A.fromG_single]
  exact DFunLike.congr_fun χ.property.2.1
    (AdelicGroupPoints.ofPlace F G u (AdelicTwist.localPoints G u x))

theorem unramified (χ : A.C V) (u : Place F) (hu : u ∉ V) :
    A.K u ≤ (A.component χ u).ker := by
  intro x hx
  apply χ.property.2.2.2 (A.single u x)
  constructor
  · intro v hv
    exact A.single_ne _ (fun h => hu (h ▸ hv))
  · intro v _
    by_cases hv : v = u
    · subst v
      rwa [single_same]
    · rw [single_ne _ _ hv]
      exact (A.K v).one_mem

theorem large_mono (h : V ⊆ U) (hv : A.Large V) : A.Large U := by
  intro x
  obtain ⟨d, hd⟩ := hv x
  exact ⟨d, fun u hu => hd u (fun hm => hu (h hm))⟩

/-- Remove the displayed coordinates one at a time. -/
theorem integral_induction (P : A.H → Prop) (away : ∀ k, A.Away U k → P k)
    (step : ∀ u ∈ U, ∀ a k, P k → P (A.single u a * k))
    (x : A.H) (hx : ∀ u ∉ U, x u ∈ A.K u) : P x := by
  suffices ∀ S : Finset (Place F), S ⊆ U → ∀ y : A.H, (∀ u ∉ U, y u ∈ A.K u) →
      (∀ u ∈ U, u ∉ S → y u = 1) → P y from
    this U Finset.Subset.rfl x hx (fun _ hu hn => (hn hu).elim)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ y hy he
    exact away y ⟨fun u hu => he u hu (Finset.notMem_empty _), hy⟩
  | @insert v S _ ih =>
    intro hs y hy he
    have hv := hs (Finset.mem_insert_self v S)
    let k := (A.single v (y v))⁻¹ * y
    have hk (u : Place F) (hu : u ≠ v) : k u = y u := by
      simp only [k, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
        A.single_ne _ hu, inv_one, one_mul]
    have hp : P k := by
      apply ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
      · intro u hu
        rw [hk _ (fun h : u = v => hu (h.symm ▸ hv))]
        exact hy u hu
      · intro u hu hn
        by_cases h : u = v
        · subst u
          simp only [k, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
            single_same, inv_mul_cancel]
        · rw [hk _ h]
          exact he u hu (by simp [h, hn])
    simpa only [k, mul_inv_cancel_left] using step v hv (y v) k hp

theorem unique_of_large (h : V ⊆ U) (hu : A.Large U) :
    Function.Injective (fun χ : A.C V => fun u : U => A.component χ u) := by
  intro χ ψ he
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  obtain ⟨d, hd⟩ := hu x
  have hs (k : A.H) (hk : A.Away U k) : A.Away V k := by
    refine ⟨fun u hv => hk.1 u (h hv), ?_⟩
    intro u _
    by_cases hm : u ∈ U
    · rw [hk.1 u hm]
      exact (A.K u).one_mem
    · exact hk.2 u hm
  have ha : χ.val ((A.diagonal d)⁻¹ * x) = ψ.val ((A.diagonal d)⁻¹ * x) := by
    refine A.integral_induction (U := U) (fun y => χ.val y = ψ.val y) ?_ ?_ _ hd
    · intro k hk
      exact (χ.property.2.2.2 k (hs k hk)).trans (ψ.property.2.2.2 k (hs k hk)).symm
    · intro u hv a k hk
      have hχ : χ.val (A.single u a) = ψ.val (A.single u a) :=
        DFunLike.congr_fun (congrFun he ⟨u, hv⟩) a
      rw [map_mul, map_mul, hχ, hk]
  simpa only [map_mul, map_inv, χ.property.2.2.1, ψ.property.2.2.1, inv_one, one_mul] using ha

theorem finite_of_large (h : V ⊆ U) (hu : A.Large U) : Finite (A.C V) := by
  let _ : ∀ u : U, Finite (Extension (D.localTwist u) (Sharp.omega D u)) :=
    fun u => (A.action u).finite_extensions _
  let f : A.C V → ∀ u : U, Extension (D.localTwist u) (Sharp.omega D u) :=
    fun χ u => ⟨A.component χ u, A.extends_omega χ u⟩
  apply Finite.of_injective f
  intro χ ψ he
  apply A.unique_of_large h hu
  funext u
  exact congrArg Subtype.val (congrFun he u)

end GlobalAction

end Sharp

theorem sharpGlobal : SharpGlobalStatement.{w} := by
  intro F _ _ G _ _ D A V U
  exact ⟨fun u => (A.action u).finite_extensions _, A.extends_omega, A.unramified,
    A.large_mono, A.unique_of_large, A.finite_of_large⟩

end Langlands.Stabilization.Spectral
