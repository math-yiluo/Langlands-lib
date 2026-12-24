import Langlands.Stabilization.TwistedElliptic.EndoscopicPartition

/-! # Summing the transported stable conorm classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {ω : Character G} {Q : Set (EllipticEndoscopy L)}

namespace EndoscopicPartition

/-- The contribution of a stable class after cancelling Tamagawa and split measure factors. -/
def weighted (D : TwistedInnerForm θ L) (ha : EndoscopicAutomorphismStatement.{u})
    (B : EllipticEndoscopy L) (O : B.ConormClasses D ha → ℂ) (z : B.ConormClasses D ha) : ℂ :=
  O z * ((B.outerIndex : ℂ)⁻¹ * (B.classIndex D ha z.val : ℂ)⁻¹)

/-- The normalized values agree at every conorm in the summation. -/
def Agrees (ha : EndoscopicAutomorphismStatement.{u}) (f : Test G)
    (O : (B : Q) → B.val.ConormClasses D ha → ℂ) : Prop :=
  ∀ (B : Q) (z : B.val.ConormClasses D ha) (U : AdmissibleTriple D),
    U.A.Links B.val D U.point z.val.out → O B z = U.pair.orbital f

private theorem norm_uniform {X : Type*} [Finite X] {f : X → ℂ} {c : ℂ} (h : ∀ x, f x = c) :
    ‖∑' x, f x‖ = ∑' x, ‖f x‖ := by
  let _ := Fintype.ofFinite X
  simp only [tsum_fintype, h, Finset.sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast]

private theorem sum_by_orbits {X Y : Type*} {Z : X → Type*} (e : (Σ x, Z x) ≃ Y)
    (f : X → ℂ) (g : Y → ℂ) (hs : Summable f) (hf : ∀ x, Finite (Z x))
    (hc : ∀ x, ∃ c, ∀ t : Z x, g (e ⟨x,t⟩) = c)
    (he : ∀ x, f x = ∑' t : Z x, g (e ⟨x,t⟩)) :
    Summable g ∧ ∑' x, f x = ∑' y, g y := by
  have h : Summable (g ∘ e) := by
    apply Summable.of_norm
    refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun x => ?_,?_⟩
    · let _ := hf x
      exact Summable.of_finite
    · apply hs.norm.congr
      intro x
      let _ := hf x
      obtain ⟨c,hc'⟩ := hc x
      rw [he x]
      exact norm_uniform hc'
  refine ⟨e.summable_iff.mp h,?_⟩
  rw [← e.tsum_eq g]
  exact (tsum_congr he).trans h.tsum_sigma.symm

namespace Arrangement

variable (hG : IsConnectedReductive G) (H : Inputs.{u}) (R : Arrangement D ω Q)
  (ha : EndoscopicAutomorphismStatement.{u}) (hi : EndoscopicIndexStatement.{u})
  (hy : EndoscopicWeylStatement.{u}) {f : Test G} {O : (B : Q) → B.val.ConormClasses D ha → ℂ}

/-- An individual term in the endoscopic expansion before grouping by target. -/
def summand (O : (B : Q) → B.val.ConormClasses D ha → ℂ) (x : Total Q D ha) : ℂ :=
  weighted D ha x.1.val (O x.1) x.2

include H hy in
theorem at_class (h : Agrees ha f O) (a : R.P) (z : R.Fiber ha a) :
    summand ha O (R.assemble ha H.transport ⟨a,z⟩) =
    (R.lift a).pair.orbital f * (((R.lift a).A.outerIndex : ℂ)⁻¹ *
      ((R.target a).val.classIndex D ha z.val : ℂ)⁻¹) := by
  have ho := h _ (R.assemble ha H.transport ⟨a,z⟩).2 (R.lift a) (R.links ha H.transport a z)
  unfold summand weighted
  rw [ho, (R.carries a).outerIndex_eq H.transport hy H.comparison]
  rfl

include hG H hi hy

theorem sum_fiber (h : Agrees ha f O) (a : R.P) :
    a.val.term f = ∑' z : R.Fiber ha a, summand ha O (R.assemble ha H.transport ⟨a,z⟩) := by
  simp_rw [R.at_class H ha hy h a]
  rw [tsum_mul_left, tsum_mul_left, ← (R.lift a).reciprocal_index hG hi (R.target a).val
    (R.map a) ha H.transport hy H.comparison (R.carries a), R.pair]
  exact div_eq_mul_inv _ _

theorem reindex (hQ : IsEndoscopicSystem D ω Q) (h : Agrees ha f O)
    (hs : Summable fun a : R.P => a.val.term f) :
    Summable (summand ha O) ∧ (∑' a : R.P, a.val.term f) =
      ∑' B : Q, ∑' z, weighted D ha B.val (O B) z := by
  let e := Equiv.ofBijective _ (R.bijective hG H ha hQ)
  have hf (a : R.P) : Finite (R.Fiber ha a) :=
    (R.lift a).orbit_finite (R.target a).val (R.map a) ha H.transport hy H.comparison (R.carries a)
  have hc (a : R.P) : ∃ c, ∀ t : R.Fiber ha a, summand ha O (e ⟨a,t⟩) = c := by
    refine ⟨(R.lift a).pair.orbital f * (((R.lift a).A.outerIndex : ℂ)⁻¹ *
      ((R.lift a).A.index (R.lift a).point.val : ℂ)⁻¹),fun t => ?_⟩
    refine (R.at_class H ha hy h a t).trans ?_
    rw [(R.lift a).classIndex_eq hG hi (R.target a).val (R.map a) ha t]
  obtain ⟨hs',he⟩ := sum_by_orbits e _ (summand ha O) hs hf hc (R.sum_fiber hG H ha hi hy h)
  exact ⟨hs',he.trans hs'.tsum_sigma⟩

end Arrangement
end EndoscopicPartition

end Langlands.Stabilization.TwistedElliptic
