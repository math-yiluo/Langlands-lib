import Langlands.Stabilization.TwistedElliptic.GeometricCharacter

/-! # Adding the degree minus two coefficient in the endoscopic complex -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

open Endoscopy Endoscopy.LocalDuality Endoscopy.TwistedConjugacy

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CoeffComplex

variable {Γ U : Type u} [Group Γ] [TopologicalSpace Γ] [CommGroup U] [MulDistribMulAction Γ U]

/-- Vanishing of continuous second cohomology for discrete coefficients. -/
def VanishesTwo (Γ U : Type u) [Group Γ] [TopologicalSpace Γ] [CommGroup U]
    [MulDistribMulAction Γ U] : Prop :=
  ∀ a : Γ × Γ → U, IsLocallyConstant a →
    (∀ σ τ υ, σ • a (τ,υ) * a (σ,τ * υ) = a (σ * τ,υ) * a (σ,τ)) →
    ∃ u : LocallyConstant Γ U, ∀ σ τ, (σ • u τ) * u σ / u (σ * τ) = a (σ,τ)

variable (D : CoeffComplex Γ) (j : U →* D.B) (hj : ∀ σ x, j (σ • x) = D.β σ (j x))
    (hg : ∀ x, D.g (j x) = 1)

/-- Replace the left term of `D` by `U` with first differential `j`. -/
def prepend : CoeffComplex Γ where
  A := U
  B := D.B
  C := D.C
  α := MulDistribMulAction.toMonoidEnd Γ U
  β := D.β
  «γ» := D.γ
  f := j
  g := D.g
  naturalF := hj
  naturalG := D.naturalG
  complex := hg

variable (ha : ∀ x : D.A, x = 1)

include ha

/-- Inclusion of the last two terms. -/
def inclusion : D.Map (D.prepend j hj hg) where
  a := 1
  b := MonoidHom.id _
  c := MonoidHom.id _
  actA := by intros; simp
  actB := by intros; rfl
  actC := by intros; rfl
  squareF := by intro x; change D.f x = j 1; rw [ha x, map_one, map_one]
  squareG := by intros; rfl

local notation "E" => D.prepend j hj hg
local notation "ι" => D.inclusion j hj hg ha

theorem inclusion_fromH1 (x : StableOrbit.LocallyConstantH1 Γ U) :
    (ι).onH0 (D.fromH1 j hj hg x) = 1 := by
  obtain ⟨z,hz,e⟩ := x.property
  rw [← (Subtype.ext e : lcClass z hz = x), D.fromH1_lcClass]
  change QuotientGroup.mk ((ι).cycles (D.middleCycle j hj hg z hz)) = (1 : (E).H0)
  apply (QuotientGroup.eq_one_iff _).mpr
  change ∃ y, (E).boundary y = (ι).triples (D.middleCycle j hj hg z hz).val
  refine ⟨(⟨z.val,hz⟩, 1), ?_⟩
  refine Prod.ext (funext fun ⟨σ,τ⟩ => ?_) (Prod.ext (funext fun σ => ?_) ?_)
  · change (σ • z.val τ) * z.val σ / z.val (σ * τ) = 1
    rw [z.property, mul_comm, div_self']
  · change j (z.val σ) * D.β σ 1 / 1 = j (z.val σ)
    simp
  · exact map_one D.g

theorem inclusion_exact (x : D.H0) :
    (ι).onH0 x = 1 ↔ x ∈ (D.fromH1 j hj hg).range := by
  constructor
  · induction x using QuotientGroup.induction_on with
    | _ y =>
      intro h
      change QuotientGroup.mk ((ι).cycles y) = (1 : (E).H0) at h
      have hmem := (QuotientGroup.eq_one_iff _).mp h
      change ∃ w : LocallyConstant Γ U × D.B, (E).boundary w = (ι).triples y.val at hmem
      obtain ⟨⟨u,v⟩,hu⟩ := hmem
      have hz (σ τ : Γ) : u (σ * τ) = u σ * σ • u τ := by
        have he := congrArg (fun p : (E).Triples => p.1 (σ,τ)) hu
        change (σ • u τ) * u σ / u (σ * τ) = 1 at he
        exact (div_eq_one.mp he).symm.trans (mul_comm _ _)
      let z : Cocycle Γ U := ⟨u, hz⟩
      have hl : IsLocallyConstant z.val := u.isLocallyConstant
      refine ⟨lcClass z hl, ?_⟩
      rw [D.fromH1_lcClass]
      symm
      apply QuotientGroup.eq_iff_div_mem.mpr
      refine ⟨(1,v), ?_⟩
      change D.boundary (1,v) = y.val / (D.middleCycle j hj hg z hl).val
      refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun σ => ?_) ?_)
      · exact (ha _).trans (ha _).symm
      · have he := congrArg (fun p : (E).Triples => p.2.1 σ) hu
        change j (u σ) * D.β σ v / v = y.val.2.1 σ at he
        change D.f 1 * D.β σ v / v = y.val.2.1 σ / j (u σ)
        rw [← he, map_one, one_mul, mul_div_assoc, mul_div_cancel_left]
      · have he := congrArg (fun p : (E).Triples => p.2.2) hu
        change D.g v = y.val.2.2 / 1
        rw [div_one]
        exact he
  · rintro ⟨c,rfl⟩
    exact D.inclusion_fromH1 j hj hg ha c

theorem inclusion_surjective [IsTopologicalGroup Γ] (h : VanishesTwo Γ U)
    (hd : (E).DiscreteAction) : Function.Surjective (ι).onH0 := by
  intro y
  induction y using QuotientGroup.induction_on with
  | _ z =>
    obtain ⟨u,hu⟩ := h z.val.1 z.property.1 z.property.2.2.1
    let w := (E).toCycles hd (u,1)
    let a := z / w
    have h1 (p : Γ × Γ) : a.val.1 p = 1 := div_eq_one.mpr (hu p.1 p.2).symm
    have hb := a.property.2.2.2.1
    let t : Γ → D.B := a.val.2.1
    let b : D.cycles := ⟨(1,t,a.val.2.2), by
      refine ⟨IsLocallyConstant.one, a.property.2.1, ?_, ?_, a.property.2.2.2.2⟩
      · simp
      · intro σ τ
        have he := hb σ τ
        rw [h1, map_one, one_mul] at he
        change D.β σ (t τ) * t σ = D.f 1 * t (σ * τ)
        rw [map_one, one_mul]
        exact he⟩
    have he : (ι).cycles b = a := Subtype.ext (Prod.ext (funext fun p => (h1 p).symm) rfl)
    have hw : (E).classOf w = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨(u,1),rfl⟩
    refine ⟨D.classOf b, ?_⟩
    change (E).classOf ((ι).cycles b) = (E).classOf z
    rw [he, show a = z / w from rfl, map_div, hw, div_one]

end CoeffComplex

/-- Characters descend through a surjection when the source and target have
coinduced group topologies from a common edge and the character kills the kernel. -/
theorem descendCharacter {X A B : Type u} [t : TopologicalSpace X] [CommGroup A] [CommGroup B]
    (a : X → A) (b : X → B)
    (f : A →* B) (hf : Function.Surjective f) (he : ∀ x, f (a x) = b x)
    (χ : A →* Circle) (hc : Continuous (χ ∘ a)) (hk : f.ker ≤ χ.ker) :
    letI := (GroupTopology.coinduced b).toTopologicalSpace
    ∃! ψ : PontryaginDual B, ∀ x, ψ (f x) = χ x := by
  let _ := (GroupTopology.coinduced b).toTopologicalSpace
  let e := QuotientGroup.liftEquiv f.ker hf rfl
  let g := (QuotientGroup.lift f.ker χ hk).comp e.symm.toMonoidHom
  have h (x) : g (f x) = χ x := by
    change QuotientGroup.lift f.ker χ hk (e.symm (e (QuotientGroup.mk x))) = _
    rw [e.symm_apply_apply]
    rfl
  have hgb : Continuous (g ∘ b) := by
    have h' : g ∘ b = χ ∘ a := funext fun x => by simp only [Function.comp_apply, ← he, h]
    rw [h']
    exact hc
  have hg : Continuous g := by
    let T : GroupTopology B := ⟨TopologicalSpace.induced g inferInstance,
      isTopologicalGroup_induced g⟩
    apply continuous_iff_le_induced.mpr
    change (GroupTopology.coinduced b).toTopologicalSpace ≤ T.toTopologicalSpace
    apply GroupTopology.toTopologicalSpace_le.mpr
    apply sInf_le
    exact continuous_iff_coinduced_le.mp (continuous_induced_rng.mpr hgb)
  refine ⟨⟨g,hg⟩, h, ?_⟩
  intro ψ hψ
  apply ContinuousMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact (hψ x).trans (h x).symm

end Langlands.Stabilization.TwistedElliptic
