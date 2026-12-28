import Langlands.Stabilization.TwistedElliptic.WeilCharacters

/-! # Testing Weil transfer using a section of the finite Galois projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global TorusDual WeilChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace WeilChain

variable {G W X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Apply a map of sets to the labels of bars and leave the vertex alone. -/
def relabel (s : G → W) : Chains G X Y →* Chains W X Y :=
  evaluate (fun g => (MonoidHom.inl _ _).comp (Finsupp.singleAddHom (s g)).toMultiplicative)
    (MonoidHom.inr _ _)

theorem relabel_bar (s : G → W) (g : G) (x : Multiplicative X) :
    relabel (Y := Y) s (bar g x) = bar (s g) x := by
  rw [relabel,evaluate_bar]
  rfl

theorem relabel_vertex (s : G → W) (y : Multiplicative Y) :
    relabel (X := X) s (vertex y) = vertex y := by
  rw [relabel,evaluate_vertex]
  rfl

end WeilChain

variable {F : Type} [Field F] {W : Type*} [Group W]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}

namespace TorusDual

variable {G : Type*} [Group G] (p : W →* Gal F) (f : S.toGrp ⟶ T.toGrp)
  (π : W →* G) (s : G → W)

/-- The differential of a chain on the set of labels `G`, computed using their lifts. -/
abbrev sectionCycles := ((differential₁ p f).comp (relabel s)).ker

def liftSection : sectionCycles p f s →* ChainCycles p f :=
  ((relabel s).comp (sectionCycles p f s).subtype).codRestrict (ChainCycles p f)
    (fun z => z.property)

theorem eq_one_of_section (hs : Function.RightInverse s π)
    (hπ : ∀ w, π w = 1 → ∀ x, rightAction p T w x = x)
    (χ : ChainCycles p f →* ℂˣ) (hm : ∀ w v x, χ (productRelation p f w v x) = 1)
    (hk : ∀ w (hw : π w = 1) x, χ ⟨bar w x, bar_cycle p f w (hπ w hw x)⟩ = 1)
    (hl : ∀ z, χ (liftSection p f s z) = 1) : χ = 1 := by
  obtain ⟨φ,hφ⟩ := Langlands.Topology.exists_complex_character_extension
    (ChainCycles p f).subtype Subtype.val_injective χ
  have he (z : ChainCycles p f) : φ z.val = χ z := DFunLike.congr_fun hφ z
  let r : Chains W (Adelic.X T) (Adelic.X S) →* Chains W (Adelic.X T) (Adelic.X S) :=
    (relabel s).comp (relabel π)
  have hb (w : W) (x : Lattice T) :
      r (bar w x) = bar (s (π w)) x := by
    unfold r
    rw [MonoidHom.comp_apply, relabel_bar, relabel_bar]
  have hv (y : Lattice S) : r (vertex y) = vertex y := by
    unfold r
    rw [MonoidHom.comp_apply, relabel_vertex, relabel_vertex]
  have hr : φ = φ.comp r ∧ differential₁ p f = (differential₁ p f).comp r := by
    have hbar (w : W) (x : Lattice T) :
        φ (bar w x) = φ (r (bar w x)) ∧
        differential₁ p f (bar w x) = differential₁ p f (r (bar w x)) := by
      let k := w * (s (π w))⁻¹
      have hk₀ : π k = 1 := by
        unfold k
        rw [map_mul, map_inv, hs (π w), mul_inv_cancel]
      have hkw : k * s (π w) = w := inv_mul_cancel_right _ _
      have hx := hπ k hk₀ x
      rw [hb]
      constructor
      · have h₁ := (he _).trans (hm k (s (π w)) x)
        have h₂ : φ (bar k x) = 1 := (he _).trans (hk k hk₀ x)
        dsimp only [productRelation] at h₁
        rwa [map_div, map_mul, div_eq_one, h₂, one_mul, hx, hkw] at h₁
      · rw [differential₁_bar, differential₁_bar]
        exact congrArg (x⁻¹ * ·) (by
          have e := rightAction_mul (T := T) p k (s (π w)) x
          rwa [hkw,hx] at e)
    exact ⟨WeilChain.ext (fun w x => (hbar w x).1) (fun y => congrArg φ (hv y).symm),
      WeilChain.ext (fun w x => (hbar w x).2)
        (fun y => congrArg (differential₁ p f) (hv y).symm)⟩
  refine MonoidHom.ext fun z => ?_
  have hmem : relabel π z.val ∈ sectionCycles p f s :=
    (DFunLike.congr_fun hr.2 z.val).symm.trans z.property
  let z' : sectionCycles p f s := ⟨relabel π z.val,hmem⟩
  calc
    χ z = φ z.val := (he z).symm
    _ = φ (r z.val) := DFunLike.congr_fun hr.1 z.val
    _ = χ (liftSection p f s z') := he (liftSection p f s z')
    _ = 1 := hl _

end TorusDual

namespace TorusClass.AtLevel

attribute [local instance] level_numberField levelFintype relativeIdeleClassAction

variable [NumberField F] (E : Level F)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (p : W →* Gal F)

omit [NumberField F] in
include ht in
theorem rightAction_kernel (w : W) (hw : (resE F E) (p w) = 1) (x : Lattice T) :
    rightAction p T w x = x := by
  apply (finiteLattice E ht).injective
  apply toAdd.injective
  rw [finite_action, hw, inv_one, map_one]
  rfl

variable [TopologicalSpace W] [IsTopologicalGroup W]
  (c : RelativeIdeleCocycle F E)
  (q : W →* c.Extension) (hq : ∀ w, (q w).right = resE F E (p w))
  {L : QuasiSplitChart F} (T₀ : EndoscopicTorus L) (h : T₀.Elliptic)
  (hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.Tsc).toGrp)
  (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.V).toGrp)

local notation "f₀" => T₀.R.r ≫ T₀.R.v
local notation "tr₀" => transfer E c p q hq T₀ h hr hv

/-- The two tests for an adelic character and a given dual parameter. -/
theorem pairing_transfer_iff (hp : Continuous p) (s : Gal(E/F) → W)
    (hs : Function.RightInverse s ((resE F E).comp p))
    (u : H1 p f₀) (χ : T₀.R.ClassH0 →* ℂˣ) :
    pairing p f₀ u = χ.comp tr₀ ↔
      (∀ w (hw : resE F E (p w) = 1) x,
        let z : ChainCycles p f₀ := ⟨bar w x, bar_cycle p f₀ w (rightAction_kernel E hv p w hw x)⟩
        pairing p f₀ u z = χ (tr₀ z)) ∧
      (∀ z : sectionCycles p f₀ s,
        pairing p f₀ u (liftSection p f₀ s z) = χ (tr₀ (liftSection p f₀ s z))) := by
  constructor
  · intro he
    exact ⟨fun _ _ _ => DFunLike.congr_fun he _,fun _ => DFunLike.congr_fun he _⟩
  · rintro ⟨hk,hl⟩
    have hm := ((mem_range_pairing_iff p f₀ (pairing p f₀ u) hp T₀.R.torusV).mp
      ⟨u,rfl⟩).2.1
    apply div_eq_one.mp
    apply eq_one_of_section p f₀ ((resE F E).comp p) s hs (rightAction_kernel E hv p)
    · intro w v x
      rw [MonoidHom.div_apply, MonoidHom.comp_apply, hm, transfer_productRelation, map_one, div_one]
    · intro w hw x
      exact div_eq_one.mpr (hk w hw x)
    · intro z
      exact div_eq_one.mpr (hl z)

end TorusClass.AtLevel
end Langlands.Stabilization.TwistedElliptic
