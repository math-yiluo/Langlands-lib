import Langlands.Stabilization.TwistedElliptic.SpecialInvariantValuesProof
import Langlands.Stabilization.TwistedElliptic.TwistedOrbitSeparationProof

/-! # Geometric classes of special prenorms over a compact adelic set -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.SpecialSupport

open GroupScheme Global Adelic
universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}

local notation "K" => AlgebraicClosure F

/-- Choose one representative for each tuple of values actually attained. -/
private theorem finite_reps {X I Y : Type u} [Finite I] (S : Set X) (v : X → I → Y)
    (hv : ∀ i, ((fun x => v x i) '' S).Finite) :
    ∃ Q : Set X, Q.Finite ∧ Q ⊆ S ∧ ∀ x ∈ S, ∃ q ∈ Q, v q = v x := by
  classical
  let T := fun i => (fun x => v x i) '' S
  let : ∀ i, Finite (T i) := fun i => Set.finite_coe_iff.mpr (hv i)
  let f : S → ∀ i, T i := fun x i => ⟨v x.val i, x.val, x.property, rfl⟩
  have h (z : Set.range f) : ∃ x : S, f x = z.val := z.property
  choose r hr using h
  refine ⟨Set.range (fun z => (r z).val), Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (r z).property
  · intro x hx
    let z : Set.range f := ⟨f ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    funext i
    exact congrArg Subtype.val (congrFun (hr z) i)

/-- Finitely many geometric orbits suffice for all the special prenorms
meeting a fixed compact set modulo the positive twisted centre. -/
theorem geometric_finite (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L)
    (hθ : SplitRegular θ)
    (Ω : Set (AdelicGroupPoints F G)) (hΩ : IsCompact Ω) :
    ∃ Q : Set (Geom L.group), Q.Finite ∧
      ∀ {r : Geom L.group} {N : StableModel L r} {S : TorusResolution N.i}
        (Y : Enlargement N S) (z : positiveTwistedCentre θ) (d : AdelicGroupPoints F G),
        z.val * d ∈ Ω → Y.LocallyEverywhere D d →
        ∃ p ∈ Q, ∃ y, (geomChart L.twist).conj y p = r := by
  let := L.reductiveClosure.isAffineHom
  obtain ⟨S, hS, hInv, hSep⟩ := twistedOrbitSeparation L
  let : Finite S := Set.finite_coe_iff.mpr hS
  let v := fun (r : Geom L.group) (i : S) =>
    Lie.pointCoordinates (overClosure L.group) (liftPoint L.group K r) i.val
  let T : Set (Geom L.group) := {r | ∃ (N : StableModel L r) (W : TorusResolution N.i)
    (Y : Enlargement N W) (z : positiveTwistedCentre θ) (d : AdelicGroupPoints F G),
    z.val * d ∈ Ω ∧ Y.LocallyEverywhere D d}
  have hv (i : S) : ((fun r => v r i) '' T).Finite :=
    specialInvariantValues hG D hθ Ω hΩ i.val (fun A _ _ g p => hInv A g p i.val i.property)
  have hpair (x) (hx : x ∈ T) : Nonempty (L.PreservedPair x) := by
    obtain ⟨_, _, _, _, _, _, ⟨A, ha, _⟩, _⟩ := hx
    exact ha ▸ A.quasiSemisimple
  obtain ⟨Q, hQ, hs, hr⟩ := finite_reps T v hv
  refine ⟨Q, hQ, ?_⟩
  intro r N W Y z d hd hy
  have ht : r ∈ T := ⟨N, W, Y, z, d, hd, hy⟩
  obtain ⟨p, hp, he⟩ := hr r ht
  exact ⟨p, hp, hSep p r (hpair p (hs hp)) (hpair r ht) (fun i hi => congrFun he ⟨i, hi⟩)⟩

end Langlands.Stabilization.TwistedElliptic.SpecialSupport
