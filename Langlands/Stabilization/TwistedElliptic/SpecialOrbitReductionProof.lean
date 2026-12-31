import Langlands.Stabilization.TwistedElliptic.SpecialOrbitReduction
import Langlands.Stabilization.TwistedElliptic.SpecialOrbitValuation
import Langlands.Stabilization.TwistedElliptic.SpecialOrbitEvaluation

/-! # Finitely many stable classes within a geometric orbit, from two inertia results -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Endoscopy Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace SpecialOrbit

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {Ω : Set (AdelicGroupPoints F G)}

/-- The inertia tests controlling the fibre can be fixed independently of
the second point, its model and its transporter. -/
theorem finite_codes (hg : TwistedOrbitInertiaStatement.{u})
    (hf : CompactInertiaFinitenessStatement.{u}) (hG : IsConnectedReductive G)
    (hΩ : IsCompact Ω) (A : LPair D) (hA : A.Special) (M : StableModel L A.point) :
    (Set.range (fun X : Entry A Ω => X.code)).Finite := by
  let := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  let : Finite (Components L A.point) := SpecialIndexProof.finite_index L A.point
  obtain ⟨J, W, S, hJ, hW, hS, horbit⟩ := hg L A.point A.quasiSemisimple
  obtain ⟨C, J', hC, hJ', hcoord⟩ := coordinate_bound D hΩ S hS
  let W' : Set (Gal F) := {σ | σ ∈ W ∧ σ • A.point = A.point ∧ D.u σ = D.u 1 ∧
    D.z σ = D.z 1 ∧ A.a σ = A.a 1}
  have hW' : W' ∈ 𝓝 1 := by
    filter_upwards [hW, (L.lc_conjugator A.point).eventually_eq 1, D.u_cont.eventually_eq 1,
      D.z_cont.eventually_eq 1, A.continuous.eventually_eq 1] with σ hw hq hu hz ha
    exact ⟨hw, hq.trans (one_smul _ _), hu, hz, ha⟩
  refine finite_functions (fun X : Entry A Ω => X.code) (fun X => X.code_mul hA M) ?_
  apply (hf (Nat.card (Components L A.point)) W' C (J ∪ J') hW' hC (hJ.union hJ')).subset
  rintro _ ⟨X, rfl⟩
  refine ⟨X.code_lc.isOpen_fiber (X.code 1), fibre_bound _ _, ?_⟩
  rintro σ ⟨hw, hq, hu, hz, ha⟩ E _ _ _ e τ V he hi h₁ h₂
  change X.code σ = X.code 1
  rw [X.code_one]
  obtain ⟨z, t, hx⟩ := split_point X.P (Lie.affineMap X.P.H e X.x)
  apply X.diff_mem e hG σ τ he hu ha hx
  have hs : ∀ k, τ (scalar e k) = scalar e (σ k) := by
    intro k
    change τ (e (k ⊗ₜ[F] 1)) = e ((σ k) ⊗ₜ[F] 1)
    rw [he]
    rfl
  let g := Lie.affineMap L.group (scalar e) X.y * t
  have hp : ∀ s ∈ S, Lie.pointCoordinates L.group
      (g⁻¹ * Lie.affineMap L.group (scalar e) A.point * atField E L.twist.hom g) s ∈ V := by
    have h := X.endpoint_base e hx
    change g⁻¹ * _ * _ = _ at h
    rw [h]
    exact hcoord E e V h₁ (fun k hk => h₂ k (.inr hk)) X.δ X.mem
  exact horbit σ hw E (scalar e) τ V hs hi (fun k hk => h₂ k (.inl hk)) g hp
    (X.fixes_base e σ τ he hq hu hz hx) X.y X.B.point X.hy X.M

/-- Choose one actual point of the geometric orbit per realized function. -/
theorem representatives (A : LPair D)
    (hfin : (Set.range (fun X : Entry A Ω => X.code)).Finite) :
    ∃ Q : Set (Geom L.group), Q.Finite ∧ ∀ X : Entry A Ω,
      ∃ r ∈ Q, D.StablyConjugateSpecial X.B.point r := by
  classical
  let p := fun X : Entry A Ω => X.code
  let := hfin.fintype
  let rep : Set.range p → Entry A Ω := fun c => c.property.choose
  let point := fun c : Set.range p => (rep c).B.point
  refine ⟨Set.range point, Set.finite_range point, fun X => ?_⟩
  let c : Set.range p := ⟨p X, X, rfl⟩
  exact ⟨point c, Set.mem_range_self c, X.stable (rep c) c.property.choose_spec.symm⟩

end SpecialOrbit

open SpecialOrbit

/-- Use a special base pair with a stable model when there is one in the
orbit. In the other case there are no points to cover. -/
theorem specialOrbitReduction : SpecialOrbitReductionStatement.{u} := by
  intro hg hf F _ _ G hG θ L D q Ω hΩ
  by_cases h : ∃ A : LPair D, A.Special ∧ Nonempty (StableModel L A.point) ∧
      ∃ y, (geomChart L.twist).conj y q = A.point
  · obtain ⟨A, hA, ⟨M⟩, y, hy⟩ := h
    obtain ⟨Q, hQ, cover⟩ := representatives A (finite_codes hg hf hG hΩ A hA M)
    refine ⟨Q, hQ, ?_⟩
    rintro r N R P ⟨v, hv⟩ ⟨δ, hδ, ⟨B, hB, hsp⟩, x, hx⟩
    subst hB
    have he : (geomChart L.twist).conj (y⁻¹ * v) A.point = B.point := by
      rw [← hy, ← TwistedSpace.conj_mul, mul_inv_cancel_left, hv]
    exact cover ⟨B, hsp, y⁻¹ * v, he, N, R, P, δ, hδ, x, hx⟩
  · refine ⟨∅, Set.finite_empty, ?_⟩
    rintro r M R P hr ⟨δ, _, ⟨A, hA, hsp⟩, _⟩
    subst r
    exact False.elim (h ⟨A, hsp, ⟨M⟩, hr⟩)

end Langlands.Stabilization.TwistedElliptic
