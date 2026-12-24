import Langlands.TraceFormula.Ordinary.SectionProfiles
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionModel

/-! # Compact orbits of inducing forms inside the Hilbert realization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Langlands.Analysis

namespace Langlands.TraceFormula.Ordinary.SectionProfiles

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G

section Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Representation ℂ (AdelicGroupPoints F G) H}
    {Γ : Subgroup (AdelicGroupPoints F G)} (R : Realization ρ Γ)
    (K : Subgroup (InfiniteAdelicGroupPoints F G)) (J : OpenSubgroup (FiniteAdelicGroupPoints F G))

/-- The span of the joint archimedean and finite compact orbit. -/
def orbit {ρ : Representation ℂ (AdelicGroupPoints F G) H} (x : H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun p : K × J =>
    ρ (ofInfinite F G p.1.val * ofFinite F G p.2.val) x)

-- The representation is the only datum needed to take the orbit.
variable (ρ) in
private theorem mem_orbit (x : H) : x ∈ orbit (ρ := ρ) K J x := by
  apply Submodule.subset_span
  refine ⟨(1, 1), ?_⟩
  change ρ (ofInfinite F G 1 * ofFinite F G 1) x = x
  rw [map_one, map_one, one_mul, map_one]
  rfl

private theorem orbit_le (x : R.forms) : orbit (ρ := ρ) K J x.val ≤ R.forms := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  exact R.invariant _ _ x.property

variable (ρ) in
private theorem stable_infinite (x : H) (k : K) :
    ∀ y ∈ orbit (ρ := ρ) K J x, ρ (ofInfinite F G k.val) y ∈ orbit (ρ := ρ) K J x := by
  change orbit (ρ := ρ) K J x ≤ (orbit (ρ := ρ) K J x).comap (ρ (ofInfinite F G k.val))
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, b⟩, rfl⟩
  apply Submodule.subset_span
  exact ⟨(k * a, b), by simp only [Subgroup.coe_mul, map_mul, mul_assoc, Module.End.mul_apply]⟩

variable (ρ) in
private theorem stable_finite (x : H) (j : J) :
    ∀ y ∈ orbit (ρ := ρ) K J x, ρ (ofFinite F G j.val) y ∈ orbit (ρ := ρ) K J x := by
  change orbit (ρ := ρ) K J x ≤ (orbit (ρ := ρ) K J x).comap (ρ (ofFinite F G j.val))
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, b⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨(a, j * b), ?_⟩
  change ρ (ofInfinite F G a.val * ofFinite F G (j.val * b.val)) x = _
  rw [map_mul (ofFinite F G), ← mul_assoc, (factors_commute F G a.val j.val).eq,
    mul_assoc, map_mul ρ, Module.End.mul_apply]

private theorem translate_finite (J : Set Af) (hJ : IsCompact J) (L : Subgroup Af)
    (hL : IsOpen (L : Set Af)) :
    ∃ t : Finset Af, ∀ j ∈ J, ∃ d ∈ t, d⁻¹ * j ∈ L := by
  let U (d : Af) := (fun j => d⁻¹ * j) ⁻¹' (L : Set Af)
  obtain ⟨t, ht⟩ := hJ.elim_finite_subcover U
    (fun d => hL.preimage (continuous_const.mul continuous_id))
    (fun j _ => Set.mem_iUnion.mpr ⟨j, show j⁻¹ * j ∈ L by simp⟩)
  refine ⟨t, fun j hj => ?_⟩
  obtain ⟨d, hd, h⟩ := Set.mem_iUnion₂.mp (ht hj)
  exact ⟨d, hd, h⟩

/-- Finite-dimensionality of the archimedean translates and open level of a
function imply finite-dimensionality of the joint orbit in the representation. -/
theorem finite_orbit (hJ : IsCompact (J : Set Af)) (x : R.forms)
    (hk : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K =>
      fun g : A => (R.eval x).val (g * ofInfinite F G k.val))))
    (L : Subgroup Af) (hL : IsOpen (L : Set Af))
    (hl : ∀ l ∈ L, ∀ g, (R.eval x).val (g * ofFinite F G l) = (R.eval x).val g) :
    FiniteDimensional ℂ (orbit (ρ := ρ) K J x.val) := by
  obtain ⟨t, ht⟩ := translate_finite J hJ L hL
  let B := Submodule.span ℂ (Set.range fun k : K =>
    fun g : A => (R.eval x).val (g * ofInfinite F G k.val))
  let : FiniteDimensional ℂ B := hk
  let τ (d : Af) : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
    { toFun := fun f g => f (g * ofFinite F G d)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W := ⨆ d : t, B.map (τ d.val)
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_iSup _
  let e := (Langlands.Endoscopy.RationalPullback.Functions Γ).subtype.comp R.eval
  have hle : orbit (ρ := ρ) K J x.val ≤ (W.comap e).map R.forms.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k, j⟩, rfl⟩
    obtain ⟨d, hd, hj⟩ := ht j.val j.property
    refine ⟨⟨_, R.invariant _ _ x.property⟩, ?_, rfl⟩
    change (R.eval ⟨_, R.invariant _ _ x.property⟩).val ∈ W
    rw [R.equivariant _ x]
    apply le_iSup (fun d : t => B.map (τ d.val)) ⟨d, hd⟩
    refine ⟨_, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    funext g
    change (R.eval x).val (g * ofFinite F G d * ofInfinite F G k.val) =
      (R.eval x).val (g * (ofInfinite F G k.val * ofFinite F G j.val))
    rw [mul_assoc, ← (factors_commute F G k.val d).eq, ← mul_assoc, ← mul_assoc]
    have h := hl (d⁻¹ * j.val) hj (g * ofInfinite F G k.val * ofFinite F G d)
    rw [map_mul, map_inv, ← mul_assoc, mul_inv_cancel_right] at h
    exact h.symm
  have : FiniteDimensional ℂ (W.comap e) := FiniteDimensional.of_injective
    (e.restrict (p := W.comap e) (q := W) (fun _ h => h))
    (fun a b h => Subtype.ext (R.injective (Subtype.ext (congrArg (fun z : W => z.val) h))))
  exact Submodule.finiteDimensional_of_le hle

end Orbit

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {X : InducingParabolic D M}
    {Γ : Subgroup (AdelicGroupPoints F G)} (R : X.RealizedAction 1 Γ)
    (J : OpenSubgroup (FiniteAdelicGroupPoints F G))

local notation "K" => D.K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))
local notation "σ" => characterTwist R.ρ 1

set_option backward.isDefEq.respectTransparency false in
private theorem dense_of_generators (B : Submodule ℂ X.Space)
    (hB : ∀ {v h}, X.IsForm v → X.Represents h v → h ∈ B) :
    B.topologicalClosure = ⊤ := by
  let V := inducedHilbertSpace D.K X.hK.isCompact D.rho D.hsmooth D.hcalc
    X.p X.iU X.l X.μM X.e X.β
  let S := {u : Lp ℂ 2 X.measure | ∃ v, X.IsForm v ∧
    ⇑u =ᵐ[X.measure] inducedRestriction D.K X.p X.l v}
  have hle : Submodule.span ℂ S ≤ B.map V.subtype := by
    apply Submodule.span_le.mpr
    rintro u ⟨v, hv, hu⟩
    have h : u ∈ V := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, hv, hu⟩)
    exact ⟨⟨u, h⟩, hB hv hu, rfl⟩
  apply top_unique
  intro h _
  change h ∈ closure (B : Set X.Space)
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have hsub : (Submodule.span ℂ S : Set (Lp ℂ 2 X.measure)) ⊆ Subtype.val '' (B : Set X.Space) := by
    intro u hu
    obtain ⟨b, hb, rfl⟩ := hle hu
    exact ⟨b, hb, rfl⟩
  exact closure_mono hsub h.property

/-- A finite family of compact orbits separating continuous sections gives
finite-dimensional profiles in the Hilbert completion of the inducing forms. -/
theorem finite_induced (hJ : IsCompact (J : Set Af))
    (E : Submodule ℂ (↥(K) → ℂ)) [FiniteDimensional ℂ E]
    {m : ℕ} (r : Fin m → A)
    (hsep : ∀ x : R.R.forms, (∀ i (k : K) (j : J),
      (R.R.eval x).val (r i * ofInfinite F G k.val * ofFinite F G j.val) = 0) → x = 0) :
    FiniteDimensional ℂ (profileAtLevel (σ) (norm_characterTwist R.right.norm 1) (K) J E) := by
  let S := {V : Submodule ℂ X.Space | FiniteDimensional ℂ V ∧ V ≤ R.R.forms ∧
    (∀ k : K, ∀ x ∈ V, (σ) (ofInfinite F G k.val) x ∈ V) ∧
    (∀ j : J, ∀ x ∈ V, (σ) (ofFinite F G j.val) x ∈ V)}
  apply finite_profile (norm_characterTwist R.right.norm 1) R.R (K) J E r hsep S
  · apply dense_of_generators
    intro v h hv hh
    obtain ⟨x, rfl, he⟩ := (R.model.graph h v).mpr ⟨hv.1.2.1.1, hv.1.1, hv.2.1, hh⟩
    simp only [MonoidHom.one_apply, Circle.coe_one, one_mul] at he
    refine le_sSup (s := S) (a := orbit (ρ := σ) (K) J x.val) ?_ (mem_orbit (σ) (K) J x.val)
    refine ⟨?_, orbit_le R.R (K) J x, stable_infinite (σ) (K) J x.val, stable_finite (σ) (K) J x.val⟩
    obtain ⟨L, hL, hl⟩ := hv.1.2.1.2.2
    refine finite_orbit R.R (K) J hJ x ?_ L hL ?_
    · rw [he]
      exact hv.1.2.2.1
    · rw [he]
      exact hl
  · intro V hV
    have : FiniteDimensional ℂ V := hV.1
    exact V.closed_of_finiteDimensional
  · exact fun _ hV => hV.2.1
  · exact fun _ hV => hV.2.2.1
  · exact fun _ hV => hV.2.2.2

end Langlands.TraceFormula.Ordinary.SectionProfiles
