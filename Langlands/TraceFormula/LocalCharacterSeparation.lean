import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.JacquetLanglands.FiniteCharacterExtension
import Langlands.Representation.Character.FiniteFamilyProof
import Langlands.Representation.OrbitSpan
import Langlands.TraceFormula.FiniteProductSeparation

/-! # Separation by local character distributions -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.TraceFormula

open HarmonicAnalysis QuotientIntegration

universe uG uH uV

section Transport

variable {G : Type uG} {H : Type uH} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]

/-- A topological group isomorphism identifies the quotients by the centers. -/
theorem compactCentralQuotient_of_equiv (e : G ≃ₜ* H)
    [CompactSpace (LeftQuotient (Subgroup.center H))] :
    CompactSpace (LeftQuotient (Subgroup.center G)) := by
  have he (g : G) : e g ∈ Subgroup.center H ↔ g ∈ Subgroup.center G := by
    rw [← Subgroup.map_center_eq e.toMulEquiv]
    exact Subgroup.mem_map_iff_mem e.injective
  exact (cosetHomeomorph e he).symm.compactSpace

variable [IsTopologicalGroup G] [IsTopologicalGroup H]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]

/-- A measure-preserving chart transports a character and its test together. -/
theorem distribution_comp_equiv_of_measurePreserving {μ : Measure G} {ν : Measure H}
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] (e : G ≃ₜ* H) (he : MeasurePreserving e μ ν)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (hρ : IsAdmissible ρ) (heρ : IsAdmissible (ρ.comp e.toMonoidHom)) (f : SchwartzBruhat G) :
    Character.distribution μ (ρ.comp e.toMonoidHom) heρ f =
      Character.distribution ν ρ hρ (Hecke.TestFunction.pullback e.symm.toHomeomorph f) := by
  have hν := he.map_eq.symm
  subst ν
  exact BaseChange.distribution_comp_equiv e μ ρ hρ heρ f

end Transport

section CompactCentralQuotient

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An irreducible admissible representation of a group compact modulo its
center is finite dimensional. -/
theorem finiteDimensional_of_compactCentralQuotient
    [CompactSpace (LeftQuotient (Subgroup.center G))]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) : FiniteDimensional ℂ V := by
  classical
  have : Nontrivial V := CharacterSeparation.nontrivial_of_isIrreducible hirr
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨U, hU⟩ := hρ.1 v
  let W := fixedVectors ρ U.toSubgroup
  let : FiniteDimensional ℂ W := hρ.2 U
  let q := leftQuotientMap (Subgroup.center G)
  let O (g : G) := q '' ((g * ·) '' (U : Set G))
  have hfixed (k : U) : ρ k.1 v = v := hU k
  have hO (g : G) : IsOpen (O g) :=
    (leftQuotient_isOpenQuotientMap (Subgroup.center G)).isOpenMap _
      (isOpenMap_mul_left g _ U.isOpen)
  have hcover : (Set.univ : Set (LeftQuotient (Subgroup.center G))) ⊆ ⋃ g, O g := by
    intro x _
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    exact Set.mem_iUnion.mpr ⟨g, g, ⟨1, U.one_mem, mul_one g⟩, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hO hcover
  let B (g : s) := W.map (ρ g.1)
  let : ∀ g : s, FiniteDimensional ℂ (B g) := fun g =>
    inferInstanceAs (FiniteDimensional ℂ (W.map (ρ g.1)))
  let M := ⨆ g : s, B g
  let : FiniteDimensional ℂ M := Submodule.finiteDimensional_iSup B
  have hspan : Submodule.span ℂ (Set.range fun g => ρ g v) ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    obtain ⟨t, ht, _, ⟨u, hu, rfl⟩, hcoset⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (q g)))
    have hz : g * (t * u)⁻¹ ∈ Subgroup.center G :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact hcoset)
    let z := g * (t * u)⁻¹
    have hzW : ρ z v ∈ W := by
      intro k
      change ρ k.1 (ρ z v) = ρ z v
      rw [← Module.End.mul_apply, ← map_mul, Subgroup.mem_center_iff.mp hz k.1,
        map_mul, Module.End.mul_apply, hfixed k]
    have hg : g = t * (z * u) := by
      calc
        g = z * (t * u) := (inv_mul_cancel_right g (t * u)).symm
        _ = t * (z * u) := by rw [← mul_assoc, ← Subgroup.mem_center_iff.mp hz t, mul_assoc]
    have hgv : ρ g v = ρ t (ρ z v) := by
      rw [hg, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hfixed ⟨u, hu⟩]
    apply Submodule.mem_iSup_of_mem (⟨t, ht⟩ : s)
    exact ⟨ρ z v, hzW, hgv.symm⟩
  rw [span_range_orbit_eq_top hirr hv] at hspan
  have hM : M = ⊤ := top_le_iff.mp hspan
  exact FiniteDimensional.of_injective
    (LinearMap.codRestrict M LinearMap.id fun x => by
      rw [hM]
      exact Submodule.mem_top)
    (fun _ _ h => congrArg Subtype.val h)

end CompactCentralQuotient

section Characters

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- The irreducible admissible character distributions realized in a fixed
carrier universe. -/
def irreducibleDistributions : Set (Distribution G) :=
  {d | ∃ A : SmoothRep.{0, uG, uV} ℂ G, ∃ hA : A.IsAdmissible,
    A.IsIrreducible ∧ Character.distribution μ A.representation hA = d}

theorem distribution_mem_irreducibleDistributions
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) :
    Character.distribution μ ρ hρ ∈ irreducibleDistributions.{uG, uV} μ :=
  ⟨SmoothRep.of ρ hρ.1, hρ, hirr, rfl⟩

private theorem isSeparatingOn_irreducibleDistributions_of_extension
    (X : Set (SchwartzBruhat G))
    (hext : ∀ (ι : Type uG) [Fintype ι] (A : ι → SmoothRep.{0, uG, uV} ℂ G)
      (hA : ∀ i, (A i).IsAdmissible) (_hirr : ∀ i, (A i).IsIrreducible) (c : ι → ℂ),
      (∀ f ∈ X, ∑ i, c i * Character.distribution μ (A i).representation (hA i) f = 0) →
      ∀ f, ∑ i, c i * Character.distribution μ (A i).representation (hA i) f = 0) :
    IsSeparatingOn (irreducibleDistributions.{uG, uV} μ) X := by
  classical
  intro S c hS hzero d hd
  have hA (i : S) := hS i.1 i.2
  choose A hAdm hirr hchar using hA
  let e := (Fintype.equivFin S).symm
  have hne : Pairwise (fun i j : Fin (Fintype.card S) =>
      ¬ Nonempty ((A (e i)).representation.Equiv (A (e j)).representation)) := by
    intro i j hij ⟨E⟩
    apply hij
    apply e.injective
    apply Subtype.ext
    rw [← hchar (e i), ← hchar (e j)]
    exact Character.distribution_eq_of_equivariant μ _ (hAdm (e i)) _ (hAdm (e j))
      E.toLinearEquiv (fun g x => DFunLike.congr_fun (E.toIntertwiningMap.isIntertwining' g) x)
  have hind := Character.finiteFamilyLinearIndependence G μ (Fintype.card S)
    (fun i => A (e i)) (fun i => hAdm (e i)) (fun i => hirr (e i)) hne
  have hindS : LinearIndependent ℂ (fun i : S => (i : Distribution G)) :=
    (linearIndependent_equiv' e (funext fun i => (hchar (e i)).symm)).mp hind
  have hzero' (f : SchwartzBruhat G) (hf : f ∈ X) :
      ∑ i : S, c i.1 * Character.distribution μ (A i).representation (hAdm i) f = 0 := by
    simp only [hchar]
    exact (Finset.sum_attach S (fun d => c d * d f)).trans (hzero f hf)
  have hlin : ∑ i : S, c i.1 • (i : Distribution G) = 0 := by
    ext1 f
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      hchar] using hext S A hAdm hirr (fun i => c i.1) hzero' f
  exact (Fintype.linearIndependent_iff.mp hindS) (fun i => c i.1) hlin ⟨d, hd⟩

/-- Distinct irreducible admissible characters separate on all local test functions. -/
theorem isSeparatingOn_irreducibleDistributions :
    IsSeparatingOn (irreducibleDistributions.{uG, uV} μ) Set.univ :=
  isSeparatingOn_irreducibleDistributions_of_extension μ Set.univ
    (fun _ _ _ _ _ _ h f => h f (Set.mem_univ _))

/-- On a group compact modulo its center, distinct irreducible admissible
characters separate on tests supported in any dense open set. -/
theorem isSeparatingOn_irreducibleDistributions_of_dense
    [CompactSpace (LeftQuotient (Subgroup.center G))]
    {R : Set G} (ho : IsOpen R) (hd : Dense R) :
    IsSeparatingOn (irreducibleDistributions.{uG, uV} μ)
      {f : SchwartzBruhat G | Function.support (f : G → ℂ) ⊆ R} := by
  refine isSeparatingOn_irreducibleDistributions_of_extension μ _ ?_
  intro ι _ A hA hirr c hzero
  let : ∀ i, FiniteDimensional ℂ (A i) := fun i =>
    finiteDimensional_of_compactCentralQuotient (A i).representation (hA i) (hirr i)
  exact JacquetLanglands.sum_distribution_eq_zero_of_dense
    (fun i => (A i).representation) hA c ho hd μ hzero

end Characters

end Langlands.TraceFormula
