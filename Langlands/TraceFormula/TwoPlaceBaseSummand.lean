import Langlands.TraceFormula.TwoPlaceBasePoint
import Langlands.TraceFormula.PrescribedDivisionOccurrence
import Langlands.TraceFormula.DivisionAutomorphicGlobalizationProof
import Langlands.Analysis.IrreducibleSubmoduleSubsets
import Langlands.Representation.Classification.SupercuspidalInfiniteDimensional

/-!
# A base summand of `L²([Aˣ])` with prescribed local components

Let `A` be a central division algebra over a number field `E`, which is a division algebra at
two finite places `p₁`, `p₂` and split at a third finite place `u`. Given an irreducible
admissible representation `B` of a local model `Δ₁ˣ` of `(E_{p₁} ⊗ A)ˣ` with a scalar character
of finite order, this module finds an irreducible summand `P₁ i₀` of a Hilbert sum decomposition
of the canonical `L²([Aˣ])` whose local components are `B` at `p₁`, the trivial representation
at `p₂` and a supercuspidal representation of `GL_n(E_u)` at `u`; the summand is infinite
dimensional when `n ≥ 2`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false

section Embedding

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  [∀ v : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  {U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v)))}
  {μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v))}
  [∀ v, (μp v).IsHaarMeasure]
  {μinf : Measure (InfiniteAdelicGroupPoints F G)} [μinf.IsHaarMeasure]

omit [μinf.IsHaarMeasure] in
/-- A local representation embedded in an irreducible subspace `P` of `L²([G])`, on which the
projection to a summand `W i` is injective, is equivalent to the local component of `W i`. -/
theorem SummandFactorization.exists_equiv_of_embedding {I : Type}
    (W : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [∀ i, CompleteSpace (W i)]
    (hWinv : ∀ i g x, x ∈ W i →
      RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ W i)
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) (i : I)
    (hinj : ∀ x ∈ P, (W i).starProjection x = 0 → x = 0)
    (D : SummandFactorization hG U hU μp μinf (W i)) (v : Langlands.Global.FinitePlace F)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints F G (.inr v)) V) (hρ : IsSmooth ρ)
    (hirr : ρ.IsIrreducible)
    (j : V →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) (hj0 : j ≠ 0)
    (hjP : LinearMap.range j ≤ P)
    (hj : ∀ g x, j (ρ g x) = RestrictionSplitCentre.canonicalL2RightAction F G
      centralSplitTorusCharacter hG (ofPlace F G (.inr v) g) (j x)) :
    ∃ e : V ≃ₗ[ℂ] D.V v, ∀ y x, e (ρ y x) = D.ρ v y (e x) := by
  obtain ⟨h0, hr, hi⟩ := starProjection_comp_intertwiner hG W hWinv P i hinj
    (ofPlace F G (.inr v)) ρ j hj0 hjP hj
  exact D.unique v V ρ hρ hirr _ h0 hr hi

omit [∀ v : Langlands.Global.FinitePlace F,
  TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- A summand `W i` of `L²([G])` containing, through the projection from an irreducible
subspace `P`, an infinite-dimensional irreducible local representation is infinite
dimensional. -/
theorem not_finiteDimensional_of_embedding {I : Type}
    (W : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [∀ i, CompleteSpace (W i)]
    (hWinv : ∀ i g x, x ∈ W i →
      RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ W i)
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) (i : I)
    (hinj : ∀ x ∈ P, (W i).starProjection x = 0 → x = 0) (v : Langlands.Global.FinitePlace F)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints F G (.inr v)) V) (hirr : ρ.IsIrreducible)
    (hinf : ¬ FiniteDimensional ℂ V)
    (j : V →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) (hj0 : j ≠ 0)
    (hjP : LinearMap.range j ≤ P)
    (hj : ∀ g x, j (ρ g x) = RestrictionSplitCentre.canonicalL2RightAction F G
      centralSplitTorusCharacter hG (ofPlace F G (.inr v) g) (j x)) :
    ¬ FiniteDimensional ℂ (W i) := by
  obtain ⟨h0, hr, hi⟩ := starProjection_comp_intertwiner hG W hWinv P i hinj
    (ofPlace F G (.inr v)) ρ j hj0 hjP hj
  let j' := (W i).starProjection.toLinearMap ∘ₗ j
  let : ρ.IsIrreducible := hirr
  let f : ρ.IntertwiningMap (summandLocalAction hG v) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ (summandLocalAction hG v) j' hi
  have hf : Function.Injective j' := by
    refine (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right fun hf0 => h0 ?_
    exact LinearMap.ext fun x => congrArg (fun φ : ρ.IntertwiningMap (summandLocalAction hG v) =>
      φ x) hf0
  intro hfin
  apply hinf
  let j'' : V →ₗ[ℂ] W i := j'.codRestrict (W i) (fun x => hr ⟨x, rfl⟩)
  exact Module.Finite.of_injective j'' fun a b h => hf (congrArg Subtype.val h)

end Embedding

section Transport

/-- An equivalence of a representation `τ` of `G'` pulled back along `c : H →* G'` with a
representation `σ` of `H` gives an equivalence of `σ ∘ f` with `τ`, for a right inverse `f`
of `c`. -/
theorem nonempty_equiv_comp_of_intertwining {H G' : Type*} [Group H] [Group G']
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ H W) (τ : Representation ℂ G' V) (c : H →* G') (f : G' →* H)
    (hcf : ∀ g, c (f g) = g) (e : V ≃ₗ[ℂ] W) (he : ∀ y x, e (τ (c y) x) = σ y (e x)) :
    Nonempty (Representation.Equiv (σ.comp f) τ) := by
  refine ⟨Representation.Equiv.mk e.symm fun g => LinearMap.ext fun w => ?_⟩
  change e.symm (σ (f g) w) = τ g (e.symm w)
  apply e.injective
  rw [e.apply_symm_apply]
  calc σ (f g) w = σ (f g) (e (e.symm w)) := by rw [e.apply_symm_apply]
    _ = e (τ (c (f g)) (e.symm w)) := (he _ _).symm
    _ = e (τ g (e.symm w)) := by rw [hcf]

end Transport

section BaseSummand

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] [Algebra.IsCentral E A]

set_option maxHeartbeats 25600000 in
/-- **A base summand with prescribed local components.** Let `r ≥ 1`, `A` a central division
algebra over `E` (a nontrivial ring in which every nonzero element is a unit), `P₁` a Hilbert sum
family of closed invariant subspaces of the canonical `L²([Aˣ])` with factorization data `D₁`,
and `p₁`, `p₂`, `u` three distinct finite places, with local models `Δ₁`, `Δ₂` of `E_{p₁} ⊗ A`,
`E_{p₂} ⊗ A` and a matrix chart `su` of `E_u ⊗ A` onto `M_{r+1}(E_u)`. For an irreducible
admissible representation `B` of `Δ₁ˣ` with a scalar character of finite order there are a
summand `P₁ i₀` and an irreducible supercuspidal representation `πu` of `GL_{r+1}(E_u)` with
scalar character `χu` such that, through the charts, the local components of `P₁ i₀` are `B` at
`p₁`, the trivial representation at `p₂` and `πu` at `u`, and `P₁ i₀` is infinite
dimensional. -/
theorem exists_twoPlaceBaseSummand (r : ℕ) (hr : 1 ≤ r) (hnt : (0 : A) ≠ 1)
    (hunit : ∀ a : A, a ≠ 0 → IsUnit a)
    (hD : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
    [∀ v : Langlands.Global.FinitePlace E, TotallyDisconnectedSpace (PlaceGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v))]
    (hX : CompactSpace (RestrictionSplitCentre.CanonicalQuotient E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))
    {U : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v))}
    {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v)))}
    {μp : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v))}
    [∀ v, (μp v).IsHaarMeasure]
    {μinf : Measure (InfiniteAdelicGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))}
    {I : Type} (P₁ : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
    [∀ i, CompleteSpace (P₁ i)]
    (hsum : IsHilbertSum ℂ (fun i => P₁ i) (fun i => (P₁ i).subtypeₗᵢ))
    (hinv : ∀ i g x, x ∈ P₁ i → RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hD g x ∈
        P₁ i)
    (D₁ : ∀ i, SummandFactorization hD U hU μp μinf (P₁ i))
    (p₁ p₂ u : Langlands.Global.FinitePlace E) (h12 : p₁ ≠ p₂) (h1u : p₁ ≠ u) (h2u : p₂ ≠ u)
    (Δ₁ : Type) [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
    [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [TopologicalSpace Δ₁]
    [IsModuleTopology (FiniteCompletion E p₁) Δ₁]
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    (B : SmoothRep.{0, 0, 0} ℂ Δ₁ˣ) (hB : B.representation.IsIrreducible)
    (hBa : IsAdmissible B.representation) (ω₁ : (FiniteCompletion E p₁)ˣ →* ℂˣ)
    (hω₁ : ∃ m : ℕ, 0 < m ∧ ω₁ ^ m = 1)
    (hωB : Classification.HasScalarCharacter B.representation
      (Units.map (algebraMap (FiniteCompletion E p₁) Δ₁ : FiniteCompletion E p₁ →* Δ₁)) ω₁)
    (Δ₂ : Type) [DivisionRing Δ₂] [Algebra (FiniteCompletion E p₂) Δ₂]
    [FiniteDimensional (FiniteCompletion E p₂) Δ₂] [TopologicalSpace Δ₂]
    [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    (su : FiniteCompletion E u ⊗[E] A ≃ₐ[FiniteCompletion E u]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E u)) :
    ∃ (i₀ : I) (πu : SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) (FiniteCompletion E u)))
      (χu : (FiniteCompletion E u)ˣ →* ℂˣ),
      πu.representation.IsIrreducible ∧ GeneralLinear.IsSupercuspidal πu.representation ∧
      (∀ t, πu.representation (GeneralLinear.scalar t) = (χu t : ℂ) • 1) ∧
      Nonempty (Representation.Equiv (((D₁ i₀).ρ p₁).comp
        (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom) B.representation) ∧
      Nonempty (Representation.Equiv (((D₁ i₀).ρ p₂).comp
        (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).symm.toMonoidHom)
        (Representation.trivial ℂ Δ₂ˣ ℂ)) ∧
      Nonempty (Representation.Equiv ((((D₁ i₀).ρ u).comp
        (divisionSplitLocalEquiv E A (r + 1) u su).symm.toMonoidHom).comp
          (splitLocalChart E (r + 1) u).symm.toMonoidHom) πu.representation) ∧
      ¬ FiniteDimensional ℂ (P₁ i₀) := by
  classical
  let := FiniteCompletion.valuativeRel u
  let := FiniteCompletion.isNonarchimedeanLocalField u
  obtain ⟨Bu, ηu, m, hBu, hBus, hm, hηm, hηu⟩ :=
    JacquetLanglands.exists_finiteOrder_supercuspidal (F := FiniteCompletion E u)
      (Nat.succ_pos r)
  -- the division ring structure of `A`, used only for the globalization
  let divA : Unit → DivisionRing A := fun _ =>
    letI : Nontrivial A := ⟨⟨0, 1, hnt⟩⟩
    DivisionRing.ofIsUnitOrEqZero fun x => (em (x = 0)).elim Or.inr fun hx => Or.inl (hunit x hx)
  -- the local factors at the three places
  let Pf₁ := (letI : DivisionRing A := divA ()
    DivisionOccurrenceFactor.of_finiteOrderDivisionChart E A p₁ t₁ B hB hBa ω₁ hω₁ hωB)
  let Pf₂ := (letI : DivisionRing A := divA ()
    DivisionOccurrenceFactor.trivial E A p₂ t₂)
  let Pfu := (letI : DivisionRing A := divA ()
    DivisionOccurrenceFactor.of_splitSupercuspidal E A u r su Bu hBu hBus ηu ⟨m, hm, hηm⟩ hηu)
  obtain ⟨Pf, hP₁, hP₂, hPu⟩ := (letI : DivisionRing A := divA ()
    exists_divisionOccurrenceFactors_threePlaces E A p₁ p₂ u h12 h1u h2u Pf₁ Pf₂ Pfu)
  obtain ⟨ω, hω, -, hωact⟩ := (letI : DivisionRing A := divA ()
    exists_character_for_divisionOccurrenceFactors E A _ Pf)
  -- the global occurrence
  obtain ⟨Pg, hPg0, hPgc, hPginv, hPgirr, -, hemb⟩ := (letI : DivisionRing A := divA ()
    divisionAutomorphicGlobalization E A hD hX ω hω _ (fun p => (Pf p).rep)
      (fun p => (Pf p).rep.representation) (fun p => ⟨(Pf p).irreducible, (Pf p).admissible⟩)
      hωact (fun p => (Pf p).compactScalarSupport))
  -- the occurrence for the module structure of `L²` used here
  let Pm : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))) :=
    { carrier := {x | x ∈ Pg}
      add_mem' := fun ha hb => Pg.add_mem ha hb
      zero_mem' := Pg.zero_mem
      smul_mem' := fun c x hx => Pg.smul_mem c hx }
  have hPm : ∀ x, x ∈ Pm ↔ x ∈ Pg := fun x => Iff.rfl
  have hPm0 : Pm ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff Pg).mp hPg0
    have h1 := (hPm x).mpr hx
    have h2 := (hPm _).mpr Pg.zero_mem
    rw [hbot] at h1 h2
    exact hx0 (((Submodule.mem_bot ℂ).mp h1).trans ((Submodule.mem_bot ℂ).mp h2).symm)
  have hPmc : IsClosed (Pm : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))) := hPgc
  have hPminv : ∀ g x, x ∈ Pm → RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hD g x ∈
        Pm := fun g x hx => (hPm _).mpr (hPginv g x ((hPm x).mp hx))
  have hPmirr : ∀ Q : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))), Q ≤ Pm →
      IsClosed (Q : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))) →
      (∀ g x, x ∈ Q → RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hD g x ∈
          Q) → Q = ⊥ ∨ Q = Pm := by
    intro Q hQ hQc hQinv
    have a1 := Langlands.Analysis.subset_zero_or_superset_of_irreducible
        (fun g x => RestrictionSplitCentre.canonicalL2RightAction E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hD
            g x) Pg hPgirr
    have b2 := a1 {x | x ∈ Q} (fun x hx => (hPm x).mp (hQ hx))
    have b3 := b2 hQc
    have b4 := b3 Q.zero_mem
    have b5 := b4 (fun x hx y hy => Q.add_mem hx hy)
    have b6 := b5 (fun c x hx => Q.smul_mem c hx)
    have b7 := b6 hQinv
    rcases b7 with h | h
    · left
      exact (Submodule.eq_bot_iff Q).mpr fun x hx => h x hx 0 Q.zero_mem
    · right
      exact le_antisymm hQ fun x hx => h x ((hPm x).mp hx)
  -- the base summand
  obtain ⟨i₀, hinj⟩ := exists_summand_starProjection_injective hD P₁ hsum hinv Pm hPm0 hPmc
    hPminv hPmirr
  have hemb₁ := hemb ⟨p₁, by simp⟩
  have hemb₂ := hemb ⟨p₂, by simp⟩
  have hembu := hemb ⟨u, by simp⟩
  rw [hP₁] at hemb₁
  rw [hP₂] at hemb₂
  rw [hPu] at hembu
  obtain ⟨j₁, hj₁0, hj₁⟩ := hemb₁
  obtain ⟨j₂, hj₂0, hj₂⟩ := hemb₂
  obtain ⟨ju, hju0, hju⟩ := hembu
  -- the local representations, with their division ring structure fixed
  let R₁ := (letI : DivisionRing A := divA (); Pf₁.rep)
  let R₂ := (letI : DivisionRing A := divA (); Pf₂.rep)
  let Ru := (letI : DivisionRing A := divA (); Pfu.rep)
  have hR₁ : R₁.representation.IsIrreducible := (letI : DivisionRing A := divA (); Pf₁.irreducible)
  have hR₂ : R₂.representation.IsIrreducible := (letI : DivisionRing A := divA (); Pf₂.irreducible)
  have hRu : Ru.representation.IsIrreducible := (letI : DivisionRing A := divA (); Pfu.irreducible)
  -- the embeddings as linear maps into `L²`
  let j₁' : R₁ →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) :=
    { toFun := fun x => Subtype.val (j₁ x)
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  let j₂' : R₂ →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) :=
    { toFun := fun x => Subtype.val (j₂ x)
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  let ju' : Ru →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) :=
    { toFun := fun x => Subtype.val (ju x)
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  have hj₁'0 : j₁' ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ : ∃ x, j₁ x ≠ 0 := by
      by_contra! h
      exact hj₁0 (LinearMap.ext h)
    apply hx
    have h1 : j₁' x = j₁' 0 := by rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]
    have h2 : j₁ x = j₁ 0 := Subtype.ext h1
    rw [h2, map_zero]
  have hj₂'0 : j₂' ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ : ∃ x, j₂ x ≠ 0 := by
      by_contra! h
      exact hj₂0 (LinearMap.ext h)
    apply hx
    have h1 : j₂' x = j₂' 0 := by rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]
    have h2 : j₂ x = j₂ 0 := Subtype.ext h1
    rw [h2, map_zero]
  have hju'0 : ju' ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ : ∃ x, ju x ≠ 0 := by
      by_contra! h
      exact hju0 (LinearMap.ext h)
    apply hx
    have h1 : ju' x = ju' 0 := by rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]
    have h2 : ju x = ju 0 := Subtype.ext h1
    rw [h2, map_zero]
  have hj₁T : ∀ x, j₁' x ∈ Pm := fun x => (hPm _).mpr (j₁ x).2
  have hj₂T : ∀ x, j₂' x ∈ Pm := fun x => (hPm _).mpr (j₂ x).2
  have hjuT : ∀ x, ju' x ∈ Pm := fun x => (hPm _).mpr (ju x).2
  obtain ⟨e₁, he₁⟩ := SummandFactorization.exists_equiv_of_embedding hD P₁ hinv Pm i₀ hinj
    (D₁ i₀) p₁ R₁.representation R₁.isSmooth hR₁ j₁' hj₁'0
    (by rintro _ ⟨x, rfl⟩; exact hj₁T x) hj₁
  obtain ⟨e₂, he₂⟩ := SummandFactorization.exists_equiv_of_embedding hD P₁ hinv Pm i₀ hinj
    (D₁ i₀) p₂ R₂.representation R₂.isSmooth hR₂ j₂' hj₂'0
    (by rintro _ ⟨x, rfl⟩; exact hj₂T x) hj₂
  obtain ⟨eu, heu⟩ := SummandFactorization.exists_equiv_of_embedding hD P₁ hinv Pm i₀ hinj
    (D₁ i₀) u Ru.representation Ru.isSmooth hRu ju' hju'0
    (by rintro _ ⟨x, rfl⟩; exact hjuT x) hju
  -- the infinite dimensionality
  have hinfu : ¬ FiniteDimensional ℂ Ru := by
    let := hBu
    have : Nontrivial Bu :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear (r + 1) (FiniteCompletion E u)))
        Bu.representation.asModule
    have h := GeneralLinear.not_finiteDimensional_of_isSupercuspidal (V := Bu) (by omega)
      Bu.representation hBus
    exact h
  have hinf := not_finiteDimensional_of_embedding hD P₁ hinv Pm i₀ hinj u
    Ru.representation hRu hinfu ju' hju'0
    (by rintro _ ⟨x, rfl⟩; exact hjuT x) hju
  -- the chart at `u`
  let cu := (letI : DivisionRing A := divA (); splitLocalChartContinuousEquiv E A u r su)
  have hcu : ∀ y, cu y =
      splitLocalChart E (r + 1) u (divisionSplitLocalEquiv E A (r + 1) u su y) := fun y => by
    show _ = localGLEquiv E (r + 1) (.inr u) (divisionSplitLocalEquiv E A (r + 1) u su y)
    rw [localGLEquiv_divisionSplitLocalEquiv]
    rfl
  refine ⟨i₀, Bu, ηu.toMonoidHom, hBu, hBus, fun t => hηu t, ?_, ?_, ?_, hinf⟩
  · exact nonempty_equiv_comp_of_intertwining ((D₁ i₀).ρ p₁) B.representation
      (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).toMonoidHom
      (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom
      (fun g => (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).apply_symm_apply g) e₁ he₁
  · exact nonempty_equiv_comp_of_intertwining ((D₁ i₀).ρ p₂) (Representation.trivial ℂ Δ₂ˣ ℂ)
      (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).toMonoidHom
      (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).symm.toMonoidHom
      (fun g => (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).apply_symm_apply g) e₂ he₂
  · exact nonempty_equiv_comp_of_intertwining ((D₁ i₀).ρ u) Bu.representation
      cu.toMonoidHom
      ((divisionSplitLocalEquiv E A (r + 1) u su).symm.toMonoidHom.comp
        (splitLocalChart E (r + 1) u).symm.toMonoidHom)
      (fun g => by
        change cu
          ((divisionSplitLocalEquiv E A (r + 1) u su).symm
            ((splitLocalChart E (r + 1) u).symm g)) = g
        rw [hcu, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply])
      eu heu

end BaseSummand

end Langlands.TraceFormula
