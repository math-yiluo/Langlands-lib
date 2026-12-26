import Langlands.Stabilization.Spectral.StableParts
import Langlands.Stabilization.Spectral.AdelicMultiplierSeparationProof
import Langlands.Stabilization.Spectral.AdelicTestTypesProof

/-! # Separating the stable parts of a semi-finite trace -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Global TraceFormula.TwistedDiscrete Shimura Shimura.LevelHecke AdelicTwist.Stability

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram V : Finset (FinitePlace F)} {I : Type w}

namespace AdelicSpectrum

variable (S : AdelicSpectrum.{v,w} D K ram I) {A : D.Stability} {a : I → ℂ}

private theorem values_zero {f : D.Test} (hf : f.val = 0) (i : I) : S.values f i = 0 := by
  let π := S.rep i
  have h : π.integrated f = (0 : ℂ) • π.integrated f := by
    rw [zero_smul]
    apply ContinuousLinearMap.ext
    intro x
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro l
    change l (π.integrated f x) = l 0
    rw [AdelicOmegaRep.integrated, (π.integrals f).choose_spec.2]
    simp [hf]
  exact (π.character_of_integrated_smul h).trans (zero_mul _)

private theorem span_mono {E E' : Set D.Test} (h : E ⊆ E') :
    S.valueSpan E ≤ S.valueSpan E' := Submodule.span_mono (Set.image_mono h)

private def generators (A : D.Stability) (K : AdelicLevels F G)
    (ram : Finset (FinitePlace F)) : Set D.Test :=
  {f | ∃ W, ram ⊆ W ∧ f ∈ A.nullTests K W}

private def closureTests (A : D.Stability) : Set D.Test :=
  {f | S.values f ∈ S.valueSpan (generators A K ram)}

variable [IsAffineHom G.X.hom] {N : AdelicSpectralNorms D}

local notation "InfChar" => CanonicalInfinitesimalCharacter F G D.smooth

/-- Vanishing extends by finite linearity, keeping the inner and outer
summation witnesses separate throughout. -/
theorem trace_eq_zero_of_values_mem {E : Set D.Test} (ha : S.IsSemiFinite N a)
    (hz : ∀ f ∈ E, S.trace a f = 0) {f : D.Test} (hf : S.values f ∈ S.valueSpan E) :
    S.trace a f = 0 := by
  have aux (x : I → ℂ) (hx : x ∈ S.valueSpan E) :
      ∃ u : InfChar → ℂ, (∀ ν, HasSum (fun i => S.infinitesimalPart a ν i * x i) (u ν)) ∧
        HasSum u 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      obtain ⟨T, hT⟩ := (adelicTestTypes D K).2.1 g
      refine ⟨fun ν => S.traceAt a ν g, ?_, ?_⟩
      · intro ν
        suffices Summable (fun i => S.infinitesimalPart a ν i * S.values g i) from this.hasSum
        apply summable_of_hasFiniteSupport
        apply (ha.finite_at_types ν T).subset
        intro i hi
        obtain ⟨hp, hc⟩ := mul_ne_zero_iff.mp (Function.mem_support.mp hi)
        obtain ⟨he, hi'⟩ := S.infinitesimalPart_ne_zero.mp hp
        exact ⟨hi', he, g, hT, hc⟩
      · rw [← hz g hg]
        exact (ha.absolute T g hT).of_norm.hasSum
    | zero =>
      refine ⟨fun _ => 0, ?_, hasSum_zero⟩
      intro ν
      simp
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, hu'⟩ := hx
      obtain ⟨t, ht, ht'⟩ := hy
      refine ⟨fun ν => u ν + t ν, ?_, by simpa only [add_zero] using hu'.add ht'⟩
      intro ν
      simpa only [Pi.add_apply, mul_add] using (hu ν).add (ht ν)
    | smul z x _ hx =>
      obtain ⟨u, hu, hu'⟩ := hx
      refine ⟨fun ν => z * u ν, ?_, by simpa only [mul_zero] using hu'.mul_left z⟩
      intro ν
      simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm z] using (hu ν).mul_left z
  obtain ⟨u, hu, hu'⟩ := aux _ hf
  exact (tsum_congr fun ν => (hu ν).tsum_eq).trans hu'.tsum_eq

omit [IsAffineHom G.X.hom] in
private theorem row_null {rows : LocalRows F G} (hd : A.DetectedBy K rows)
    {h k : ∀ u : Place F, PlaceGroupPoints F G u → ℂ} {f g : D.Test}
    (hf : Decomposed K V h f) (hf' : f.val ≠ 0) (hg : Decomposed K V k g) (hg' : g.val ≠ 0)
    (ht : RowTransform rows h k) (u : Place F) (hu : u ∈ places V) (hz : A.Null u (h u)) :
    A.Null u (k u) := by
  cases u with
  | inr p => rwa [ht.1 p]
  | inl w =>
    apply (hd V k g hg hg' _ hu).mpr
    intro r hr
    obtain ⟨T, hT, hrow⟩ := ht.2 w
    obtain ⟨z, hz'⟩ := hrow r hr
    rw [hT, hz', (hd V h f hf hf' _ hu).mp hz r hr, mul_zero]

private theorem closure_peaks {rows : LocalRows F G} (hd : A.DetectedBy K rows)
    (hp : S.RowPeaks N rows) : S.AdmitsPeaks N (S.closureTests A) := by
  intro R hR ν hν hB
  obtain ⟨m, hm, h1, hlt, hprod⟩ := hp R hR ν hν hB
  refine ⟨m, ?_, h1, hlt⟩
  let W := S.valueSpan (generators A K ram)
  let L : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun x i => m (S.infinitesimal i) * x i
      map_add' := by intros; ext i; simp [mul_add]
      map_smul' := by intros; ext i; simp [mul_left_comm] }
  have hL : W ≤ W.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, ⟨V, hV, h, hf, u, hu, hz⟩, rfl⟩
    change L (S.values f) ∈ W
    by_cases hf' : f.val = 0
    · rw [show S.values f = 0 from funext (S.values_zero hf'), map_zero]
      exact W.zero_mem
    refine S.span_mono ?_ (hprod V hV h f hf hf')
    rintro g ⟨hg', k, hg, ht⟩
    exact ⟨V, hV, k, hg, u, hu, row_null hd hf hf' hg hg' ht u hu hz⟩
  intro f hf
  obtain ⟨g, _, hg⟩ := hm f (Set.mem_univ f)
  refine ⟨g, ?_, hg⟩
  change S.values g ∈ W
  rw [show S.values g = L (S.values f) from funext fun i =>
    (S.rep i).character_of_integrated_smul (hg i)]
  exact hL hf

omit [IsAffineHom G.X.hom] in
private theorem outside_mem (A : D.Stability) (hV : ram ⊆ V) (hi : S.OutsideInsertion V)
    (f : D.Test) (hf : f ∈ A.nullTests K V) (hf' : f.val ≠ 0)
    (b : LevelHeckeAlgebra ℂ (K.away V).subgroup) :
    ∃ g ∈ S.closureTests A, ∀ i c, (S.rep i).HasSphericalLabel K V c →
      (S.rep i).integrated g = c b • (S.rep i).integrated f := by
  obtain ⟨h, hh, u, hu, hz⟩ := hf
  obtain ⟨g, hg, hact⟩ := hi h f hh hf' b
  refine ⟨g, S.span_mono ?_ hg, hact⟩
  rintro t ⟨W, hW, k, hk, he⟩
  have hu' : u ∈ places W := Finset.disjSum_mono (Finset.Subset.refl _) hW hu
  exact ⟨W, hV.trans hW, k, hk, u, hu', by rwa [he u hu]⟩

end AdelicSpectrum

private theorem total_zero {J : Type*} {u : J → ℂ} (h : ∀ j, u j = 0) :
    ∑' j, u j = 0 := (tsum_congr h).trans tsum_zero

open private Langlands.Stabilization.Spectral.isolate_algHom from
  Langlands.Stabilization.Spectral.AdelicMultiplierSeparationProof

/-- Stability separates by both characters and reassembles at any fixed level. -/
theorem stableParts : StablePartsStatement.{v,w} := by
  intro F _ _ G _ _ _ D K ram I S A N a V hV hu
  have htypes := adelicTestTypes D K
  constructor
  · intro rows hd hp hi ha
    have hz : ∀ f ∈ S.closureTests A, S.trace a f = 0 := by
      intro f hf
      refine S.trace_eq_zero_of_values_mem ha.1 ?_ hf
      rintro g ⟨W, hW, hg⟩
      exact ha.2 W hW g hg
    have hsep := (adelicMultiplierSeparation S N a ha.1 (S.closureTests A)
      (fun f _ => htypes.2.1 f) (fun f _ => htypes.1 f) (S.closure_peaks hd hp) hz).1
    intro ν c f hf
    by_cases hf' : f.val = 0
    · rw [S.trace_part]
      apply total_zero
      intro i
      rw [show (S.rep i).character f = 0 from S.values_zero hf' i, mul_zero]
    obtain ⟨T, ht⟩ := htypes.2.1 f
    refine Langlands.Stabilization.Spectral.isolate_algHom (u := fun d => S.trace (S.part a V ν d) f)
      (S.hasSum_trace_parts ha.1 hV hu T f ht ν).2.1 ?_ c
    intro b
    obtain ⟨g, hg, he⟩ := S.outside_mem A hV hi f hf hf' b
    obtain ⟨U, hU⟩ := htypes.2.1 g
    exact (tsum_congr (S.trace_part_of_hecke he a ν)).symm.trans
      ((S.hasSum_trace_parts ha.1 hV hu U g hU ν).2.2.tsum_eq.trans (hsep g hg ν))
  · intro ha h f hf
    obtain ⟨T, ht⟩ := htypes.2.1 f
    apply total_zero
    intro ν
    rw [← (S.hasSum_trace_parts ha hV hu T f ht ν).2.2.tsum_eq]
    exact total_zero fun c => h ν c f hf

end Langlands.Stabilization.Spectral
