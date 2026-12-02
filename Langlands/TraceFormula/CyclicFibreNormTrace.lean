import Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof
import Langlands.Automorphic.Unramified.NormTrivialDeterminantTwistTrace
import Langlands.Automorphic.Unramified.SatakeWeakBaseChangeComparison
import Langlands.BaseChange.SatakeCharacter
import Langlands.Global.AdelicFunctoriality.GaloisPlaceCount

/-!
# Equal local traces on norm determinants in a cyclic base change fibre

If two cuspidal presentations over `K` have spherical spectra whose residue-degree powers agree
at almost all places for a cyclic Galois extension `L/K`, then their cusps differ by a
determinant twist by a Hecke character trivial on the norms from `L`
(`Langlands.Automorphic.Unramified.cyclicCuspidalFiber`), and hence their local components have
the same character on test functions supported on elements whose determinant is a norm from
`K_v ⊗_K L` (`distribution_eq_of_normTrivialDeterminantTwist`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Automorphic
open Langlands.Automorphic.Unramified Langlands.HarmonicAnalysis Langlands.BaseChange
open MeasureTheory
open scoped TensorProduct NumberField

universe u uV uW

local instance fibreNormTraceRationalGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance fibreNormTraceContinuousGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance fibreNormTraceSmoothGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance fibreNormTraceFormsGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance fibreNormTraceLocalGroup {F : Type u} [Field F] [NumberField F] {n : ℕ}
    {v : FinitePlace F} (A : LocalRealization F n v) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- **Equal local traces on norm determinants in a cyclic fibre.** Let `L/K` be a cyclic Galois
extension of number fields, `D` and `P` spectral presentations of cuspidal realizations `S` and
`T` of `GL_{r+1}` over `K` whose spectral systems have the same residue-degree powers for `L` at
almost all places. Then at every finite place `v` where both local components are irreducible
and admissible, their characters agree, for every Haar measure, on every test function whose
support consists of elements with determinant a norm from `K_v ⊗_K L`. -/
def CyclicFibreNormTraceStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] [CompactSpace (AdeleQuotient K)]
    (r : ℕ) (S T : CuspidalOperatorRealization K r)
    (D : CuspidalSpectralPresentation.{u, uV} S) (P : CuspidalSpectralPresentation.{u, uW} T),
    Unramified.SpectralSystem.SameResidueDegreePowers L D.spectralSystem P.spectralSystem →
    ∀ (v : FinitePlace K), (D.localComponent v).IsIrreducible →
      (P.localComponent v).IsIrreducible →
      ∀ (hπ : (D.localComponent v).IsAdmissible) (hτ : (P.localComponent v).IsAdmissible),
      letI : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
      haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
        (CompletionPadic.topologicalData v).localField
      haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (v.adicCompletion K) (r + 1)
      letI : MeasurableSpace (FiniteLocalGL K (r + 1) v) := borel _
      haveI : BorelSpace (FiniteLocalGL K (r + 1) v) := ⟨rfl⟩
      ∀ (μ : Measure (FiniteLocalGL K (r + 1) v)) [μ.IsHaarMeasure]
        (f : SchwartzBruhat (FiniteLocalGL K (r + 1) v)),
        (∀ g, f g ≠ 0 → GeneralLinear.determinant g ∈
          (Units.map (Algebra.norm (v.adicCompletion K) : (v.adicCompletion K ⊗[K] L) →* _)).range) →
        Character.distribution μ (D.localComponent v).representation hπ f =
          Character.distribution μ (P.localComponent v).representation hτ f

/-- The fibre theorem gives a norm-trivial determinant twist from the class of `S` to that of
`T`; the local traces on norm determinants agree by
`distribution_eq_of_normTrivialDeterminantTwist`. -/
theorem cyclicFibreNormTrace : CyclicFibreNormTraceStatement.{u, uV, uW} := by
  intro K L _ _ _ _ _ _ _ _ r S T D P hsame v hD hP hπ hτ μ _ f hf
  obtain ⟨χ, hχ, htw⟩ := cyclicCuspidalFiber.{u, u, uV, uW} K L r S.isoClass T.isoClass
    D.spectralSystem P.spectralSystem ⟨S, D, rfl, rfl⟩ ⟨T, P, rfl, rfl⟩ hsame
  exact distribution_eq_of_normTrivialDeterminantTwist D P χ hχ htw v hD hP hπ hτ μ f hf

section Satake

open Langlands.Unramified Langlands.Correspondence

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [CompactSpace (AdeleQuotient K)] {r : ℕ} {S T : CuspidalOperatorRealization K r}

/-- **Equal base-changed Satake characters give equal residue-degree powers.** Let `s` be a
finite set of finite places of `K` and, for every `p ∉ s` and every place `q` of `L` above `p`
(of ramification index one), `b p q` an unramified base change homomorphism of degree the
residue degree of `q` from the spherical Hecke algebra of `GL_{r+1}(L_q)` to that of
`GL_{r+1}(K_p)`. If characters `χD p`, `χP p` of the spherical Hecke algebra at `p` are the
Satake characters of the spectra of `D` and `P` at almost all `p ∉ s` and
`χD p ∘ b p q = χP p ∘ b p q` for all `p ∉ s` and `q | p`, then the spectral systems of `D` and
`P` have the same residue-degree powers for `L`. -/
theorem sameResidueDegreePowers_of_comp_eq (s : Finset (FinitePlace K))
    (D : CuspidalSpectralPresentation.{u, uV} S) (P : CuspidalSpectralPresentation.{u, uW} T)
    (b : ∀ (p : {p : FinitePlace K // p ∉ s}) (q : FinitePlacesAbove L p.1),
      SphericalHeckeAlgebra (FiniteExtension.towerPadicField p.1 q.1) r →ₐ[ℂ]
        SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r)
    (hb : ∀ (p : {p : FinitePlace K // p ∉ s}) (q : FinitePlacesAbove L p.1),
      q.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
        IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1)
          (FiniteExtension.towerPadicField p.1 q.1) (q.1.asIdeal.inertiaDeg (𝓞 K)) r (b p q))
    (χD χP : ∀ p : {p : FinitePlace K // p ∉ s},
      SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ)
    (hχD : ∀ᶠ p : FinitePlace K in Filter.cofinite,
      ∃ (hp : p ∉ s) (hs : p ∉ D.spectralSystem.exceptional),
        IsSatakeCharacter (CompletionPadic.padicField p) r
          (D.spectralSystem.eigenvalues p hs) (χD ⟨p, hp⟩))
    (hχP : ∀ᶠ p : FinitePlace K in Filter.cofinite,
      ∃ (hp : p ∉ s) (hs : p ∉ P.spectralSystem.exceptional),
        IsSatakeCharacter (CompletionPadic.padicField p) r
          (P.spectralSystem.eigenvalues p hs) (χP ⟨p, hp⟩))
    (heq : ∀ (p : {p : FinitePlace K // p ∉ s}) (q : FinitePlacesAbove L p.1),
      (χD p).comp (b p q) = (χP p).comp (b p q)) :
    Unramified.SpectralSystem.SameResidueDegreePowers L D.spectralSystem P.spectralSystem := by
  filter_upwards [hχD, hχP] with p hpD hpP
  obtain ⟨hs, hD, hSD⟩ := hpD
  obtain ⟨_, hP, hSP⟩ := hpP
  refine ⟨hD, hP, fun w => ⟨(hb ⟨p, hs⟩ w).1, ?_⟩⟩
  obtain ⟨χ', hχ'⟩ := (satakeCharacter _ (FiniteExtension.towerPadicField p w.1) r).1
    ((P.spectralSystem.eigenvalues p hP).power (w.1.asIdeal.inertiaDeg (𝓞 K)))
  have h1 : (χP ⟨p, hs⟩).comp (b ⟨p, hs⟩ w) = χ' :=
    (hb ⟨p, hs⟩ w).2 _ _ _ hSP hχ'
  have h2 : (χD ⟨p, hs⟩).comp (b ⟨p, hs⟩ w) = χ' := (heq ⟨p, hs⟩ w).trans h1
  exact ((IsUnramifiedBaseChangeHom.comp_satake_eq_iff (hb ⟨p, hs⟩ w).2 hSD hχ').mp h2).symm

end Satake

section UnitNorms

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **Units are norms at an unramified place.** If every place of `L` above the finite place
`v` of `K` has ramification index one, every unit of `K_v` of valuation one is the norm of a
unit of `K_v ⊗_K L`. -/
theorem mem_range_tensorNorm_of_unramified (v : FinitePlace K)
    (he : ∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (u : (v.adicCompletion K)ˣ) (hu : Valued.v (u : v.adicCompletion K) = 1) :
    u ∈ (Units.map (Algebra.norm (v.adicCompletion K) :
      (v.adicCompletion K ⊗[K] L) →* v.adicCompletion K)).range := by
  classical
  obtain ⟨q₀⟩ := nonempty_finitePlacesAbove (L := L) v
  have := q₀.2
  obtain ⟨c, -, hc⟩ := FiniteExtension.exists_localNorm_eq_of_ramificationIdx_eq_one v q₀.1 (he q₀)
    u hu
  let e : (v.adicCompletion K ⊗[K] L) ≃ₐ[v.adicCompletion K]
      ((q : FinitePlacesAbove L v) → q.1.adicCompletion L) :=
    AlgEquiv.ofBijective (finiteTensorMap (L := L) v) ((completedTensorComparison K L).1 v)
  let y : (q : FinitePlacesAbove L v) → (q.1.adicCompletion L)ˣ := Pi.mulSingle q₀ c
  let a : (v.adicCompletion K ⊗[K] L)ˣ :=
    Units.map e.symm.toMonoidHom (MulEquiv.piUnits.symm y)
  refine ⟨a, ?_⟩
  apply Units.ext
  change Algebra.norm (v.adicCompletion K) (e.symm (fun q => ((y q : (q.1.adicCompletion L)ˣ) :
    q.1.adicCompletion L))) = u
  rw [← Algebra.norm_eq_of_algEquiv e, AlgEquiv.apply_symm_apply, norm_pi,
    Finset.prod_eq_single_of_mem q₀ (Finset.mem_univ _)]
  · simp only [y, Pi.mulSingle_eq_same]
    exact hc
  · intro q _ hq
    simp only [y, Pi.mulSingle_eq_of_ne hq, Units.val_one, map_one]

private theorem det_mem_integers {n : ℕ} (v : FinitePlace K)
    (A : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (hA : ∀ i j, A i j ∈ v.adicCompletionIntegers K) :
    A.det ∈ v.adicCompletionIntegers K := by
  let O := (v.adicCompletionIntegers K).toSubring
  let A' : Matrix (Fin n) (Fin n) O := fun i j => ⟨A i j, hA i j⟩
  have hA' : O.subtype.mapMatrix A' = A := rfl
  have h : A.det ∈ O := by
    rw [← hA', ← RingHom.map_det]
    exact A'.det.property
  exact h

/-- At a place above which `L/K` is unramified, the determinant of every element of the
integral subgroup `GL_n(O_v)` is a norm from `(K_v ⊗_K L)ˣ`. -/
theorem det_mem_range_tensorNorm_of_unramified (v : FinitePlace K)
    (he : ∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) {n : ℕ}
    (g : FiniteLocalGL K n v) (hg : g ∈ FiniteAdelicGL.localIntegral K n v) :
    GeneralLinear.determinant g ∈ (Units.map (Algebra.norm (v.adicCompletion K) :
      (v.adicCompletion K ⊗[K] L) →* v.adicCompletion K)).range := by
  apply mem_range_tensorNorm_of_unramified v he
  have h1 : ((Matrix.GeneralLinearGroup.det g : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈
      v.adicCompletionIntegers K := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact det_mem_integers v _ hg.1
  have h2 : (((Matrix.GeneralLinearGroup.det g)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈
      v.adicCompletionIntegers K := by
    rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply]
    exact det_mem_integers v _ hg.2
  rw [mem_adicCompletionIntegers] at h1 h2
  change Valued.v ((Matrix.GeneralLinearGroup.det g : (v.adicCompletion K)ˣ) :
    v.adicCompletion K) = 1
  set x := ((Matrix.GeneralLinearGroup.det g : (v.adicCompletion K)ˣ) : v.adicCompletion K)
  have hx : x ≠ 0 := Units.ne_zero _
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h2
  have hpos : 0 < Valued.v x := by
    rw [pos_iff_ne_zero, ne_eq, map_eq_zero]
    exact hx
  exact le_antisymm h1 (by
    by_contra hlt
    push Not at hlt
    have := one_lt_inv_iff₀.mpr ⟨hpos, hlt⟩
    exact absurd h2 (not_le.mpr this))

/-- **Units are norms at a place with bijective completed embeddings.** If some place `q₀` of
`L` above the finite place `v` has bijective completed embedding `K_v → L_{q₀}`, every unit of
`K_v` is the norm of a unit of `K_v ⊗_K L`. -/
theorem mem_range_tensorNorm_of_bijective (v : FinitePlace K) (q₀ : FinitePlacesAbove L v)
    (hq₀ : Function.Bijective (FiniteExtension.completionMap v q₀.1))
    (u : (v.adicCompletion K)ˣ) :
    u ∈ (Units.map (Algebra.norm (v.adicCompletion K) :
      (v.adicCompletion K ⊗[K] L) →* v.adicCompletion K)).range := by
  classical
  have := q₀.2
  let c : (q₀.1.adicCompletion L)ˣ := Units.map (FiniteExtension.completionMap v q₀.1).toMonoidHom u
  have hc : FiniteExtension.localNorm v q₀.1 (c : q₀.1.adicCompletion L) = u := by
    have h1 : Module.finrank (v.adicCompletion K) (q₀.1.adicCompletion L) = 1 :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr hq₀
    change FiniteExtension.localNorm v q₀.1 (FiniteExtension.completionMap v q₀.1 u) = u
    rw [FiniteExtension.localNorm_algebraMap, h1, pow_one]
  let e : (v.adicCompletion K ⊗[K] L) ≃ₐ[v.adicCompletion K]
      ((q : FinitePlacesAbove L v) → q.1.adicCompletion L) :=
    AlgEquiv.ofBijective (finiteTensorMap (L := L) v) ((completedTensorComparison K L).1 v)
  let y : (q : FinitePlacesAbove L v) → (q.1.adicCompletion L)ˣ := Pi.mulSingle q₀ c
  let a : (v.adicCompletion K ⊗[K] L)ˣ :=
    Units.map e.symm.toMonoidHom (MulEquiv.piUnits.symm y)
  refine ⟨a, ?_⟩
  apply Units.ext
  change Algebra.norm (v.adicCompletion K) (e.symm (fun q => ((y q : (q.1.adicCompletion L)ˣ) :
    q.1.adicCompletion L))) = u
  rw [← Algebra.norm_eq_of_algEquiv e, AlgEquiv.apply_symm_apply, norm_pi,
    Finset.prod_eq_single_of_mem q₀ (Finset.mem_univ _)]
  · simp only [y, Pi.mulSingle_eq_same]
    exact hc
  · intro q _ hq
    simp only [y, Pi.mulSingle_eq_of_ne hq, Units.val_one, map_one]

end UnitNorms

end Langlands.TraceFormula
