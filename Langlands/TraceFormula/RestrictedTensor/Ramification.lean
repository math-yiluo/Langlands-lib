import Langlands.TraceFormula.RestrictedTensor.LocalTrace
import Langlands.Representation.Hecke.NormalQuotientBalance

/-!
# Finitely many places with more than one fixed line

Work in the setting of `LocalOperator`: an action `π` of a group `A` by isometries on a
complex Hilbert space `E`, a homomorphism `ι` into `A` from a second countable locally
profinite group `Gv` with a Haar measure and continuous orbit maps, an irreducible admissible
representation `ρ` of `Gv` whose occurrences separate operators, and the local operators `Y y`
of smooth finite-rank endomorphisms. Fix a compact open subgroup `K` of `Gv`. Call `φ ⊗ w` (`v ↦ φ v • w`) a `K`-*rank-one* endomorphism if
`w ∈ V^K` and `φ` is right `K`-invariant.

* `exists_halving`: if `dim V^K ≥ 2` and `W ≠ 0` is a finite-dimensional subspace of `E`,
  fixed pointwise by the local operator of the normalized indicator `e_K` of `K` and stable
  under the local operators of all `K`-rank-one endomorphisms, then for some `K`-rank-one
  `a = φ ⊗ w` with `φ w = 1` the image `Y a (W)` of `W` under the local operator of `a` is
  nonzero and `2 · dim Y a (W) ≤ dim W`.
* `two_pow_card_le_finrank`, `finite_of_finiteDimensional`: take such data `ι p`, `ρ p`, `K p`
  at the places `p` of an index type and assume that the actions at distinct places commute,
  `π (ι p g) ∘ π (ι q h) = π (ι q h) ∘ π (ι p g)` for `p ≠ q`. Then the local operators at
  distinct places commute, and iterating the halving shows that a nonzero finite-dimensional
  `W` with these properties at all places of a set `R` where `dim V_q^{K_q} ≥ 2` satisfies
  `2^|F| ≤ dim W` for finite `F ⊆ R`; so `R` is finite.
* `exists_eigenspace`: a nonzero compact symmetric operator has a nonzero eigenvalue whose
  eigenspace is nonzero and finite-dimensional.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.RestrictedTensor

universe uA uG uE uV uI

theorem smulRight_mul_smulRight {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (φ₁ φ₂ : Module.Dual ℂ V) (w₁ w₂ : V) :
    φ₁.smulRight w₁ * φ₂.smulRight w₂ = φ₁ w₂ • φ₂.smulRight w₁ := by
  ext v
  simp only [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul,
    LinearMap.smul_apply, smul_smul, mul_comm]

section Halving

variable {A : Type uA} [Group A]
variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [SecondCountableTopology Gv] [T2Space Gv]
  [LocallyCompactSpace Gv] [TotallyDisconnectedSpace Gv] (μ : Measure Gv) [μ.IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : Gv →* A)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gv V}
variable (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ x, Continuous fun y => π (ι y) x)
variable (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (hsep : OccurrencesSeparate π ι ρ)
variable (K : OpenSubgroup Gv) (hK : IsCompact (K : Set Gv))

/-- `φ ⊗ w` with `w` fixed by `K` and `φ` right `K`-invariant. -/
def IsRankOneAt (ρ : Representation ℂ Gv V) (K : OpenSubgroup Gv) (φ : Module.Dual ℂ V)
    (w : V) : Prop :=
  w ∈ fixedVectors ρ K.toSubgroup ∧ ∀ k ∈ K, φ ∘ₗ ρ k = φ

omit [SecondCountableTopology Gv] [T2Space Gv] [LocallyCompactSpace Gv]
  [TotallyDisconnectedSpace Gv] in
include hirr hK in
theorem IsRankOneAt.isHecke {φ : Module.Dual ℂ V} {w : V} (h : IsRankOneAt ρ K φ w) :
    IsHeckeOperator μ ρ hρ.1 (φ.smulRight w) :=
  isHeckeOperator_of_isSmoothFiniteRank μ hρ hirr (isSmoothFiniteRank_smulRight K hK h.1 φ h.2)

include hirr hsep in
/-- **Halving.** Let `dim V^K ≥ 2` and let `W` be a nonzero finite-dimensional subspace of `E`
fixed pointwise by the local operator of the normalized indicator of `K` and stable under the
local operators of the `K`-rank-one endomorphisms. Then there is a `K`-rank-one `φ ⊗ w` with
`φ w = 1` such that the image of `W` under its local operator `Y (φ ⊗ w)` is nonzero and has at
most half the dimension of `W`. The bound concerns the image `Y (φ ⊗ w) (W)` of `W`, not the
range of `Y (φ ⊗ w)` on `E`. -/
theorem exists_halving (W : Submodule ℂ E) [FiniteDimensional ℂ W] (hW0 : W ≠ ⊥)
    (hWfix : ∀ x ∈ W, localOperator μ π ι hπnorm hcont hρ.1
      (Hecke.heckeAction μ ρ hρ.1 (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)) x = x)
    (hWinv : ∀ φ w, IsRankOneAt ρ K φ w → ∀ x ∈ W,
      localOperator μ π ι hπnorm hcont hρ.1 (φ.smulRight w) x ∈ W)
    (hdim : 2 ≤ Module.finrank ℂ (fixedVectors ρ K.toSubgroup)) :
    ∃ (φ : Module.Dual ℂ V) (w : V), IsRankOneAt ρ K φ w ∧ φ w = 1 ∧
      W.map (localOperator μ π ι hπnorm hcont hρ.1 (φ.smulRight w)).toLinearMap ≠ ⊥ ∧
      2 * Module.finrank ℂ
          (W.map (localOperator μ π ι hπnorm hcont hρ.1 (φ.smulRight w)).toLinearMap) ≤
        Module.finrank ℂ W := by
  classical
  let Y := localOperator μ π ι hπnorm hcont hρ.1
  let M := fixedVectors ρ K.toSubgroup
  have : FiniteDimensional ℂ M := hρ.2 K
  have _ := nonarchimedeanGroup_of_locallyProfinite (Gv := Gv)
  let n := Module.finrank ℂ M
  have hn : 2 ≤ n := hdim
  let b := Module.finBasis ℂ M
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let pr : V →ₗ[ℂ] M := Hecke.fixedProjection μ ρ hρ.1 K hK
  have hpr (m : M) : pr m = m := Hecke.fixedProjection_fixed μ ρ hρ.1 K hK m
  have hprinv : ∀ k ∈ K, pr ∘ₗ ρ k = pr := by
    intro k hk
    ext v
    exact Hecke.Homomorphism.heckeAction_normalizedIndicator_translate μ ρ hρ.1 K hK hk v
  let u : V := b i₀
  let u' : V := b i₁
  let ψ : Module.Dual ℂ V := (b.coord i₀) ∘ₗ pr
  let ψ' : Module.Dual ℂ V := (b.coord i₁) ∘ₗ pr
  have hu : u ∈ M := (b i₀).property
  have hu' : u' ∈ M := (b i₁).property
  have hinvψ (χ : Module.Dual ℂ M) : ∀ k ∈ K, (χ ∘ₗ pr) ∘ₗ ρ k = χ ∘ₗ pr := by
    intro k hk
    rw [LinearMap.comp_assoc, hprinv k hk]
  have hψu : ψ u = 1 := by
    change b.coord i₀ (pr (b i₀)) = 1
    rw [hpr, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hψu' : ψ u' = 0 := by
    change b.coord i₀ (pr (b i₁)) = 0
    rw [hpr, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hi]
  have hψ'u : ψ' u = 0 := by
    change b.coord i₁ (pr (b i₀)) = 0
    rw [hpr, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (Ne.symm hi)]
  have hψ'u' : ψ' u' = 1 := by
    change b.coord i₁ (pr (b i₁)) = 1
    rw [hpr, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hR (χ : Module.Dual ℂ M) {w : V} (hw : w ∈ M) : IsRankOneAt ρ K (χ ∘ₗ pr) w :=
    ⟨hw, hinvψ χ⟩
  let a := ψ.smulRight u
  let bb := ψ'.smulRight u'
  let t := ψ.smulRight u'
  let s := ψ'.smulRight u
  have ha : IsRankOneAt ρ K ψ u := hR _ hu
  have hb : IsRankOneAt ρ K ψ' u' := hR _ hu'
  have ht : IsRankOneAt ρ K ψ u' := hR _ hu'
  have hs : IsRankOneAt ρ K ψ' u := hR _ hu
  have H := fun {φ w} (h : IsRankOneAt ρ K φ w) => h.isHecke μ hρ hirr K hK
  -- relations
  have hab : Y a ∘L Y bb = 0 := by
    rw [← localOperator_mul μ π ι hπnorm hcont hρ.1 hsep (H ha) (H hb), smulRight_mul_smulRight,
      hψu', zero_smul]
    exact hsep _ _ fun J hJ v => by
      rw [localOperator_occurrence μ π ι hπnorm hcont hρ.1 ⟨0, map_zero _⟩ hJ]
      simp
  have hbt : Y bb ∘L Y t = Y t := by
    rw [← localOperator_mul μ π ι hπnorm hcont hρ.1 hsep (H hb) (H ht), smulRight_mul_smulRight,
      hψ'u', one_smul]
  have hst : Y s ∘L Y t = Y a := by
    rw [← localOperator_mul μ π ι hπnorm hcont hρ.1 hsep (H hs) (H ht), smulRight_mul_smulRight,
      hψ'u', one_smul]
  have haa : Y a ∘L Y a = Y a := by
    rw [← localOperator_mul μ π ι hπnorm hcont hρ.1 hsep (H ha) (H ha), smulRight_mul_smulRight,
      hψu, one_smul]
  have hbb : Y bb ∘L Y bb = Y bb := by
    rw [← localOperator_mul μ π ι hπnorm hcont hρ.1 hsep (H hb) (H hb), smulRight_mul_smulRight,
      hψ'u', one_smul]
  let Wa := W.map (Y a).toLinearMap
  let Wb := W.map (Y bb).toLinearMap
  refine ⟨ψ, u, ha, hψu, ?_, ?_⟩
  · -- the image of `a` is nonzero
    intro hzero
    have hA : ∀ x ∈ W, Y a x = 0 := fun x hx => by
      have : Y a x ∈ Wa := ⟨x, hx, rfl⟩
      rw [show Wa = ⊥ from hzero] at this
      exact (Submodule.mem_bot ℂ).mp this
    -- every `K`-rank-one operator vanishes on `W`
    have hall : ∀ φ w, IsRankOneAt ρ K φ w → ∀ x ∈ W, Y (φ.smulRight w) x = 0 := by
      intro φ w hφw x hx
      have hfac : φ.smulRight w = ψ.smulRight w * (a * φ.smulRight u) := by
        rw [smulRight_mul_smulRight, hψu, one_smul, smulRight_mul_smulRight, hψu, one_smul]
      have hφu : IsRankOneAt ρ K φ u := ⟨hu, hφw.2⟩
      have hψw : IsRankOneAt ρ K ψ w := ⟨hφw.1, ha.2⟩
      have hmul1 := isHeckeOperator_mul μ ρ hρ.1 (H ha) (H hφu)
      rw [hfac]
      show localOperator μ π ι hπnorm hcont hρ.1
        (ψ.smulRight w * (ψ.smulRight u * φ.smulRight u)) x = 0
      rw [localOperator_mul μ π ι hπnorm hcont hρ.1 hsep (H hψw) hmul1,
        localOperator_mul μ π ι hπnorm hcont hρ.1 hsep (H ha) (H hφu)]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hA _ (hWinv φ u hφu x hx), map_zero]
    -- hence the normalized indicator vanishes on `W`
    have hdecomp : Hecke.heckeAction μ ρ hρ.1 (Hecke.HeckeAlgebra.normalizedIndicator μ K hK) =
        ∑ i, ((b.coord i) ∘ₗ pr).smulRight (b i : V) := by
      ext v
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, Module.Basis.coord_apply]
      have h2 := congrArg Subtype.val (b.sum_repr (pr v))
      rw [Submodule.coe_sum] at h2
      simp only [Submodule.coe_smul] at h2
      rw [h2]
      rfl
    have hHi : ∀ i, IsHeckeOperator μ ρ hρ.1 (((b.coord i) ∘ₗ pr).smulRight (b i : V)) :=
      fun i => H (hR _ (b i).property)
    apply hW0
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    rw [← hWfix x hx, hdecomp, localOperator_sum μ π ι hπnorm hcont hρ.1 hsep _ hHi,
      sum_apply]
    exact Finset.sum_eq_zero fun i _ => hall _ _ (hR _ (b i).property) x hx
  · have hWa : Wa ≤ W := by
      rintro _ ⟨x, hx, rfl⟩
      exact hWinv ψ u ha x hx
    have hWb : Wb ≤ W := by
      rintro _ ⟨x, hx, rfl⟩
      exact hWinv ψ' u' hb x hx
    have hfixa : ∀ x ∈ Wa, Y a x = x := by
      rintro _ ⟨x, hx, rfl⟩
      exact congrArg (fun T : E →L[ℂ] E => T x) haa
    have hinf : Wa ⊓ Wb = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      obtain ⟨x₂, hx₂, hx₂e⟩ := hx.2
      have h1 : Y a x = x := hfixa x hx.1
      have h2 : Y a x = 0 := by
        rw [← hx₂e]
        exact congrArg (fun T : E →L[ℂ] E => T x₂) hab
      rw [← h1, h2]
    let f : Wa →ₗ[ℂ] Wb :=
      { toFun := fun x => ⟨Y t (x : E), ⟨Y t (x : E), hWinv ψ u' ht (x : E) (hWa x.2),
          congrArg (fun T : E →L[ℂ] E => T (x : E)) hbt⟩⟩
        map_add' := fun x y => Subtype.ext (map_add (Y t) (x : E) (y : E))
        map_smul' := fun c x => Subtype.ext (map_smul (Y t) c (x : E)) }
    have hfinj : Function.Injective f := by
      intro x y hxy
      have h := congrArg (fun z : Wb => Y s (z : E)) hxy
      have hx := congrArg (fun T : E →L[ℂ] E => T (x : E)) hst
      have hy := congrArg (fun T : E →L[ℂ] E => T (y : E)) hst
      simp only [ContinuousLinearMap.comp_apply] at hx hy
      apply Subtype.ext
      rw [← hfixa (x : E) x.2, ← hfixa (y : E) y.2, ← hx, ← hy]
      exact h
    have hle : Module.finrank ℂ Wa ≤ Module.finrank ℂ Wb :=
      LinearMap.finrank_le_finrank_of_injective hfinj
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Wa Wb
    rw [hinf, finrank_bot, add_zero] at hsum
    have hsup : Module.finrank ℂ ↥(Wa ⊔ Wb) ≤ Module.finrank ℂ W :=
      Submodule.finrank_mono (sup_le hWa hWb)
    change 2 * Module.finrank ℂ Wa ≤ Module.finrank ℂ W
    omega

end Halving

section Places

variable {A : Type uA} [Group A]
variable {Pl : Type uI}
variable {Gv : Pl → Type uG} [∀ p, Group (Gv p)] [∀ p, TopologicalSpace (Gv p)]
  [∀ p, IsTopologicalGroup (Gv p)] [∀ p, MeasurableSpace (Gv p)] [∀ p, BorelSpace (Gv p)]
  [∀ p, SecondCountableTopology (Gv p)] [∀ p, T2Space (Gv p)] [∀ p, LocallyCompactSpace (Gv p)]
  [∀ p, TotallyDisconnectedSpace (Gv p)] (μ : ∀ p, Measure (Gv p)) [∀ p, (μ p).IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : ∀ p, Gv p →* A)
variable {V : Pl → Type uV} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  {ρ : ∀ p, Representation ℂ (Gv p) (V p)}
variable (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ p x, Continuous fun y => π (ι p y) x)
variable (hρ : ∀ p, IsAdmissible (ρ p)) (hirr : ∀ p, (ρ p).IsIrreducible)
variable (hsep : ∀ p, OccurrencesSeparate π (ι p) (ρ p))
variable (hcomm : ∀ p q, p ≠ q → ∀ g h, π (ι p g) ∘L π (ι q h) = π (ι q h) ∘L π (ι p g))
variable (K : ∀ p, OpenSubgroup (Gv p)) (hK : ∀ p, IsCompact (K p : Set (Gv p)))

/-- A subspace fixed by the local operator of the normalized indicator of `K q` and stable
under the local operators of the `K q`-rank-one endomorphisms at `q`. -/
def IsRankOneStable (q : Pl) (W : Submodule ℂ E) : Prop :=
  (∀ x ∈ W, localOperator (μ q) π (ι q) hπnorm (hcont q) (hρ q).1
      (Hecke.heckeAction (μ q) (ρ q) (hρ q).1
        (Hecke.HeckeAlgebra.normalizedIndicator (μ q) (K q) (hK q))) x = x) ∧
    ∀ φ w, IsRankOneAt (ρ q) (K q) φ w → ∀ x ∈ W,
      localOperator (μ q) π (ι q) hπnorm (hcont q) (hρ q).1 (φ.smulRight w) x ∈ W

omit [∀ p, T2Space (Gv p)] [∀ p, LocallyCompactSpace (Gv p)]
  [∀ p, TotallyDisconnectedSpace (Gv p)] in
include hirr hsep hcomm in
/-- Assume that the actions at distinct places commute. The image of a subspace stable at `q'`
under a `K q`-rank-one local operator at a place `q ≠ q'` is stable at `q'`. -/
theorem IsRankOneStable.map {q q' : Pl} (hqq' : q ≠ q') {W : Submodule ℂ E}
    (hW : IsRankOneStable μ π ι hπnorm hcont hρ K hK q' W) {φ : Module.Dual ℂ (V q)} {w : V q}
    (hφw : IsRankOneAt (ρ q) (K q) φ w) :
    IsRankOneStable μ π ι hπnorm hcont hρ K hK q'
      (W.map (localOperator (μ q) π (ι q) hπnorm (hcont q) (hρ q).1 (φ.smulRight w)).toLinearMap) := by
  have hcomm' : ∀ {z : Module.End ℂ (V q')}, IsHeckeOperator (μ q') (ρ q') (hρ q').1 z →
      localOperator (μ q') π (ι q') hπnorm (hcont q') (hρ q').1 z ∘L
          localOperator (μ q) π (ι q) hπnorm (hcont q) (hρ q).1 (φ.smulRight w) =
        localOperator (μ q) π (ι q) hπnorm (hcont q) (hρ q).1 (φ.smulRight w) ∘L
          localOperator (μ q') π (ι q') hπnorm (hcont q') (hρ q').1 z := fun hz =>
    localOperator_commute_of_ne μ π ι hπnorm hcont (fun p => (hρ p).1) hsep hcomm
      (Ne.symm hqq') hz (hφw.isHecke (μ q) (hρ q) (hirr q) (K q) (hK q))
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := congrArg (fun T : E →L[ℂ] E => T x)
      (hcomm' (isHeckeOperator_integratedAction (μ q') (ρ q') (hρ q').1
        (Hecke.HeckeAlgebra.toTestFunction (μ q')
          (Hecke.HeckeAlgebra.normalizedIndicator (μ q') (K q') (hK q')))))
    simp only [ContinuousLinearMap.comp_apply] at h
    change localOperator (μ q') π (ι q') hπnorm (hcont q') (hρ q').1
      (Hecke.integratedAction (μ q') (ρ q') (hρ q').1 (Hecke.HeckeAlgebra.toTestFunction (μ q')
          (Hecke.HeckeAlgebra.normalizedIndicator (μ q') (K q') (hK q'))))
      (localOperator (μ q) π (ι q) hπnorm (hcont q) (hρ q).1 (φ.smulRight w) x) = _
    rw [h]
    exact congrArg _ (hW.1 x hx)
  · rintro φ' w' hφ'w' _ ⟨x, hx, rfl⟩
    have h := congrArg (fun T : E →L[ℂ] E => T x)
      (hcomm' (hφ'w'.isHecke (μ q') (hρ q') (hirr q') (K q') (hK q')))
    simp only [ContinuousLinearMap.comp_apply] at h
    change localOperator (μ q') π (ι q') hπnorm (hcont q') (hρ q').1 (φ'.smulRight w')
      (localOperator (μ q) π (ι q) hπnorm (hcont q) (hρ q).1 (φ.smulRight w) x) ∈ _
    rw [h]
    exact ⟨_, hW.2 φ' w' hφ'w' x hx, rfl⟩

include hirr hsep hcomm in
/-- **Doubling.** Assume that the actions at distinct places commute. A nonzero
finite-dimensional subspace that is stable at every place of a finite set `F`, at each place
`q` of which `dim V_q^{K_q} ≥ 2`, has dimension at least `2^|F|`. -/
theorem two_pow_card_le_finrank [DecidableEq Pl] (F : Finset Pl)
    (hdim : ∀ q ∈ F, 2 ≤ Module.finrank ℂ (fixedVectors (ρ q) (K q).toSubgroup)) :
    ∀ (W : Submodule ℂ E) [FiniteDimensional ℂ W], W ≠ ⊥ →
      (∀ q ∈ F, IsRankOneStable μ π ι hπnorm hcont hρ K hK q W) →
      2 ^ F.card ≤ Module.finrank ℂ W := by
  induction F using Finset.induction_on with
  | empty =>
    intro W _ hW0 _
    simpa using Submodule.one_le_finrank_iff.mpr hW0
  | insert q F hq ih =>
    intro W _ hW0 hWst
    obtain ⟨φ, w, hφw, -, hne, hle⟩ := exists_halving (μ q) π (ι q) hπnorm (hcont q) (hρ q)
      (hirr q) (hsep q) (K q) (hK q) W hW0 (hWst q (Finset.mem_insert_self q F)).1
      (hWst q (Finset.mem_insert_self q F)).2 (hdim q (Finset.mem_insert_self q F))
    have h' := ih (fun q' hq' => hdim q' (Finset.mem_insert_of_mem hq'))
      (W.map (localOperator (μ q) π (ι q) hπnorm (hcont q) (hρ q).1 (φ.smulRight w)).toLinearMap)
      hne fun q' hq' => (hWst q' (Finset.mem_insert_of_mem hq')).map μ π ι hπnorm hcont hρ hirr
        hsep hcomm K hK (by rintro rfl; exact hq hq') hφw
    rw [Finset.card_insert_of_notMem hq, pow_succ]
    omega

include hirr hsep hcomm in
/-- **Finiteness.** Assume that the actions at distinct places commute and let `W` be a nonzero
finite-dimensional subspace. A set of places `q` at each of which `dim V_q^{K_q} ≥ 2` and `W` is
stable is finite. -/
theorem finite_of_finiteDimensional (W : Submodule ℂ E) [FiniteDimensional ℂ W] (hW0 : W ≠ ⊥)
    (R : Set Pl) (hR : ∀ q ∈ R, 2 ≤ Module.finrank ℂ (fixedVectors (ρ q) (K q).toSubgroup) ∧
      IsRankOneStable μ π ι hπnorm hcont hρ K hK q W) :
    R.Finite := by
  classical
  by_contra hinf
  obtain ⟨F, hFR, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℂ W)
  have h := two_pow_card_le_finrank μ π ι hπnorm hcont hρ hirr hsep hcomm K hK F
    (fun q hq => (hR q (hFR hq)).1) W hW0 fun q hq => (hR q (hFR hq)).2
  rw [hcard] at h
  exact absurd h (not_le.mpr (Nat.lt_two_pow_self))

end Places

section Eigenspace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A nonzero compact symmetric operator has a nonzero eigenvalue whose eigenspace is
nonzero and finite-dimensional. -/
theorem exists_eigenspace (T : E →L[ℂ] E) (hT : IsCompactOperator T) (hs : T.IsSymmetric)
    (h0 : T ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ Module.End.eigenspace T.toLinearMap c ≠ ⊥ ∧
      FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap c) := by
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℂ, Module.End.HasEigenvalue T.toLinearMap c ∧ c ≠ 0 := by
    by_contra! h
    exact h0 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hT hs).mp h)
  exact ⟨c, hc0, hc, ContinuousLinearMap.finite_dimensional_eigenspace hT c hc0⟩

end Eigenspace

end Langlands.TraceFormula.RestrictedTensor
