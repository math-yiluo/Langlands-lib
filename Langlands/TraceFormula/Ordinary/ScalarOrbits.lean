import Langlands.TraceFormula.Ordinary.ProperOrbitLists
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicRelativeTruncationSplitOrbit
import Langlands.Global.AdelicLeviConstantTermPairing

/-! # Common exponent lists from scalar split orbits -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "H" => AdelicGroupPoints F G
local notation "Idx" => Langlands.Global.StandardIndex F G fam.i fam.ν

/-- All scalar restrictions of the `Q`-constant terms, allowing arbitrary
base points, lie in a single finite-dimensional space on the split component of `R`. -/
def FiniteScalarOrbits (Q R : Idx) (A : Set (H → ℂ)) : Prop :=
  ∃ W : Submodule ℂ (fam.positiveSplitComponent R → ℂ), FiniteDimensional ℂ W ∧
    ∀ φ ∈ A, ∀ g : H, (fun a : fam.positiveSplitComponent R =>
      fam.unnormalizedAction R a (fam.constantTerm Q φ) g) ∈ W

variable {fam} {Q R : Langlands.Global.StandardIndex F G fam.i fam.ν}
  {A : Set (AdelicGroupPoints F G → ℂ)}

theorem OrbitListAt.finiteScalarOrbits {b p : ℕ} (h : OrbitListAt fam R A b p) (hQR : Q ≤ R)
    (ha : ∀ φ ∈ A, ∃ f : ContinuousRationalFunctions F G, φ = evaluate F G f) :
    FiniteScalarOrbits fam Q R A := by
  obtain ⟨lam, h⟩ := h
  refine ⟨_, fam.finiteDimensional_splitOrbitSpace R lam p, fun φ hφ g => ?_⟩
  obtain ⟨f, rfl⟩ := ha φ hφ
  obtain ⟨u, hu, he⟩ := h _ hφ
  have hh := fam.constantTerm_mem_splitOrbitSpace hQR hu
    ⟨fam.isRadicalInvariant_constantTerm R f, fam.hasIntegrableConstantTerm_constantTerm_of_le hQR f⟩ he g
  rw [fam.constantTerm_constantTerm_of_le hQR f] at hh
  exact hh

/-- Interchange the two coordinates of a family by evaluating the dual of
the common finite-dimensional space. -/
theorem finiteDimensional_transpose {B X : Type*} (v : B → X → ℂ)
    {S : Submodule ℂ (B → ℂ)} [FiniteDimensional ℂ S]
    (h : ∀ x, (fun b => v b x) ∈ S) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) := by
  let L : Module.Dual ℂ S →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun l x => l ⟨_, h x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Submodule.finiteDimensional_of_le (show Submodule.span ℂ (Set.range v) ≤ L.range from ?_)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, rfl⟩
  exact ⟨(LinearMap.proj b).comp S.subtype, rfl⟩

private def familyAction (fam : StandardParabolicFamily F G)
    (J : Langlands.Global.StandardIndex F G fam.i fam.ν) (A : Set (H → ℂ)) :
    Representation ℂ (fam.positiveSplitComponent J) (A × H → ℂ) where
  toFun a :=
    { toFun := fun w x => fam.unnormalizedAction J a (fun g => w (x.1, g)) x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext w x
    simp [StandardParabolicFamily.unnormalizedAction]
  map_mul' a b := by
    apply LinearMap.ext
    intro w
    funext x
    exact congrFun (DFunLike.congr_fun (map_mul (fam.splitComponentRepresentation J) a b)
      (fun g => w (x.1, g))) x.2

private theorem familyDecomposition {κ B I K : Type} [Fintype κ] [Monoid B]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (ρ : Representation ℂ B (I × K → ℂ)) (p : B → K)
    (hact : ∀ a w (x : I × K), ρ a w x = w (x.1, p a * x.2))
    (τ : Multiplicative (κ → ℝ) →* B)
    (ht : Continuous fun t : κ → ℝ => p (τ (Multiplicative.ofAdd t)))
    (v : I × K → ℂ) (ha : ∀ i, Continuous fun g => v (i, g))
    {S : Submodule ℂ (B → ℂ)} [FiniteDimensional ℂ S]
    (hv : ∀ x, (fun a => ρ a v x) ∈ S) :
    ∃ (m : ℕ) (s : Finset (κ → ℂ)) (u : (κ → ℂ) → I × K → ℂ),
      v = ∑ z ∈ s, u z ∧ ∀ z ∈ s, ∀ x,
        (fun t : κ → ℝ => ρ (τ (Multiplicative.ofAdd t)) (u z) x *
          Complex.exp (-∑ i, (t i : ℂ) * z i)) ∈ Langlands.Global.polynomialFunctions (κ → ℝ) m := by
  let T := ρ.comp τ
  let W := Submodule.span ℂ (Set.range fun a => ρ a v)
  have : FiniteDimensional ℂ W := finiteDimensional_transpose _ (S := S) hv
  have hW (t) (w) (hw : w ∈ W) : T t w ∈ W := by
    have hle : W ≤ W.comap (T t) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨τ t * a, DFunLike.congr_fun (map_mul ρ (τ t) a) v⟩
    exact hle hw
  have hc (w) (hw : w ∈ W) (i : I) : Continuous fun g => w (i, g) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, rfl⟩ := hw
      simp only [hact]
      exact (ha i).comp (continuous_const.mul continuous_id)
    | zero => exact continuous_const
    | add f g _ _ hf hg => exact hf.add hg
    | smul c f _ hf => exact hf.const_smul c
  have hcont (w) (hw : w ∈ W) (x : I × K) :
      Continuous fun t : κ → ℝ => T (Multiplicative.ofAdd t) w x := by
    simp only [T, MonoidHom.comp_apply, hact]
    exact (hc w hw x.1).comp (ht.mul (continuous_const (y := x.2)))
  obtain ⟨m, hdec⟩ := exists_exponentPolynomial_decomposition T W hW hcont
  have hvW : v ∈ W := Submodule.subset_span ⟨1, DFunLike.congr_fun (map_one ρ) v⟩
  obtain ⟨s, u, hsum, hu⟩ := hdec v hvW
  exact ⟨m, s, u, hsum, fun z hz => (hu z hz).2⟩

private theorem orbitListWithBasis {κ : Type} [Fintype κ]
    (bχ : Module.Basis κ ℤ (GroupScheme.rationalCharacters (fam.P Q)))
    (h : FiniteScalarOrbits fam Q Q A)
    (ha : ∀ φ ∈ A, Continuous (fam.constantTerm Q φ)) :
    ∃ b p, OrbitListAt fam Q A b p := by
  obtain ⟨S, hS, hv⟩ := h
  obtain ⟨σ, hσ, hinv⟩ := fam.exists_positiveSplitComponent_section Q
  let B : (κ → ℝ) →+ RealCharacterDual F (fam.P Q) :=
    { toFun := basisCoordinateDual (F := F) bχ
      map_zero' := by
        apply AddMonoidHom.ext
        intro χ
        change basisCoordinateDual (F := F) bχ 0 χ = 0
        simp [basisCoordinateDual_apply]
      map_add' := basisCoordinateDual_add (F := F) bχ }
  let τ : Multiplicative (κ → ℝ) →* fam.positiveSplitComponent Q :=
    (σ.toMonoidHom.comp (AddMonoidHom.toMultiplicative B)).codRestrict _ fun _ => hσ _
  have hT (t : κ → ℝ) (w : A × H → ℂ) (x : A × H) :
      familyAction fam Q A (τ (Multiplicative.ofAdd t)) w x = fam.unnormalizedAction Q
        (σ (Multiplicative.ofAdd (basisCoordinateDual (F := F) bχ t)))
        (fun g => w (x.1, g)) x.2 := rfl
  let v := fun x : A × H => fam.constantTerm Q x.1.val x.2
  have hσc : Continuous fun t : κ → ℝ => AdelicGroupPoints.map F (fam.P Q) G (fam.p Q)
      (σ (Multiplicative.ofAdd (basisCoordinateDual (F := F) bχ t))) :=
    (AdelicGroupPoints.map F (fam.P Q) G (fam.p Q)).continuous.comp
      (σ.continuous.comp (continuous_ofAdd.comp (continuous_basisCoordinateDual (F := F) bχ)))
  obtain ⟨m, s, u, hsum, hu⟩ := familyDecomposition (familyAction fam Q A)
    (fun a => AdelicGroupPoints.map F _ _ (fam.p Q) a) (fun _ _ _ => rfl) τ hσc v
    (fun φ => ha _ φ.property) (S := S) (fun x => hv _ x.1.property x.2)
  let e := s.equivFin
  refine ⟨s.card, m, fun j => basisParameter (F := F) bχ (e.symm j).val, fun φ hφ =>
    ⟨fun j g => u (e.symm j).val (⟨φ, hφ⟩, g), fun j g => ?_, ?_⟩⟩
  · let x : A × H := (⟨φ, hφ⟩, g)
    let z := (e.symm j).val
    refine ⟨_, comp_linearMap_mem_polynomialFunctions (basisCoordinates (F := F) bχ)
      (hu z (e.symm j).property x), fun a ha' => ?_⟩
    have hleft : σ (Multiplicative.ofAdd (basisCoordinateDual (F := F) bχ
        (basisCoordinates (F := F) bχ (characterLog F (fam.P Q) a)))) = a := by
      rw [show basisCoordinates (F := F) bχ (characterLog F (fam.P Q) a) =
        fun j => characterLog F (fam.P Q) a (bχ j) from rfl, basisCoordinateDual_eval]
      exact hinv a ha'
    simp only [Function.comp_apply]
    rw [hT, hleft]
    refine congrArg (fun c : ℂ => fam.unnormalizedAction Q a (fun y => u z (x.1, y)) g * c) ?_
    simp only [parameterPower, map_neg, LinearMap.neg_apply, complexParameterPairing_basisParameter]
    rfl
  · rw [← Finset.sum_coe_sort s u] at hsum
    rw [← Equiv.sum_comp e.symm (fun z : s => u z.val)] at hsum
    funext g
    simpa only [Finset.sum_apply] using congrFun hsum (⟨φ, hφ⟩, g)

/-- Simultaneously decompose all the constant terms by translating the adelic
variable of a single function on pairs consisting of a form and a point. -/
theorem FiniteScalarOrbits.orbitListAt (h : FiniteScalarOrbits fam Q Q A)
    (ha : ∀ φ ∈ A, Continuous (fam.constantTerm Q φ)) :
    ∃ b p, OrbitListAt fam Q A b p := by
  let r : ParabolicRootPresentation (fam.p Q) (fam.l Q) (fam.a Q) :=
    ⟨⟨fam.T, fam.i, fam.ν, Q.val, fam.f Q⟩, fam.isCompatible Q⟩
  obtain ⟨hfree, hfinite⟩ := r.rationalCharacters_free_finite fam.connectedReductive
  exact orbitListWithBasis (Module.Free.chooseBasis ℤ _) h ha

theorem finiteScalarOrbits_iff_orbitListAt
    (ha : ∀ φ ∈ A, ∃ f : ContinuousRationalFunctions F G, φ = evaluate F G f) :
    FiniteScalarOrbits fam Q Q A ↔ ∃ b p, OrbitListAt fam Q A b p := by
  refine ⟨fun h => h.orbitListAt (fun φ hφ => ?_), ?_⟩
  · obtain ⟨f, rfl⟩ := ha φ hφ
    exact fam.continuous_constantTerm Q f
  · rintro ⟨b, p, h⟩
    exact h.finiteScalarOrbits le_rfl ha

end Langlands.TraceFormula.Ordinary
