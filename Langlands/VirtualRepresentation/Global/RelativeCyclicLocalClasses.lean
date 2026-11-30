import Langlands.VirtualRepresentation.Global.RelativeImages
import Langlands.VirtualRepresentation.ExactMackey
import Langlands.Weil.Representation.DirectSum

/-!
# Restriction of a relative Weil direct sum to local exact classes

If a restriction of a relative Weil representation is equivalent to a finite
direct sum, its local exact class restricts to the sum of the local classes of
the summands. The action of the conjugating element provides an intertwiner
when the square of local-to-relative Weil maps commutes up to conjugation.
-/

noncomputable section

set_option autoImplicit false

universe u uW

namespace Langlands.VirtualRepresentation.ExactGrothendieckGroup

open FiniteRepresentation

/-- An equivalence to a finite direct sum identifies the continuous exact class
with the sum of the classes of the factors. -/
theorem ofRepresentation_eq_sum_of_equiv_directSum {G : Type u} [Group G]
    [TopologicalSpace G] {k : ℕ}
    (A : {A : FiniteRepresentation.{0, u, uW} ℂ G // A.IsContinuous})
    (B : Fin k → {A : FiniteRepresentation.{0, u, uW} ℂ G // A.IsContinuous})
    (e : FiniteRepresentation.Equiv A.val (directSum fun i => (B i).val)) :
    ofRepresentation _ A = ∑ i, ofRepresentation _ (B i) := by
  let eSum := DirectSum.linearEquivFunOnFintype ℂ (Fin k) (fun i => (B i).val)
  apply ofRepresentation_eq_sum_of_equiv_pi A B (e.toLinearEquiv.trans eSum)
  intro g x i
  have he := LinearMap.congr_fun (e.isIntertwining' g) x
  change e.toLinearEquiv (A.val.representation g x) =
    (directSum fun i => (B i).val).representation g (e.toLinearEquiv x) at he
  change eSum (e.toLinearEquiv (A.val.representation g x)) i =
    (B i).val.representation g (eSum (e.toLinearEquiv x) i)
  rw [he, directSum_representation]
  rfl

/-- An actual direct-sum decomposition after restriction along `j` gives the
sum of the local exact classes when the two restrictions agree up to conjugation. -/
theorem continuousRestrict_ofRepresentation_eq_sum_of_conj
    {G H U T : Type u} [Group G] [Group H] [Group U] [Group T]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace U] [TopologicalSpace T]
    (j : H →* G) (ι : U →ₜ* G) (φ : T →ₜ* U) (ψ : T →ₜ* H)
    (A : {A : FiniteRepresentation.{0, u, uW} ℂ G // A.IsContinuous}) {k : ℕ}
    (B : Fin k → {A : FiniteRepresentation.{0, u, uW} ℂ H // A.IsContinuous})
    (s : G) (hs : ∀ g, j (ψ g) = s * ι (φ g) * s⁻¹)
    (e : FiniteRepresentation.Equiv (FiniteRepresentation.restrict j A.val)
      (directSum fun i => (B i).val)) :
    continuousRestrict φ (continuousRestrict ι (ofRepresentation _ A)) =
      ∑ i, continuousRestrict ψ (ofRepresentation _ (B i)) := by
  let A₀ := FiniteRepresentation.restrict (ι.toMonoidHom.comp φ.toMonoidHom) A.val
  let C := FiniteRepresentation.restrict (j.comp ψ.toMonoidHom) A.val
  let D := fun i => FiniteRepresentation.restrict ψ.toMonoidHom (B i).val
  let V : ContinuousObjects.{u, uW} T :=
    ⟨A₀, isContinuous_restrict (ι.toMonoidHom.comp φ.toMonoidHom)
      (ι.continuous.comp φ.continuous) A.property⟩
  let W : Fin k → ContinuousObjects.{u, uW} T :=
    fun i => ⟨D i, isContinuous_restrict ψ.toMonoidHom ψ.continuous (B i).property⟩
  let eConj : FiniteRepresentation.Equiv A₀ C := by
    let a : A.val ≃ₗ[ℂ] A.val :=
      LinearEquiv.ofLinearMap (A.val.representation s) (A.val.representation s⁻¹)
        (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
        (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
    refine Representation.Equiv.mk a fun g => LinearMap.ext fun x => ?_
    have h (y : A.val) :
        A.val.representation s (A.val.representation (ι (φ g)) y) =
          A.val.representation (j (ψ g)) (A.val.representation s y) := by
      rw [hs g, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
        inv_mul_cancel_right]
    exact h x
  let eSum : FiniteRepresentation.Equiv C (directSum D) :=
    FiniteRepresentation.restrictEquiv ψ.toMonoidHom e
  change restrict φ.toMonoidHom _ _ _
      (restrict ι.toMonoidHom _ _ _ (ofRepresentation _ A)) =
    ∑ i, restrict ψ.toMonoidHom _ _ _ (ofRepresentation _ (B i))
  simp only [restrict_ofRepresentation]
  exact ofRepresentation_eq_sum_of_equiv_directSum V W (eConj.trans eSum)

end Langlands.VirtualRepresentation.ExactGrothendieckGroup

namespace Langlands.VirtualRepresentation.RelativeGlobal

open NumberField Langlands.Global Langlands.Global.CompletionPadic
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open Langlands.Weil.Local LocalClassField LocalFactor.RankOne ExactGrothendieckGroup

private abbrev restrictionInclusionHom
    (c : FundamentalClass.ClassFamily.{u}) (h : FundamentalClass.Restriction c)
    (F E L : Type u) [Field F] [NumberField F] [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [IsGalois F L] :
    haveI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    RelativeWeilGroup c E L →* RelativeWeilGroup c F L :=
  letI := relativeGaloisTopology F L
  letI := relativeGaloisTopology E L
  (restrictionInclusion c F L E h).toMonoidHom

set_option maxHeartbeats 1000000 in
/-- A local component of a relative Weil representation restricts to the sum
of the local components of an actual direct-sum decomposition over the
intermediate field. The local square is allowed to commute up to conjugation
in the bottom relative Weil group. -/
theorem continuousRestrict_localExactClass_eq_sum
    (c : FundamentalClass.ClassFamily.{u}) (h : FundamentalClass.Restriction c)
    (F E L : Type u) [Field F] [NumberField F] [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [IsGalois F L] (v : Langlands.Global.FinitePlace F) (w : Langlands.Global.FinitePlace E)
    (ι : localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F L)
    (φ : localWeilGroup (padicField w) →ₜ* localWeilGroup (padicField v))
    (A : FiniteRepresentation.{0, u, uW} ℂ (RelativeWeilGroup c F L))
    (hA : A.IsContinuous) {k : ℕ} :
    haveI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    ∀ (ψ : localWeilGroup (padicField w) →ₜ* RelativeWeilGroup c E L)
      (B : Fin k → FiniteRepresentation.{0, u, uW} ℂ (RelativeWeilGroup c E L))
      (hB : ∀ i, (B i).IsContinuous)
      (s : RelativeWeilGroup c F L),
      (∀ g, restrictionInclusionHom c h F E L (ψ g) = s * ι (φ g) * s⁻¹) →
      Nonempty (FiniteRepresentation.Equiv
        (FiniteRepresentation.restrict (restrictionInclusionHom c h F E L) A)
        (FiniteRepresentation.directSum B)) →
      continuousRestrict φ (localExactClass F L c v A hA ι) =
        ∑ i, localExactClass E L c w (B i) (hB i) ψ := by
  have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  intro ψ B hB s hs ⟨e⟩
  have hB' (i : Fin k) :
      continuousRestrict ψ (ofRepresentation _ ⟨B i, hB i⟩) =
        localExactClass E L c w (B i) (hB i) ψ :=
    restrict_ofRepresentation _ _ _ _ _
  have hA' : continuousRestrict ι (ofRepresentation _ ⟨A, hA⟩) =
      localExactClass F L c v A hA ι :=
    restrict_ofRepresentation _ _ _ _ _
  simpa only [hA', hB'] using continuousRestrict_ofRepresentation_eq_sum_of_conj
    (restrictionInclusionHom c h F E L) ι φ ψ ⟨A, hA⟩ (fun i => ⟨B i, hB i⟩)
    s hs e

end Langlands.VirtualRepresentation.RelativeGlobal
