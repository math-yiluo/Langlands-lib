import Langlands.Stabilization.Vanishing.GlobalVanishing
import Langlands.Stabilization.Vanishing.DivisionLevi
import Langlands.Endoscopy.Global.Principal

/-! # Global vanishing for the diagonal torus of `GL₂` and the inner form `GL₁(D)`

The specialization of J. Arthur, *A stable trace formula I. General expansions*, §9,
Theorem 9.1 and Corollary 9.4, to the diagonal torus of `GL₂` and a global K-group whose
components are the unit group `GL₁(D)` of a quaternion division algebra `D`, and the support
argument by which the local transfers already kill every term of the stable splitting (9.2).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical TensorProduct
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

/-- The algebra `F_v ⊗ D` is a division algebra: every nonzero element is a unit. For a
quaternion algebra `D` over a number field these are exactly the places at which `D`
ramifies. -/
def IsDivisionAt (F : Type) [Field F] [NumberField F] (D : Type) [Ring D] [Algebra F D]
    (v : Place F) : Prop :=
  ∀ x : AtPlace F v ⊗[F] D, x ≠ 0 → IsUnit x

/-- Theorem 9.1 and Corollary 9.4 for `GL₁(D)`. Let `D` be a central division algebra of
dimension four over a number field `F` and let `S` be a global setting whose K-group has all
components isomorphic to `GL₁(D)` and whose quasi-split inner twist is identified with `GL₂`
by `e`. Take trivial central data `(Z, ζ)`, a finite set `V` of places containing the
archimedean places and the places at which `D` ramifies, a Levi datum over the diagonal torus
whose fixed endoscopic datum is the identity datum, and any tests and marking. Then `G` is not
quasi-split, the diagonal torus does not come from `G`, and the conclusion of Theorem 9.1
holds: the geometric forms (9.1) and the spectral forms (9.15) vanish. -/
def QuaternionVanishingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Dq : Type) [Ring Dq] [Algebra F Dq]
    [Algebra.IsCentral F Dq] (b : Module.Basis (Fin 4) F Dq),
    (∀ x : Dq, x ≠ 0 → IsUnit x) →
    ∀ (S : Setting F), UnitsComponents S.G.toMultipleGroup b →
    ∀ (e : S.twist.star.G ≅ GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))
      (Z : GlobalCentralTorus S.G) (ζ : Z.Character),
      IsIso Z.Z.toGrp.X.hom → (∀ z, ζ.character z = 1) →
    ∀ (V : Finset (Place F)) [Nonempty ↥V],
      (∀ w, (Sum.inl w : Place F) ∈ V) →
      (∀ v : Place F, IsDivisionAt F Dq v → v ∈ V) →
    ∀ (D : LeviDatum ζ V (diagonalLevi S.twist.toQuasiSplitTwist e)),
      Setting.Datum.IsPrincipal (S := D.base.setting) D.datum →
    ∀ (J : SourceTests S ζ V) (T : GeometricTests ζ V) (C : ZCover S) (P : Marking D J C)
      (H : GlobalTests J T),
      ∃ (inner : ¬ S.G.toMultipleGroup.IsQuasiSplit)
        (missing : ¬ ComesFrom S.twist (diagonalLevi S.twist.toQuasiSplitTwist e)),
        GlobalVanishingStatement (diagonalLevi S.twist.toQuasiSplitTwist e) inner missing
          (P := P) H

/-- The support argument for `GL₁(D)`. In the setting of `QuaternionVanishingStatement`,
suppose that `D` ramifies at two distinct places and that `V` contains every place at which
`D` ramifies. Let `L` be a stable splitting of a stable induction `B`, and suppose that for
every tuple with nonzero splitting coefficient the real space `E ⧸ U` (the dual of
`a_R^G`) is one-dimensional and every place `j` with `W j = E` carries the Levi `R` itself.
Then every term of every tuple with nonzero coefficient vanishes, because at a ramified place
carrying `R` the local Levi does not come from `GL₁(F_v ⊗ D)`; hence every summand of (9.1)
and (9.15) vanishes. -/
def QuaternionSupportStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Dq : Type) [Ring Dq] [Algebra F Dq]
    [Algebra.IsCentral F Dq] (b : Module.Basis (Fin 4) F Dq),
    (∀ x : Dq, x ≠ 0 → IsUnit x) →
    ∀ (S : Setting F), UnitsComponents S.G.toMultipleGroup b →
    ∀ (e : S.twist.star.G ≅ GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))
      {Z : GlobalCentralTorus S.G} {ζ : Z.Character} (V : Finset (Place F)) [Nonempty ↥V],
      (∃ v₁ v₂ : Place F, v₁ ≠ v₂ ∧ IsDivisionAt F Dq v₁ ∧ IsDivisionAt F Dq v₂) →
      (∀ v : Place F, IsDivisionAt F Dq v → v ∈ V) →
    ∀ {D : LeviDatum ζ V (diagonalLevi S.twist.toQuasiSplitTwist e)} {J : SourceTests S ζ V}
      {C : ZCover S} {P : Marking D J C} {α : Type} (B : StableInduction P α)
      (L : StableSplitting B),
      (∀ i : L.Supported,
        Module.finrank ℝ ((L.tuple i.val).E ⧸ (L.tuple i.val).U) = 1 ∧
          ∀ j, (L.tuple i.val).W j = ⊤ → IsIso ((L.tuple i.val).levi j).sub) →
      (∀ (i : L.Supported) (a : α) (x : P.params.Lift), L.term i.val a x = 0) ∧
        ∀ (a : α) (x : P.params.Lift) (f : J.Test), B.summand a x f = 0

end Langlands.Stabilization.Vanishing
