import Langlands.Stabilization.Vanishing.LeviObstruction
import Langlands.GroupScheme.FiniteAlgebraUnits
import Langlands.GroupScheme.Reductive.RootDatum

/-! # Levi subgroups for the unit group of a division algebra

Statements on the failure of Levi correspondence for multiple groups whose components are
unit groups of a noncommutative division algebra, and its specialization to the diagonal
torus of `GL₂` and the inner form `GL₁(D)` of a quaternion division algebra over a number
field, as in J. Arthur, *A stable trace formula I. General expansions*, §9, p. 114, and the
statement of Corollary 4.2 on p. 55.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Stabilization.Geometric
open scoped TensorProduct

namespace Langlands.Stabilization.Vanishing

universe u

/-- Every component of the multiple group is isomorphic over the base field to the unit
group scheme `GL₁(D)` of the algebra `D`, constructed from the given basis. -/
def UnitsComponents {K : Type u} [Field K] [CharZero K] (M : MultipleGroup K)
    {D : Type u} [Ring D] [Algebra K D] {d : ℕ} (b : Module.Basis (Fin d) K D) : Prop :=
  ∀ j : M.Index, Nonempty ((M.component j).G ≅ FiniteAlgebraUnits.groupScheme b)

/-- Let `K` be a field of characteristic zero and `D` a finite-dimensional `K`-algebra in
which every nonzero element is a unit and which is not commutative. If every component of a
multiple group `M` over `K` is isomorphic to `GL₁(D)`, then for every quasi-split inner twist
of `M` and every commutative subgroup `r : R ⟶ G*` of its quasi-split component, no frame
carries `r` over the algebraic closure onto a rational Levi subgroup of a component of `M`. -/
def DivisionLeviStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (D : Type u) [Ring D] [Algebra K D] (d : ℕ)
    (b : Module.Basis (Fin d) K D),
    (∀ x : D, x ≠ 0 → IsUnit x) → (∃ x y : D, x * y ≠ y * x) →
    ∀ (M : MultipleGroup K), UnitsComponents M b →
    ∀ (t : QuasiSplitTwist M) (R : CommGroupScheme (Spec (CommRingCat.of K)))
      (r : R.toGrp ⟶ t.star.G), ¬ HasTransport t r

/-- The diagonal torus of `GL₂`, placed in the quasi-split component through the
identification `e` of that component with `GL₂`. -/
def diagonalLevi {K : Type u} [Field K] [CharZero K] {M : MultipleGroup K}
    (t : QuasiSplitTwist M)
    (e : t.star.G ≅ GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)) :
    (splitTorus.commGroupScheme (Spec (CommRingCat.of K)) (ULift.{u} (Fin 2))).toGrp ⟶
      t.star.G :=
  GeneralLinear.diagonalTorus (Fin 2) (CommRingCat.of K) ≫ e.inv

/-- The missing Levi for the inner form `GL₁(D)` of `GL₂`. Let `D` be a central division
algebra of dimension four over a number field `F`, let `G` be a global K-group whose
components are all isomorphic to `GL₁(D)`, and let `t` be a quasi-split inner twist whose
quasi-split component is identified with `GL₂` by `e`. Then

* the diagonal torus is a Levi subgroup of a rational parabolic subgroup of `G*`;
* it does not come from `G` in the sense of Corollary 4.2 of *General expansions*;
* at every place `v` at which `F_v ⊗ D` is again a division algebra, no commutative subgroup
  of the local quasi-split component, in particular the diagonal torus for any identification
  of that component with `GL₂`, comes from the local K-group `G_v`. -/
def QuaternionLeviStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (D : Type u) [Ring D] [Algebra F D]
    [Algebra.IsCentral F D] (b : Module.Basis (Fin 4) F D),
    (∀ x : D, x ≠ 0 → IsUnit x) →
    ∀ (G : GlobalKGroup F), UnitsComponents G.toMultipleGroup b →
    ∀ (t : GlobalQuasiSplitTwist G)
      (e : t.star.G ≅ GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)),
      IsLeviIn (diagonalLevi t.toQuasiSplitTwist e) ∧
      ¬ ComesFrom t (diagonalLevi t.toQuasiSplitTwist e) ∧
      ∀ v : Place F, (∀ x : AtPlace F v ⊗[F] D, x ≠ 0 → IsUnit x) →
        ∀ (R : CommGroupScheme (Spec (CommRingCat.of (AtPlace F v))))
          (r : R.toGrp ⟶ (t.localTwist v).star.G), ¬ HasTransport (t.localTwist v) r

end Langlands.Stabilization.Vanishing
