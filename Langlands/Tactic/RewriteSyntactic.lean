import Lean.Elab.Tactic.ElabTerm

/-!
# Rewriting the syntactic occurrences of a term in a hypothesis

`rewrite_syntactic e at h`, for a proof `e : t = s`, replaces in the type `T` of the hypothesis `h`
every subterm that is syntactically equal to `t` by `s`, and transports `h` along `e`. Unlike
`rw [e] at h`, it does not search for instances of `t` up to reducible unfolding or instances,
and it does not check that the motive `fun x ↦ T[t := x]` is type-correct; the kernel checks the
resulting proof term.

The proof term of the new hypothesis is `Eq.ndrec (motive := fun x ↦ T[t := x]) h e`. The kernel
infers the type of `h` and compares it with the motive applied to `t`, which after β-reduction is
syntactically `T`, so the comparison is immediate whatever the size of `T`.

The tactic is meant for hypotheses whose types are large and contain an expensive term `t`, such
as a natural transformation of derived functors, which `e` names by a free variable `s`. In a
later comparison of the new type with another expression, Lean then compares applications such
as `s.app X` by their arguments, while with `t` in place of `s` both the elaborator and the kernel
may unfold `t` when the arguments are not syntactically equal.

If the occurrences of `t` cannot be abstracted independently, for instance because the type of
another subterm of `T` mentions `t` only up to definitional unfolding, the motive is ill-typed and
the kernel rejects the proof.
-/

namespace Langlands.Tactic.RewriteSyntactic

open Lean Meta Elab Tactic

/-- Replace the hypothesis `fvarId`, of type `T`, by a hypothesis of the same name whose type is
`T` with every subterm syntactically equal to `lhs` replaced by `rhs`, proved by
`Eq.ndrec (motive := fun x ↦ T[lhs := x]) h e` for `e : lhs = rhs`. Fails if `T` has no such
subterm. -/
def rewriteSyntacticAt (goal : MVarId) (fvarId : FVarId) (e : Expr) : MetaM MVarId :=
  goal.withContext do
    let ldecl ← fvarId.getDecl
    let eType ← whnfR (← instantiateMVars (← inferType e))
    let some (α, lhs, rhs) := eType.eq?
      | throwError "rewrite_syntactic: the term{indentExpr e}\nis not a proof of an equation"
    let lhs ← instantiateMVars lhs
    let rhs ← instantiateMVars rhs
    let T ← instantiateMVars ldecl.type
    let motive ← withLocalDeclD `x α fun x => do
      let T' := T.replace fun s => if s == lhs then some x else none
      if T' == T then
        throwError "rewrite_syntactic: the type of {ldecl.userName} has no subterm \
          syntactically equal to{indentExpr lhs}"
      mkLambdaFVars #[x] T'
    let newType := motive.beta #[rhs]
    let proof := mkAppN (mkConst ``Eq.ndrec [← getLevel T, ← getLevel α])
      #[α, lhs, motive, ldecl.toExpr, rhs, e]
    let goal ← goal.assert ldecl.userName newType proof
    let (_, goal) ← goal.intro1P
    goal.tryClear fvarId

/-- `rewrite_syntactic e at h`, for `e : t = s`, replaces every subterm of the type of `h` that is
syntactically equal to `t` by `s`. The motive of the rewrite is not checked by the tactic; the
kernel checks the proof term `Eq.ndrec (motive := fun x ↦ T[t := x]) h e`. -/
elab "rewrite_syntactic " e:term " at " h:ident : tactic => withMainContext do
  let ldecl ← getLocalDeclFromUserName h.getId
  let e ← elabTerm e none
  replaceMainGoal [← rewriteSyntacticAt (← getMainGoal) ldecl.fvarId e]

end Langlands.Tactic.RewriteSyntactic
