import BWI

/-! BMI is given its own syntax and all-position reduction relation. -/
namespace BMI

inductive Term where
  | B | M | I | x
  | app : Term → Term → Term
  deriving DecidableEq, Repr

inductive Step : Term → Term → Prop
  | b : Step (.app (.app (.app .B a) b) c) (.app a (.app b c))
  | m : Step (.app .M a) (.app a a)
  | i : Step (.app .I a) a
  | left : Step a a' → Step (.app a b) (.app a' b)
  | right : Step b b' → Step (.app a b) (.app a b')

inductive Red : Term → Term → Prop
  | refl (a) : Red a a
  | tail : Red a b → Step b c → Red a c

def count : Term → Nat
  | .x => 1
  | .app a b => count a + count b
  | _ => 0

def embed : Term → BWI.Term
  | .B => .B
  | .M => .app .W .I
  | .I => .I
  | .x => .x
  | .app a b => .app (embed a) (embed b)

theorem embed_count (t : Term) : BWI.count (embed t) = count t := by
  induction t <;> simp_all [embed, count, BWI.count]

theorem simulate_step {a b : Term} (h : Step a b) : BWI.Red (embed a) (embed b) := by
  induction h with
  | b => exact .single .b
  | m => exact (BWI.Star.single BWI.Step.w).trans (.single (.left .i))
  | i => exact .single .i
  | left _ ih => exact ih.left _
  | right _ ih => exact ih.right _

theorem simulate_red {a b : Term} (h : Red a b) : BWI.Red (embed a) (embed b) := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih => exact ih.trans (simulate_step step)

/-- BMI weak-reduction nonexistence follows from the BWI theorem, without lambda translation. -/
theorem no_turing_fpc (F : Term) (closed : count F = 0) :
    ¬ Red (.app F .x) (.app .x (.app F .x)) := by
  intro h
  exact BWI.no_turing_fpc (embed F)
    (by unfold BWI.Closed; rw [embed_count]; exact closed) (simulate_red h)

/-- Positive control: an input-dependent BMI fixed point DOES unfold. -/
def localFixed : Term := .app .M (.app (.app .B .x) .M)

theorem localFixed_unfolds : Red localFixed (.app .x localFixed) :=
  .tail (.tail (.refl _) .m) .b

theorem localFixed_not_closed : count localFixed = 1 := rfl

open BWI

def curryY : BWI.Term := .B ⬝ (.W ⬝ .I) ⬝ (.B ⬝ .W ⬝ .B)
def curryA : BWI.Term := .W ⬝ (.B ⬝ .x)

theorem curry_setup : BWI.Red (curryY ⬝ .x) (curryA ⬝ curryA) := by
  exact (BWI.Star.single BWI.Step.b).trans
    ((BWI.Star.single (.right .b)).trans
      ((BWI.Star.single .w).trans (.single (.left .i))))

theorem curry_loop : BWI.Red (curryA ⬝ curryA) (.x ⬝ (curryA ⬝ curryA)) :=
  (BWI.Star.single BWI.Step.w).trans (.single .b)

/-- Both sides join, so no accidental exclusion of Curry's equational FPC. -/
theorem curry_common_reduct :
    BWI.Red (curryY ⬝ .x) (.x ⬝ (curryA ⬝ curryA)) ∧
    BWI.Red (.x ⬝ (curryY ⬝ .x)) (.x ⬝ (curryA ⬝ curryA)) :=
  ⟨curry_setup.trans curry_loop, curry_setup.right .x⟩

theorem curryY_normal {t : BWI.Term} : ¬ BWI.Step curryY t := by
  intro h
  cases h with
  | left h => cases h with
    | left h => cases h
    | right h => cases h with
      | left h => cases h
      | right h => cases h
  | right h => cases h with
    | left h => cases h with
      | left h => cases h
      | right h => cases h
    | right h => cases h

theorem curry_tail_count : BWI.count (curryA ⬝ curryA) = 2 := rfl

#print axioms no_turing_fpc
#print axioms localFixed_unfolds
#print axioms curry_common_reduct
#print axioms curryY_normal
end BMI
