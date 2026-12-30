import BWI

/-! A general rightmost-box lemma. Variables 0 and 1 denote q and z;
    all other variables are allowed in the outside context. -/
namespace MultiVar

inductive Term where
  | B | W | I | var : Nat → Term
  | app : Term → Term → Term
  deriving DecidableEq, Repr

inductive Step : Term → Term → Prop
  | b : Step (.app (.app (.app .B a) b) c) (.app a (.app b c))
  | w : Step (.app (.app .W a) b) (.app (.app a b) b)
  | i : Step (.app .I a) a
  | left : Step a a' → Step (.app a b) (.app a' b)
  | right : Step b b' → Step (.app a b) (.app a b')

inductive Red : Term → Term → Prop
  | refl (a) : Red a a
  | tail : Red a b → Step b c → Red a c

def count (v : Nat) : Term → Nat
  | .var n => if v = n then 1 else 0
  | .app a b => count v a + count v b
  | _ => 0

theorem Step.mono {a b : Term} (h : Step a b) (v : Nat) : count v a ≤ count v b := by
  induction h <;> simp_all [count] <;> omega

theorem Step.zero {a b : Term} {v : Nat} (h : Step a b) (hz : count v a = 0) : count v b = 0 := by
  induction h <;> simp_all [count]

theorem Red.mono (h : Red a b) (v : Nat) : count v a ≤ count v b := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ st ih => exact Nat.le_trans ih (st.mono v)

def lastLeaf : Term → Term
  | .app _ b => lastLeaf b
  | t => t

theorem Step.lastLeaf_eq {a b : Term} (h : Step a b) : lastLeaf a = lastLeaf b := by
  induction h <;> simp_all [lastLeaf]

def Clean (t : Term) : Prop := count 0 t = 0 ∧ count 1 t = 0

theorem clean_parts (h : Clean (.app a b)) : Clean a ∧ Clean b := by
  simp_all [Clean, count]

theorem Step.clean {a b : Term} (h : Step a b) (hc : Clean a) : Clean b :=
  ⟨h.zero hc.1, h.zero hc.2⟩

inductive Context where
  | hole
  | right : Term → Context → Context

def Context.fill : Context → Term → Term
  | .hole, t => t
  | .right a C, t => .app a (C.fill t)

def Good : Context → Prop
  | .hole => True
  | .right a C => Clean a ∧ Good C

theorem fill_count (C : Context) (hc : Good C) (Q : Term) :
    count 0 (C.fill Q) = count 0 Q := by
  induction C with
  | hole => rfl
  | right a C ih =>
    simp only [Context.fill, count, hc.1.1, Nat.zero_add]
    exact ih hc.2

/-- No condition on p, no endpoint x R, and no normality assumption. -/
theorem separate_step (C : Context) (hc : Good C) (Q : Term)
    (hq : count 0 Q = 1) (h : Step (C.fill Q) w) (bound : count 0 w ≤ 1) :
    ∃ C' Q', Good C' ∧ count 0 Q' = 1 ∧ w = C'.fill Q' ∧
      ((Step (C.fill (.var 1)) (C'.fill (.var 1)) ∧ Q' = Q) ∨
       (C' = C ∧ Step Q Q')) := by
  induction C generalizing Q w with
  | hole =>
    have hm := h.mono 0
    simp only [Context.fill, hq] at hm
    exact ⟨.hole, w, trivial, Nat.le_antisymm bound hm,
      rfl, Or.inr ⟨rfl, h⟩⟩
  | right a C ih =>
    change Step (.app a (C.fill Q)) w at h
    cases h with
    | b =>
      obtain ⟨huv, hv⟩ := clean_parts hc.1
      have hu := (clean_parts huv).2
      exact ⟨.right _ (.right _ C), Q, ⟨hu, hv, hc.2⟩, hq, rfl,
        Or.inl ⟨.b, rfl⟩⟩
    | w =>
      have he := fill_count C hc.2 Q
      simp only [count] at bound
      omega
    | i => exact ⟨C, Q, hc.2, hq, rfl, Or.inl ⟨.i, rfl⟩⟩
    | @left _ a' _ st =>
      exact ⟨.right a' C, Q, ⟨st.clean hc.1, hc.2⟩, hq, rfl,
        Or.inl ⟨.left st, rfl⟩⟩
    | @right _ w' _ st =>
      have hb : count 0 w' ≤ 1 := by simp only [count] at bound; omega
      obtain ⟨C', Q', hg, hq', eq, alt⟩ := ih hc.2 Q hq st hb
      refine ⟨.right a C', Q', ⟨hc.1, hg⟩, hq', ?_, ?_⟩
      · simp only [Context.fill, eq]
      · rcases alt with ⟨hs, rfl⟩ | ⟨rfl, hs⟩
        · exact Or.inl ⟨.right hs, rfl⟩
        · exact Or.inr ⟨rfl, hs⟩

/-- Every edge records an actual step and which component moves. -/
def SplitEdge (C : Context) (Q : Term) (D : Context) (R : Term) : Prop :=
  Good D ∧ count 0 R = 1 ∧ Step (C.fill Q) (D.fill R) ∧
    ((Step (C.fill (.var 1)) (D.fill (.var 1)) ∧ R = Q) ∨
     (D = C ∧ Step Q R))

inductive SplitPath : Context → Term → Context → Term → Prop
  | refl (C Q) : SplitPath C Q C Q
  | tail : SplitPath C Q D R → SplitEdge D R E U → SplitPath C Q E U

theorem separate_red (C : Context) (hc : Good C) (Q : Term)
    (hq : count 0 Q = 1) (h : Red (C.fill Q) w) (bound : count 0 w ≤ 1) :
    ∃ D R, Good D ∧ count 0 R = 1 ∧ w = D.fill R ∧ SplitPath C Q D R := by
  induction h with
  | refl => exact ⟨C, Q, hc, hq, rfl, .refl _ _⟩
  | tail _ st ih =>
    obtain ⟨D, R, hd, hr, eq, path⟩ := ih (Nat.le_trans (st.mono 0) bound)
    rw [eq] at st
    obtain ⟨E, U, he, hu, eq', alt⟩ := separate_step D hd R hr st bound
    refine ⟨E, U, he, hu, eq', .tail path ?_⟩
    exact ⟨he, hu, by rw [← eq']; exact st, alt⟩

theorem SplitPath.projections (h : SplitPath C Q D R) :
    Red (C.fill (.var 1)) (D.fill (.var 1)) ∧ Red Q R := by
  induction h with
  | refl => exact ⟨.refl _, .refl _⟩
  | tail _ edge ih =>
    rcases edge.2.2.2 with ⟨hs, rfl⟩ | ⟨rfl, hs⟩
    · exact ⟨.tail ih.1 hs, ih.2⟩
    · exact ⟨ih.1, .tail ih.2 hs⟩

/-- Literal proposed hypotheses without a rightmost-hole assumption fail. -/
def badS : Term := .app (.var 1) .I
def badQ : Term := .app (.app .B (.var 0)) .I
theorem bad_crossing : Step (.app badQ .I) (.app (.var 0) (.app .I .I)) := .b
theorem badS_normal {t : Term} : ¬ Step badS t := by
  intro h; cases h with
  | left h => cases h
  | right h => cases h
theorem badQ_normal {t : Term} : ¬ Step badQ t := by
  intro h; cases h with
  | left h => cases h with
    | left h => cases h
    | right h => cases h
  | right h => cases h

#print axioms separate_red
#print axioms SplitPath.projections
#print axioms bad_crossing
#print axioms Step.lastLeaf_eq
end MultiVar
