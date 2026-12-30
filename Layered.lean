import BWI
import MultiVar

/-! # 葉の列・分離補題・主命題（BWI の Turing 型不動点コンビネータの非存在の別証明を含む）

  1. 変数が末尾に並ぶ性質 `tail_invariant`
  2. 一般化した分離補題 `separation_step`・`separation`
     （`MultiVar.separate_step`・`separate_red` の再掲と射影）
  3. 主命題 `main_proposition` と主定理 `no_turing_fpc`・`not_exists_turing_fpc`

  1・2 は変数を `Nat` で区別する `MultiVar.Term` の上で述べる。
  3 は `BWI.Term`（変数は x の1種類）の命題で、`erase`（全変数を x へ）と
  `lab`（x に名前を付ける）で2つの構文を行き来する。
  変数の割り当ては MultiVar に合わせて q = 0、z = 1 とし、p = 2 とする。
  複製前の x にも名前 2 を使う（左のコピーは改名しないで済む）。

  BWI.lean から使うのは構文・簡約の定義と `confluence`・`xx_normal`・
  `Red.mono`・`Red.left`・`Red.right`・`Star.trans` だけで、
  `One`・`Two`・`plug`・`Ctx` と、それらについての補題は使わない。 -/
namespace Layered
open MultiVar

/-! ## 0. 葉列 -/

/-- Σ = {B, W, I}。 -/
def IsConst (t : Term) : Prop := t = .B ∨ t = .W ∨ t = .I

/-- 葉列 wd(t)。葉（原子の項）を左から読んだ列。 -/
def leaves : Term → List Term
  | .B => [.B]
  | .W => [.W]
  | .I => [.I]
  | .var n => [.var n]
  | .app a b => leaves a ++ leaves b

/-- wd(t) ∈ Σ*X。X は変数の列。 -/
def TailForm (X : List Nat) (t : Term) : Prop :=
  ∃ cs : List Term, (∀ c ∈ cs, IsConst c) ∧ leaves t = cs ++ X.map Term.var

theorem leaves_ne_nil (t : Term) : leaves t ≠ [] := by
  induction t <;> simp_all [leaves]

theorem leaves_length_pos (t : Term) : 0 < (leaves t).length :=
  List.length_pos_iff.2 (leaves_ne_nil t)

theorem not_const_var {v : Nat} : ¬ IsConst (.var v) := by simp [IsConst]

theorem count_zero_of_consts {t : Term} (h : ∀ l ∈ leaves t, IsConst l) (v : Nat) :
    count v t = 0 := by
  induction t with
  | app a b ia ib =>
    simp only [leaves, List.mem_append] at h
    simp [count, ia (fun l hl => h l (.inl hl)), ib (fun l hl => h l (.inr hl))]
  | var n => exact absurd (h (.var n) (by simp [leaves])) not_const_var
  | _ => rfl

theorem consts_of_count_zero {t : Term} (h : ∀ v, count v t = 0) :
    ∀ l ∈ leaves t, IsConst l := by
  induction t with
  | app a b ia ib =>
    intro l hl
    simp only [leaves, List.mem_append] at hl
    have ha : ∀ v, count v a = 0 := fun v => by
      have := h v; simp only [count] at this; omega
    have hb : ∀ v, count v b = 0 := fun v => by
      have := h v; simp only [count] at this; omega
    exact hl.elim (ia ha l) (ib hb l)
  | var n => have := h n; simp [count] at this
  | _ => intro l hl; simp [leaves] at hl; subst hl; simp [IsConst]

/-- X が空のとき、Σ*X は「変数を含まない」と同じ。 -/
theorem tailForm_nil {t : Term} : TailForm [] t ↔ ∀ v, count v t = 0 := by
  constructor
  · rintro ⟨cs, hcs, e⟩
    exact count_zero_of_consts (by rw [e]; simpa using hcs)
  · intro h
    exact ⟨leaves t, consts_of_count_zero h, by simp⟩

/-- redex の頭は定数なので、簡約できる項は定数の葉を持つ。 -/
theorem step_has_const {t t' : Term} (h : Step t t') : ∃ c ∈ leaves t, IsConst c := by
  induction h with
  | b => exact ⟨.B, by simp [leaves], by simp [IsConst]⟩
  | w => exact ⟨.W, by simp [leaves], by simp [IsConst]⟩
  | i => exact ⟨.I, by simp [leaves], by simp [IsConst]⟩
  | left _ ih => obtain ⟨c, hc, k⟩ := ih; exact ⟨c, by simp [leaves, hc], k⟩
  | right _ ih => obtain ⟨c, hc, k⟩ := ih; exact ⟨c, by simp [leaves, hc], k⟩

/-! ## 1. 変数が末尾に並ぶ性質 -/

/-- **変数が末尾に並ぶ性質**。wd(t) ∈ Σ*X で、t → t' がどの変数の出現数も
    増やさないなら、wd(t') ∈ Σ*X。
    X の変数が相異なることは証明で使わないので、仮定に置いていない。 -/
theorem tail_invariant {t t' : Term} {X : List Nat} (ht : TailForm X t)
    (h : Step t t') (hc : ∀ v, count v t' ≤ count v t) : TailForm X t' := by
  induction h generalizing X with
  | @b a b c =>
    obtain ⟨cs, hcs, e⟩ := ht
    cases cs with
    | nil => cases X <;> simp [leaves] at e
    | cons c0 cs =>
      simp only [leaves, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq] at e
      exact ⟨cs, fun c hc => hcs c (List.mem_cons_of_mem _ hc), by
        simp only [leaves]; exact e.2⟩
  | @w a b =>
    have hb : ∀ v, count v b = 0 := fun v => by
      have := hc v; simp only [count] at this; omega
    have cb := consts_of_count_zero hb
    have hX : X = [] := by
      obtain ⟨cs, hcs, e⟩ := ht
      simp only [leaves] at e
      rcases List.append_eq_append_iff.1 e with ⟨m, _, e2⟩ | ⟨m, _, e2⟩
      · cases X with
        | nil => rfl
        | cons v X => exact absurd (cb (.var v) (by rw [e2]; simp)) not_const_var
      · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (leaves_ne_nil b)
        have hm : l ∈ X.map Term.var := by rw [e2]; simp [hl]
        obtain ⟨v, _, rfl⟩ := List.mem_map.1 hm
        exact absurd (cb _ hl) not_const_var
    subst hX
    exact tailForm_nil.2 (fun v => by
      have := tailForm_nil.1 ht v; have := hc v; omega)
  | @i a =>
    obtain ⟨cs, hcs, e⟩ := ht
    cases cs with
    | nil => cases X <;> simp [leaves] at e
    | cons c0 cs =>
      simp only [leaves, List.cons_append, List.nil_append, List.cons.injEq] at e
      exact ⟨cs, fun c hc => hcs c (List.mem_cons_of_mem _ hc), e.2⟩
  | @left a a' b st ih =>
    obtain ⟨cs, hcs, e⟩ := ht
    have hca : ∀ v, count v a' ≤ count v a := fun v => by
      have := hc v; simp only [count] at this; omega
    simp only [leaves] at e
    rcases List.append_eq_append_iff.1 e with ⟨m, e1, e2⟩ | ⟨m, e1, e2⟩
    · obtain ⟨cs', hcs', e'⟩ := ih (X := [])
        ⟨leaves a, fun c h => hcs c (by rw [e1]; simp [h]), by simp⟩ hca
      refine ⟨cs' ++ m, ?_, ?_⟩
      · intro c h
        rcases List.mem_append.1 h with h | h
        · exact hcs' c h
        · exact hcs c (by rw [e1]; simp [h])
      · simp only [leaves, e', e2]; simp
    · obtain ⟨X1, X2, rfl, rfl, e3⟩ := List.map_eq_append_iff.1 e2
      obtain ⟨cs', hcs', e'⟩ := ih (X := X1) ⟨cs, hcs, e1⟩ hca
      exact ⟨cs', hcs', by simp only [leaves, e', ← e3]; simp⟩
  | @right b b' a st ih =>
    obtain ⟨cs, hcs, e⟩ := ht
    have hcb : ∀ v, count v b' ≤ count v b := fun v => by
      have := hc v; simp only [count] at this; omega
    simp only [leaves] at e
    rcases List.append_eq_append_iff.1 e with ⟨m, e1, e2⟩ | ⟨m, e1, e2⟩
    · obtain ⟨cs', hcs', e'⟩ := ih (X := X)
        ⟨m, fun c h => hcs c (by rw [e1]; simp [h]), e2⟩ hcb
      refine ⟨leaves a ++ cs', ?_, by simp only [leaves, e']; simp⟩
      intro c h
      rcases List.mem_append.1 h with h | h
      · exact hcs c (by rw [e1]; simp [h])
      · exact hcs' c h
    · obtain ⟨c, hc1, hc2⟩ := step_has_const st
      have hm : c ∈ X.map Term.var := by rw [e2]; simp [hc1]
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 hm
      exact absurd hc2 not_const_var

/-- 不変量の簡約列版。途中の項の出現数は単調性で両端に挟まれる。 -/
theorem tail_invariant_red {t t' : Term} {X : List Nat} (ht : TailForm X t)
    (h : Red t t') (hc : ∀ v, count v t' ≤ count v t) : TailForm X t' := by
  induction h with
  | refl => exact ht
  | tail red st ih =>
    have mid := ih (fun v => Nat.le_trans (st.mono v) (hc v))
    exact tail_invariant mid st (fun v => Nat.le_trans (hc v) (red.mono v))

/-- X = x の場合。 -/
theorem tail_invariant_x {t t' : Term} {x : Nat} (ht : TailForm [x] t)
    (h : Step t t') (hc : ∀ v, count v t' ≤ count v t) : TailForm [x] t' :=
  tail_invariant ht h hc

/-- X = pz の場合。 -/
theorem tail_invariant_pz {t t' : Term} {p z : Nat} (ht : TailForm [p, z] t)
    (h : Step t t') (hc : ∀ v, count v t' ≤ count v t) : TailForm [p, z] t' :=
  tail_invariant ht h hc

/-- 定義が空でないことの確認: wd(I p z) = I p z ∈ Σ*pz。 -/
example : TailForm [2, 1] (.app (.app .I (.var 2)) (.var 1)) :=
  ⟨[.I], by simp [IsConst], by simp [leaves]⟩

/-- 出現数の仮定は外せない: W I x → I x x で Σ*x の形が崩れる。 -/
example : Step (.app (.app .W .I) (.var 2)) (.app (.app .I (.var 2)) (.var 2)) ∧
    TailForm [2] (.app (.app .W .I) (.var 2)) ∧
    ¬ TailForm [2] (.app (.app .I (.var 2)) (.var 2)) := by
  refine ⟨.w, ⟨[.W, .I], by simp [IsConst], by simp [leaves]⟩, ?_⟩
  rintro ⟨cs, hcs, e⟩
  have := congrArg List.length e
  simp only [leaves, List.length_append, List.length_cons, List.length_nil,
    List.map_cons, List.map_nil] at this
  have h2 : cs.length = 2 := by omega
  match cs, h2, hcs, e with
  | [c1, c2], _, hcs, e =>
    simp [leaves] at e
    exact not_const_var (e.2 ▸ hcs c2 (by simp))

/-! ## 2. 一般化した分離補題

  `MultiVar` の文脈 `Context` は右枝だけを下る文脈で、`Good C` は
  外側の部分項が q（= 0）も z（= 1）も含まないことを表す。
  `C.fill (.var 1)` が S（z は最右の葉に1回だけ）、`C.fill Q` が S[z:=Q] にあたる。 -/

/-- **分離補題（一段）**。`MultiVar.separate_step` の再掲。
    文脈の側の簡約（Q はそのまま）か、Q の簡約（文脈はそのまま）に分かれる。 -/
theorem separation_step (C : Context) (hc : Good C) (Q : Term)
    (hq : count 0 Q = 1) {w : Term} (h : Step (C.fill Q) w) (bound : count 0 w ≤ 1) :
    ∃ C' Q', Good C' ∧ count 0 Q' = 1 ∧ w = C'.fill Q' ∧
      ((Step (C.fill (.var 1)) (C'.fill (.var 1)) ∧ Q' = Q) ∨
       (C' = C ∧ Step Q Q')) :=
  separate_step C hc Q hq h bound

/-- **分離補題（簡約列）**。`separate_red` と `SplitPath.projections` の合成。 -/
theorem separation (C : Context) (hc : Good C) (Q : Term)
    (hq : count 0 Q = 1) {w : Term} (h : Red (C.fill Q) w) (bound : count 0 w ≤ 1) :
    ∃ D R, Good D ∧ count 0 R = 1 ∧ w = D.fill R ∧
      Red (C.fill (.var 1)) (D.fill (.var 1)) ∧ Red Q R := by
  obtain ⟨D, R, hd, hr, e, path⟩ := separate_red C hc Q hq h bound
  exact ⟨D, R, hd, hr, e, path.projections⟩

/-! ## 3a. 複製点での分解 -/

theorem red_zero {a b : Term} {v : Nat} (h : Red a b) (hz : count v a = 0) :
    count v b = 0 := by
  induction h with
  | refl => exact hz
  | tail _ st ih => exact st.zero ih

/-- 出現数が 1 から 2 になる最初の段。出現数の単調性だけを使う。 -/
theorem first_increase {t a : Term} {v : Nat} (h : Red t a)
    (ht : count v t = 1) (ha : count v a = 2) :
    ∃ u u', Red t u ∧ count v u = 1 ∧ Step u u' ∧ count v u' = 2 ∧ Red u' a := by
  induction h with
  | refl => omega
  | @tail b c red st ih =>
    by_cases hb : count v b = 2
    · obtain ⟨u, u', h1, h2, h3, h4, h5⟩ := ih hb
      exact ⟨u, u', h1, h2, h3, h4, .tail h5 st⟩
    · have := red.mono v
      have := st.mono v
      exact ⟨b, c, red, by omega, st, ha, .refl _⟩

theorem tailOne_app {v : Nat} {a b : Term} (h : TailForm [v] (.app a b)) :
    (∀ u, count u a = 0) ∧ TailForm [v] b := by
  obtain ⟨cs, hcs, e⟩ := h
  simp only [leaves, List.map_cons, List.map_nil] at e
  rcases List.append_eq_append_iff.1 e with ⟨m, e1, e2⟩ | ⟨m, e1, e2⟩
  · exact ⟨count_zero_of_consts (fun l hl => hcs l (by rw [e1]; simp [hl])),
      m, fun c h => hcs c (by rw [e1]; simp [h]), e2⟩
  · cases m with
    | nil =>
      simp only [List.append_nil] at e1
      simp only [List.nil_append] at e2
      exact ⟨count_zero_of_consts (fun l hl => hcs l (by rw [← e1]; exact hl)),
        [], by simp, by simp [← e2]⟩
    | cons y m =>
      simp only [List.cons_append, List.cons.injEq] at e2
      have h2 := e2.2.symm
      simp only [List.append_eq_nil_iff] at h2
      exact absurd h2.2 (leaves_ne_nil b)

theorem tailOne_count {v : Nat} {t : Term} (h : TailForm [v] t) :
    count v t = 1 ∧ ∀ u, u ≠ v → count u t = 0 := by
  induction t with
  | app a b _ ib =>
    obtain ⟨ha, hb⟩ := tailOne_app h
    obtain ⟨h1, h2⟩ := ib hb
    exact ⟨by simp [count, ha v, h1], fun u hu => by simp [count, ha u, h2 u hu]⟩
  | var n =>
    obtain ⟨cs, hcs, e⟩ := h
    cases cs with
    | nil =>
      simp [leaves] at e
      subst e
      exact ⟨by simp [count], fun u hu => by simp [count, hu]⟩
    | cons c cs => simp [leaves] at e
  | _ =>
    obtain ⟨cs, hcs, e⟩ := h
    cases cs <;> simp [leaves] at e

/-- 右枝の文脈の外側が変数を含まない（閉項だけが並ぶ）。 -/
def CtxNoVar : Context → Prop
  | .hole => True
  | .right a C => (∀ v, count v a = 0) ∧ CtxNoVar C

/-- **複製点での分解**。wd(t) ∈ Σ*x の項が一段で x を2個にするなら、
    その段は右枝の上の `W U V → U V V` で、U は閉項、wd(V) ∈ Σ*x。 -/
theorem split_at_duplication {t t' : Term} {v : Nat} (ht : TailForm [v] t)
    (h : Step t t') (hc : count v t' = 2) :
    ∃ (E : Context) (U V : Term), CtxNoVar E ∧ (∀ u, count u U = 0) ∧
      TailForm [v] V ∧ t = E.fill (.app (.app .W U) V) ∧
      t' = E.fill (.app (.app U V) V) := by
  induction h with
  | b =>
    have := (tailOne_count ht).1
    simp only [count] at this hc
    omega
  | @w a b =>
    obtain ⟨ha, hb⟩ := tailOne_app ht
    refine ⟨.hole, a, b, trivial, ?_, hb, rfl, rfl⟩
    intro u
    have := ha u
    simpa [count] using this
  | i =>
    have := (tailOne_count ht).1
    simp only [count] at this hc
    omega
  | @left a a' b st _ =>
    obtain ⟨ha, hb⟩ := tailOne_app ht
    have := st.zero (ha v)
    have := (tailOne_count hb).1
    simp only [count] at hc
    omega
  | @right b b' a st ih =>
    obtain ⟨ha, hb⟩ := tailOne_app ht
    have hb' : count v b' = 2 := by
      have := ha v
      simp only [count] at hc
      omega
    obtain ⟨E, U, V, hE, hU, hV, rfl, rfl⟩ := ih hb hb'
    exact ⟨.right a E, U, V, ⟨ha, hE⟩, hU, hV, rfl, rfl⟩

/-! ## 3b. 文脈についての補助 -/

def comp : Context → Context → Context
  | .hole, D => D
  | .right a C, D => .right a (comp C D)

theorem comp_fill (C D : Context) (t : Term) : (comp C D).fill t = C.fill (D.fill t) := by
  induction C with
  | hole => rfl
  | right a C ih => simp [comp, Context.fill, ih]

theorem good_comp {C D : Context} (hc : Good C) (hd : Good D) : Good (comp C D) := by
  induction C with
  | hole => exact hd
  | right a C ih => exact ⟨hc.1, ih hc.2⟩

theorem good_of_noVar {E : Context} (h : CtxNoVar E) : Good E := by
  induction E with
  | hole => trivial
  | right a E ih => exact ⟨⟨h.1 0, h.1 1⟩, ih h.2⟩

theorem count_fill_noVar {E : Context} (h : CtxNoVar E) (v : Nat) (t : Term) :
    count v (E.fill t) = count v t := by
  induction E with
  | hole => rfl
  | right a E ih => simp [Context.fill, count, h.1 v, ih h.2]

theorem tail_fill {E : Context} (h : CtxNoVar E) {X : List Nat} {t : Term}
    (ht : TailForm X t) : TailForm X (E.fill t) := by
  induction E with
  | hole => exact ht
  | right a E ih =>
    obtain ⟨cs, hcs, e⟩ := ih h.2
    refine ⟨leaves a ++ cs, ?_, by simp [Context.fill, leaves, e]⟩
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact consts_of_count_zero h.1 c hc
    · exact hcs c hc

theorem fill_count_z (C : Context) (hc : Good C) (Q : Term) :
    count 1 (C.fill Q) = count 1 Q := by
  induction C with
  | hole => rfl
  | right a C ih =>
    simp only [Context.fill, count, hc.1.2, Nat.zero_add]
    exact ih hc.2

theorem count_fill_le (C : Context) (v : Nat) {s t : Term} (h : count v s ≤ count v t) :
    count v (C.fill s) ≤ count v (C.fill t) := by
  induction C with
  | hole => exact h
  | right a C ih => simp only [Context.fill, count]; omega

/-! ## 3c. 2つの構文の行き来（改名と簡約の可換性） -/

/-- 全変数を x へ写す。代入 [p, q := x] にあたる。 -/
def erase : Term → BWI.Term
  | .B => .B
  | .W => .W
  | .I => .I
  | .var _ => .x
  | .app a b => .app (erase a) (erase b)

/-- x に名前 v を付ける。 -/
def lab (v : Nat) : BWI.Term → Term
  | .B => .B
  | .W => .W
  | .I => .I
  | .x => .var v
  | .app a b => .app (lab v a) (lab v b)

theorem erase_lab (v : Nat) (t : BWI.Term) : erase (lab v t) = t := by
  induction t <;> simp_all [erase, lab]

theorem count_lab (u v : Nat) (t : BWI.Term) :
    count u (lab v t) = if u = v then BWI.count t else 0 := by
  induction t with
  | app a b ia ib => simp only [lab, count, BWI.count, ia, ib]; split <;> rfl
  | _ => simp [lab, count, BWI.count]

theorem lab_step (v : Nat) {a b : BWI.Term} (h : BWI.Step a b) :
    Step (lab v a) (lab v b) := by
  induction h with
  | b => exact .b
  | w => exact .w
  | i => exact .i
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem lab_red (v : Nat) {a b : BWI.Term} (h : BWI.Red a b) :
    Red (lab v a) (lab v b) := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih (lab_step v st)

theorem erase_step {a b : Term} (h : Step a b) : BWI.Step (erase a) (erase b) := by
  induction h with
  | b => exact .b
  | w => exact .w
  | i => exact .i
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem erase_red {a b : Term} (h : Red a b) : BWI.Red (erase a) (erase b) := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih (erase_step st)

theorem erase_app {a : Term} {s t : BWI.Term} (h : erase a = .app s t) :
    ∃ a1 a2, a = .app a1 a2 ∧ erase a1 = s ∧ erase a2 = t := by
  cases a <;> simp [erase] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

/-- 簡約は改名と可換。消した後の一段は、消す前の一段に持ち上がる。 -/
theorem lift_step {e w : BWI.Term} (h : BWI.Step e w) :
    ∀ a : Term, erase a = e → ∃ b, Step a b ∧ erase b = w := by
  induction h with
  | b =>
    intro a he
    obtain ⟨a1, c', rfl, h1, rfl⟩ := erase_app he
    obtain ⟨a2, v', rfl, h2, rfl⟩ := erase_app h1
    obtain ⟨a3, u', rfl, h3, rfl⟩ := erase_app h2
    cases a3 <;> simp [erase] at h3
    exact ⟨.app u' (.app v' c'), .b, rfl⟩
  | w =>
    intro a he
    obtain ⟨a1, c', rfl, h1, rfl⟩ := erase_app he
    obtain ⟨a2, v', rfl, h2, rfl⟩ := erase_app h1
    cases a2 <;> simp [erase] at h2
    exact ⟨.app (.app v' c') c', .w, rfl⟩
  | i =>
    intro a he
    obtain ⟨a1, c', rfl, h1, rfl⟩ := erase_app he
    cases a1 <;> simp [erase] at h1
    exact ⟨c', .i, rfl⟩
  | left _ ih =>
    intro a he
    obtain ⟨a1, a2, rfl, h1, rfl⟩ := erase_app he
    obtain ⟨b1, s1, rfl⟩ := ih a1 h1
    exact ⟨.app b1 a2, .left s1, rfl⟩
  | right _ ih =>
    intro a he
    obtain ⟨a1, a2, rfl, rfl, h2⟩ := erase_app he
    obtain ⟨b2, s2, rfl⟩ := ih a2 h2
    exact ⟨.app a1 b2, .right s2, rfl⟩

theorem lift_red {e w : BWI.Term} (h : BWI.Red e w) :
    ∀ a : Term, erase a = e → ∃ b, Red a b ∧ erase b = w := by
  induction h with
  | refl => intro a he; exact ⟨a, .refl _, he⟩
  | tail _ st ih =>
    intro a he
    obtain ⟨b, hb, eb⟩ := ih a he
    obtain ⟨c, sc, ec⟩ := lift_step st b eb
    exact ⟨c, .tail hb sc, ec⟩

theorem erase_fill_congr (E : Context) {a b : Term} (h : erase a = erase b) :
    erase (E.fill a) = erase (E.fill b) := by
  induction E with
  | hole => exact h
  | right c E ih => simp [Context.fill, erase, ih]

theorem erase_fill_red (E : Context) {a b : Term}
    (h : BWI.Red (erase a) (erase b)) :
    BWI.Red (erase (E.fill a)) (erase (E.fill b)) := by
  induction E with
  | hole => exact h
  | right c E ih => exact ih.right _

theorem erase_fill_count (E : Context) (a : Term) :
    BWI.count (erase a) ≤ BWI.count (erase (E.fill a)) := by
  induction E with
  | hole => exact Nat.le_refl _
  | right c E ih => simp only [Context.fill, erase, BWI.count]; omega

/-- 変数が q（0）と p（2）だけなら、消した後の x の個数は両者の和。 -/
theorem erase_count {t : Term} (h : ∀ v, v ≠ 0 → v ≠ 2 → count v t = 0) :
    BWI.count (erase t) = count 0 t + count 2 t := by
  induction t with
  | app a b ia ib =>
    have ha : ∀ v, v ≠ 0 → v ≠ 2 → count v a = 0 := fun v h0 h2 => by
      have := h v h0 h2; simp only [count] at this; omega
    have hb : ∀ v, v ≠ 0 → v ≠ 2 → count v b = 0 := fun v h0 h2 => by
      have := h v h0 h2; simp only [count] at this; omega
    simp only [erase, BWI.count, count, ia ha, ib hb]; omega
  | var n =>
    by_cases h0 : n = 0
    · subst h0; simp [erase, BWI.count, count]
    · by_cases h2 : n = 2
      · subst h2; simp [erase, BWI.count, count]
      · have := h n h0 h2; simp [count] at this
  | _ => simp [erase, BWI.count, count]

/-! ## 3d. 終点の判定 -/

/-- 射影が Σ*pz の形で、実際の項が x で始まる適用なら、射影は pz。 -/
theorem endpoint {D : Context} {Q : Term} {r : BWI.Term}
    (hD : TailForm [2, 1] (D.fill (.var 1)))
    (he : erase (D.fill Q) = .app .x r) :
    D = .right (.var 2) .hole ∧ erase Q = r := by
  obtain ⟨cs, hcs, e⟩ := hD
  cases D with
  | hole =>
    have := congrArg List.length e
    simp [Context.fill, leaves] at this
  | right a D' =>
    simp only [Context.fill, erase, BWI.Term.app.injEq] at he
    obtain ⟨ha, hq⟩ := he
    cases a <;> simp [erase] at ha
    rename_i n
    simp only [Context.fill, leaves, List.map_cons, List.map_nil] at e
    cases cs with
    | cons c cs =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      have := hcs c (by simp)
      rw [← e.1] at this
      exact absurd this not_const_var
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq,
        Term.var.injEq] at e
      obtain ⟨rfl, e⟩ := e
      cases D' with
      | hole => exact ⟨rfl, hq⟩
      | right a' D'' =>
        have := congrArg List.length e
        simp only [Context.fill, leaves, List.length_append, List.length_cons,
          List.length_nil] at this
        have := leaves_length_pos a'
        have := leaves_length_pos (D''.fill (.var 1))
        omega

/-! ## 3e. 主命題と主定理 -/

/-- **主命題**。wd(T) ∈ Σ*x、T →* xR、c_x(R) = 1 なら、
    R のどの簡約先も x を2個以上含まない。
    T は `BWI.Term` で、`lab 2 T` は x に名前 p = 2 を付けた項。 -/
theorem main_proposition {T R P : BWI.Term} (hT : TailForm [2] (lab 2 T))
    (h : BWI.Red T (.app .x R)) (hr : BWI.count R = 1) (hp : BWI.Red R P) :
    BWI.count P ≤ 1 := by
  -- 複製点まで: 不変量（X = x）と複製点での分解
  have h0 : Red (lab 2 T) (lab 2 (.app .x R)) := lab_red 2 h
  obtain ⟨c0, z0⟩ := tailOne_count hT
  have c1 : count 2 (lab 2 (.app .x R)) = 2 := by simp [count_lab, BWI.count, hr]
  obtain ⟨u, u', hu, cu, st, cu', rest⟩ := first_increase h0 c0 c1
  have tu : TailForm [2] u := tail_invariant_red hT hu (fun v => by
    by_cases hv : v = 2
    · subst hv; omega
    · rw [red_zero hu (z0 v hv)]; exact Nat.zero_le _)
  obtain ⟨E, U, V, hE, hU, hV, rfl, rfl⟩ := split_at_duplication tu st cu'
  obtain ⟨cV, zV⟩ := tailOne_count hV
  have eV : BWI.count (erase V) = 1 := by
    rw [erase_count (fun v _ h2 => zV v h2), zV 0 (by decide), cV]
  -- 射影 S₀ = E[U V(p) z] と右のコピー Q₀ = V(q) への持ち上げ
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = comp E (.right (.app U V) .hole) := ⟨_, rfl⟩
  have fC0 : ∀ t, C0.fill t = E.fill (.app (.app U V) t) := fun t => by
    rw [hC0, comp_fill]; rfl
  have gC0 : Good C0 := by
    rw [hC0]
    refine good_comp (good_of_noVar hE) ⟨⟨?_, ?_⟩, trivial⟩
    · simp [count, hU 0, zV 0 (by decide)]
    · simp [count, hU 1, zV 1 (by decide)]
  have cC0 : ∀ v t, count v (C0.fill t) = count v V + count v t := fun v t => by
    rw [fC0, count_fill_noVar hE]; simp [count, hU v]
  obtain ⟨Q0, hQ0⟩ : ∃ Q0, Q0 = lab 0 (erase V) := ⟨_, rfl⟩
  have eQ0 : erase Q0 = erase V := by rw [hQ0, erase_lab]
  have cQ0 : ∀ v, count v Q0 = if v = 0 then 1 else 0 := fun v => by
    rw [hQ0, count_lab, eV]
  have e0 : erase (E.fill (.app (.app U V) V)) = erase (C0.fill Q0) := by
    rw [fC0]
    exact erase_fill_congr E (by simp [erase, eQ0])
  have r1 : BWI.Red (erase (C0.fill Q0)) (.app .x R) := by
    have := erase_red rest
    rwa [erase_lab, e0] at this
  obtain ⟨w', hw', ew'⟩ := lift_red r1 _ rfl
  -- w' での出現数: p と q が1個ずつ、他は0個
  have s0 : count 0 (C0.fill Q0) = 1 := by
    rw [cC0, cQ0, zV 0 (by decide)]; rfl
  have s2 : count 2 (C0.fill Q0) = 1 := by
    rw [cC0, cQ0, cV]; rfl
  have sv : ∀ v, v ≠ 0 → v ≠ 2 → count v (C0.fill Q0) = 0 := fun v h0 h2 => by
    rw [cC0, cQ0, zV v h2]; simp [h0]
  have wv : ∀ v, v ≠ 0 → v ≠ 2 → count v w' = 0 := fun v h0 h2 =>
    red_zero hw' (sv v h0 h2)
  have wsum : count 0 w' + count 2 w' = 2 := by
    rw [← erase_count wv, ew']; simp [BWI.count, hr]
  have m0 := hw'.mono 0
  have m2 := hw'.mono 2
  -- 一般化した分離補題
  obtain ⟨D, R', gD, cR', rfl, outer, inner⟩ :=
    separation C0 gC0 Q0 (by rw [cQ0]; rfl) hw' (by omega)
  -- 終点: 不変量（X = pz）で射影が pz と決まる
  have tC0 : TailForm [2, 1] (C0.fill (.var 1)) := by
    rw [fC0]
    apply tail_fill hE
    obtain ⟨cs, hcs, e⟩ := hV
    refine ⟨leaves U ++ cs, ?_, by simp [leaves, e]⟩
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact consts_of_count_zero hU c hc
    · exact hcs c hc
  have tD : TailForm [2, 1] (D.fill (.var 1)) := by
    apply tail_invariant_red tC0 outer
    intro v
    rw [cC0]
    by_cases h1 : v = 1
    · subst h1; rw [fill_count_z D gD]; exact Nat.le_add_left _ _
    · have le : count v (D.fill (.var 1)) ≤ count v (D.fill R') :=
        count_fill_le D v (by simp [count, h1])
      by_cases h0 : v = 0
      · subst h0; rw [fill_count D gD]; simp [count]
      · by_cases h2 : v = 2
        · subst h2; omega
        · have := wv v h0 h2; omega
  obtain ⟨rfl, eR⟩ := endpoint tD ew'
  -- 合流性と出現数の単調性
  have outer' : BWI.Red (erase (C0.fill (.var 1))) (.app .x .x) := erase_red outer
  have inner' : BWI.Red (erase V) R := by
    have := erase_red inner
    rwa [eQ0, eR] at this
  have other : BWI.Red (erase (C0.fill (.var 1)))
      (erase (E.fill (.app (.app U (lab 2 P)) (.var 1)))) := by
    rw [fC0]
    apply erase_fill_red
    simp only [erase, erase_lab]
    exact BWI.Red.left (BWI.Red.right (inner'.trans hp) _) _
  obtain ⟨d, hd, hd'⟩ := BWI.confluence outer' other
  rw [BWI.xx_normal hd] at hd'
  have hm := hd'.mono
  have lo := erase_fill_count E (.app (.app U (lab 2 P)) (.var 1))
  simp only [erase, erase_lab, BWI.count] at lo hm
  omega

theorem closed_lab_tail {F : BWI.Term} (closed : BWI.Closed F) (v : Nat) :
    TailForm [v] (lab v (.app F .x)) :=
  ⟨leaves (lab v F),
    consts_of_count_zero (fun u => by
      rw [count_lab, show BWI.count F = 0 from closed]; simp),
    by simp [lab, leaves]⟩

end Layered

/-! ## 主定理

  以下の2つの定理の文面は BWI.lean の `no_turing_fpc`・`not_exists_turing_fpc` と同じ。 -/
namespace Layered
open BWI BWI.Term

theorem no_turing_fpc (F : Term) (closed : Closed F) :
    ¬ Red (F ⬝ x) (x ⬝ (F ⬝ x)) := by
  intro h
  have hF : count F = 0 := closed
  have hc : count (F ⬝ x) = 1 := by simp [count, hF]
  have := main_proposition (closed_lab_tail closed 2) h hc h
  simp [count, hF] at this

theorem not_exists_turing_fpc : ¬ ∃ F : Term, Closed F ∧ Red (F ⬝ x) (x ⬝ (F ⬝ x)) := by
  rintro ⟨F, closed, h⟩
  exact no_turing_fpc F closed h

/-- 2つのモジュールの主定理は同じ命題である（型が一致しなければ通らない）。 -/
example : @Layered.no_turing_fpc = @BWI.no_turing_fpc := rfl
example : Layered.not_exists_turing_fpc = BWI.not_exists_turing_fpc := rfl

#print axioms Layered.tail_invariant
#print axioms Layered.separation
#print axioms Layered.main_proposition
#print axioms Layered.no_turing_fpc
#print axioms Layered.not_exists_turing_fpc
end Layered
