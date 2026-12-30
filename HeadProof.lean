import Layered

/-! # 頭部簡約による、BWI の Turing 型不動点コンビネータの非存在

  1. 頭部簡約への分解 `factorization`: t →* v N₁…N_m なら t →h* v M₁…M_m、M_i →* N_i
  2. 複製の段 `dup_step`: 頭部簡約で x が2個になる段は W U V B⃗ → U V V B⃗
  3. 複製された右側の項は頭に現れない `lift_hstep`: 葉列が Σ*p z… なら、z へ何を代入しても頭部簡約の段は変わらない
  4. 主命題 `main_head` と主定理 `not_exists_turing_fpc`

  変数の名前: x = 2、z = 1（右のコピーの位置）、y = 3（余分な引数）。左右のコピーに別の名前は付けない。
  主定理では余分な引数は0個。k 個の場合は βη 版で使う。
  `Layered` から使うのは、葉列と出現数の定義、変数が末尾に並ぶ性質、改名の道具だけで、
  分離補題（`separation_step`・`separation`）と右枝の文脈 `Context` は使わない。 -/
set_option linter.unusedSimpArgs false
namespace HeadProof
open MultiVar Layered

/-! ## 0. 頭部簡約 -/

/-- 頭部簡約の一段。根の redex か、関数の側をたどった先の redex だけを縮約する。 -/
inductive HStep : Term → Term → Prop
  | b : HStep (.app (.app (.app .B a) b) c) (.app a (.app b c))
  | w : HStep (.app (.app .W a) b) (.app (.app a b) b)
  | i : HStep (.app .I a) a
  | left {a a' : Term} (c : Term) : HStep a a' → HStep (.app a c) (.app a' c)

inductive HRed : Term → Term → Prop
  | refl (a) : HRed a a
  | tail {a b c : Term} : HRed a b → HStep b c → HRed a c

theorem HStep.step {a b : Term} (h : HStep a b) : Step a b := by
  induction h with
  | b => exact .b
  | w => exact .w
  | i => exact .i
  | left _ _ ih => exact .left ih

theorem HRed.red {a b : Term} (h : HRed a b) : Red a b := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih st.step

theorem HRed.trans {a b c : Term} (h : HRed a b) (k : HRed b c) : HRed a c := by
  induction k with
  | refl => exact h
  | tail _ st ih => exact .tail ih st

theorem HRed.left {a b : Term} (h : HRed a b) (c : Term) : HRed (.app a c) (.app b c) := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih (.left _ st)

theorem red_trans {a b c : Term} (h : Red a b) (k : Red b c) : Red a c := by
  induction k with
  | refl => exact h
  | tail _ st ih => exact .tail ih st

theorem red_app {a a' b b' : Term} (h : Red a a') (k : Red b b') :
    Red (.app a b) (.app a' b') := by
  have h1 : Red (.app a b) (.app a' b) := by
    induction h with
    | refl => exact .refl _
    | tail _ st ih => exact .tail ih (.left st)
  refine red_trans h1 ?_
  clear h1 h
  induction k with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih (.right st)

/-- h A₁ … A_m。 -/
def capps (h : Term) (As : List Term) : Term := As.foldl .app h

theorem capps_snoc (h : Term) (As : List Term) (A : Term) :
    capps h (As ++ [A]) = .app (capps h As) A := by simp [capps]

theorem snoc_cases {α} (l : List α) : l = [] ∨ ∃ l' a, l = l' ++ [a] := by
  rcases List.eq_nil_or_concat l with h | ⟨l', a, h⟩
  · exact .inl h
  · exact .inr ⟨l', a, by simpa using h⟩

/-! ## 1. 頭部簡約への分解 -/

/-- 標準的な簡約: 頭部簡約のあとで、関数の側と引数の側へ降りる。 -/
inductive St : Term → Term → Prop
  | refl (a) : St a a
  | app {a a' b b' : Term} : St a a' → St b b' → St (.app a b) (.app a' b')
  | head {a b c : Term} : HStep a b → St b c → St a c

theorem St.prepend {a b c : Term} (h : HRed a b) (k : St b c) : St a c := by
  induction h with
  | refl => exact k
  | tail _ st ih => exact ih (.head st k)

theorem St.app_inv {a t : Term} (h : St a t) : ∀ {b c}, t = .app b c →
    ∃ u v, HRed a (.app u v) ∧ St u b ∧ St v c := by
  induction h with
  | refl => intro b c e; subst e; exact ⟨b, c, .refl _, .refl _, .refl _⟩
  | app h k => intro b c e; cases e; exact ⟨_, _, .refl _, h, k⟩
  | head st _ ih =>
    intro b c e
    obtain ⟨u, v, hu, hb, hc⟩ := ih e
    exact ⟨u, v, (HRed.tail (.refl _) st).trans hu, hb, hc⟩

theorem St.atom_inv {a t : Term} (h : St a t) : (∀ b c, t ≠ .app b c) → HRed a t := by
  induction h with
  | refl => intro _; exact .refl _
  | app => intro ht; exact absurd rfl (ht _ _)
  | head st _ ih => intro ht; exact (HRed.tail (.refl _) st).trans (ih ht)

theorem St.red {a b : Term} (h : St a b) : Red a b := by
  induction h with
  | refl => exact .refl _
  | app _ _ ih ik => exact red_app ih ik
  | head st _ ih => exact red_trans (.tail (.refl _) st.step) ih

theorem St.append {b c : Term} (st : Step b c) : ∀ {a}, St a b → St a c := by
  induction st with
  | b =>
    intro a h
    obtain ⟨u1, w, h1, k1, hc⟩ := h.app_inv rfl
    obtain ⟨u2, v, h2, k2, hb⟩ := k1.app_inv rfl
    obtain ⟨u3, u, h3, k3, ha⟩ := k2.app_inv rfl
    have hB := k3.atom_inv (by simp)
    refine .prepend (h1.trans ((h2.trans ((h3.trans (hB.left _)).left _)).left _)) ?_
    exact .head .b (.app ha (.app hb hc))
  | w =>
    intro a h
    obtain ⟨u1, v, h1, k1, hb⟩ := h.app_inv rfl
    obtain ⟨u2, u, h2, k2, ha⟩ := k1.app_inv rfl
    have hW := k2.atom_inv (by simp)
    refine .prepend (h1.trans ((h2.trans (hW.left _)).left _)) ?_
    exact .head .w (.app (.app ha hb) hb)
  | i =>
    intro a h
    obtain ⟨u1, v, h1, k1, ha⟩ := h.app_inv rfl
    have hI := k1.atom_inv (by simp)
    exact .prepend (h1.trans (hI.left _)) (.head .i ha)
  | left _ ih =>
    intro a h
    obtain ⟨u, v, hu, hb, hc⟩ := h.app_inv rfl
    exact .prepend hu (.app (ih hb) hc)
  | right _ ih =>
    intro a h
    obtain ⟨u, v, hu, hb, hc⟩ := h.app_inv rfl
    exact .prepend hu (.app hb (ih hc))

theorem st_of_red {a b : Term} (h : Red a b) : St a b := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .append st ih

/-- **頭部簡約への分解**（引数が1個の場合）。主定理にはこれで足りる。 -/
theorem factorization {t N : Term} {v : Nat} (h : Red t (.app (.var v) N)) :
    ∃ M, HRed t (.app (.var v) M) ∧ Red M N := by
  obtain ⟨u, M, hu, hv, hM⟩ := (st_of_red h).app_inv rfl
  exact ⟨M, hu.trans ((hv.atom_inv (by simp)).left _), hM.red⟩

/-! ## 2. 複製の段 -/

theorem count_leaves (v : Nat) (t : Term) : count v t = (leaves t).count (.var v) := by
  induction t with
  | app a b ia ib => simp [count, leaves, ia, ib]
  | var n =>
    by_cases h : v = n
    · subst h; simp [count, leaves]
    · simp [count, leaves, h, Ne.symm h]
  | _ => simp [count, leaves]

theorem tail_count {X : List Nat} {t : Term} (h : TailForm X t) (v : Nat) :
    count v t = X.count v := by
  obtain ⟨cs, hcs, e⟩ := h
  have h0 : cs.count (.var v) = 0 :=
    List.count_eq_zero.2 (fun hm => not_const_var (hcs _ hm))
  rw [count_leaves, e, List.count_append, h0, Nat.zero_add]
  clear e h0
  induction X with
  | nil => rfl
  | cons a X ih => simp [List.count_cons, ih]

/-- 適用の葉列を、左右の項の葉列に分ける。 -/
theorem tail_app_split {X : List Nat} {a b : Term} (h : TailForm X (.app a b)) :
    ∃ X1 X2, X = X1 ++ X2 ∧ TailForm X1 a ∧ TailForm X2 b ∧
      (X1 = [] ∨ leaves b = X2.map Term.var) := by
  obtain ⟨cs, hcs, e⟩ := h
  simp only [leaves] at e
  rcases List.append_eq_append_iff.1 e with ⟨m, e1, e2⟩ | ⟨m, e1, e2⟩
  · exact ⟨[], X, rfl, ⟨leaves a, fun c h => hcs c (by rw [e1]; simp [h]), by simp⟩,
      ⟨m, fun c h => hcs c (by rw [e1]; simp [h]), e2⟩, .inl rfl⟩
  · obtain ⟨X1, X2, rfl, rfl, e3⟩ := List.map_eq_append_iff.1 e2
    exact ⟨X1, X2, rfl, ⟨cs, hcs, e1⟩, ⟨[], by simp, by simp [e3]⟩, .inr e3.symm⟩

/-- 出現数が 1 から 2 になる最初の段。 -/
theorem first_increase {t a : Term} {v : Nat} (h : HRed t a)
    (ht : count v t = 1) (ha : count v a = 2) :
    ∃ u u', HRed t u ∧ count v u = 1 ∧ HStep u u' ∧ count v u' = 2 ∧ HRed u' a := by
  induction h with
  | refl => omega
  | @tail b c red st ih =>
    by_cases hb : count v b = 2
    · obtain ⟨u, u', h1, h2, h3, h4, h5⟩ := ih hb
      exact ⟨u, u', h1, h2, h3, h4, .tail h5 st⟩
    · have := red.red.mono v
      have := st.step.mono v
      exact ⟨b, c, red, by omega, st, ha, .refl _⟩

/-- **複製の段**。wd(u) ∈ Σ*xY の項が頭部簡約の一段で x を2個にし、ほかの変数を増やさないなら、
    その段は W U V B⃗ → U V V B⃗ で、wd(V) ∈ Σ*x。右のコピーを z に替えた項の葉列は Σ*x z Y。 -/
theorem dup_step {u u' : Term} (h : HStep u u') : ∀ {Y : List Nat}, 2 ∉ Y →
    TailForm (2 :: Y) u → count 2 u' = 2 → (∀ v, v ≠ 2 → count v u' ≤ count v u) →
    ∃ (U V : Term) (Bs : List Term), u' = capps (.app (.app U V) V) Bs ∧
      TailForm [2] V ∧ TailForm (2 :: 1 :: Y) (capps (.app (.app U V) (.var 1)) Bs) := by
  have c2 : ∀ {Y : List Nat} {t : Term}, 2 ∉ Y → TailForm (2 :: Y) t → count 2 t = 1 := by
    intro Y t hY ht
    rw [tail_count ht]; simp [List.count_eq_zero.2 hY]
  induction h with
  | b => intro Y hY ht hc _; have := c2 hY ht; simp only [count] at this hc; omega
  | i => intro Y hY ht hc _; have := c2 hY ht; simp only [count] at this hc; omega
  | @w a b =>
    intro Y hY ht hc hv
    have h2 := c2 hY ht
    simp only [count] at h2 hc hv
    obtain ⟨X1, X2, e, ha, hb, _⟩ := tail_app_split ht
    cases X1 with
    | cons v X1 =>
      simp only [List.cons_append, List.cons.injEq] at e
      have := tail_count ha 2
      rw [← e.1] at this
      simp [count] at this
      omega
    | nil =>
      simp only [List.nil_append] at e
      subst e
      have hYn : Y = [] := by
        cases Y with
        | nil => rfl
        | cons v Y =>
          have hne : v ≠ 2 := fun h => hY (by simp [h])
          have := hv v hne
          have hp : 0 < count v b := by
            rw [tail_count hb]; exact List.count_pos_iff.2 (by simp)
          omega
      subst hYn
      refine ⟨a, b, [], rfl, hb, ?_⟩
      obtain ⟨cs, hcs, eb⟩ := hb
      refine ⟨leaves a ++ cs, ?_, by simp [capps, leaves, eb]⟩
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact consts_of_count_zero (fun v => by
          have := tailForm_nil.1 ha v
          simp only [count] at this; omega) c hc
      · exact hcs c hc
  | @left a a' b st ih =>
    intro Y hY ht hc hv
    have h2 := c2 hY ht
    have hm := st.step.mono 2
    simp only [count] at h2 hc hv
    obtain ⟨X1, X2, e, ha, hb, hj⟩ := tail_app_split ht
    cases X1 with
    | nil =>
      have h0 : count 2 a = 0 := by rw [tail_count ha]; rfl
      have := st.step.zero h0
      omega
    | cons v X1 =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp only [List.mem_append, not_or] at hY
      have h2a := c2 hY.1 ha
      obtain ⟨U, V, Bs, rfl, tV, cs, hcs, eS⟩ := ih hY.1 ha (by omega)
        (fun v hv' => by have := hv v hv'; omega)
      have hj : leaves b = X2.map Term.var := by simpa using hj
      exact ⟨U, V, Bs ++ [b], by rw [capps_snoc], tV, cs, hcs, by
        rw [capps_snoc]; simp only [leaves, eS, hj]; simp⟩

/-! ## 3. 複製された右側の項は頭に現れない -/

/-- 最初の葉。 -/
def hd : Term → Term
  | .app a _ => hd a
  | t => t

/-- 変数 z = 1 に V を代入する。 -/
def psub (V : Term) : Term → Term
  | .var n => if n = 1 then V else .var n
  | .app a b => .app (psub V a) (psub V b)
  | t => t

theorem count_psub (V S : Term) {v : Nat} (hv : v ≠ 1) :
    count v (psub V S) = count v S + count 1 S * count v V := by
  induction S with
  | app a b ia ib => simp only [psub, count, ia, ib, Nat.add_mul]; omega
  | var n =>
    by_cases h : n = 1
    · subst h; simp [psub, count, hv]
    · simp [psub, count, h, Ne.symm h]
  | _ => simp [psub, count]

theorem psub_id {V S : Term} (h : count 1 S = 0) : psub V S = S := by
  induction S with
  | app a b ia ib =>
    simp only [count, Nat.add_eq_zero_iff] at h
    simp [psub, ia h.1, ib h.2]
  | var n =>
    have : n ≠ 1 := by rintro rfl; simp [count] at h
    simp [psub, this]
  | _ => rfl

theorem psub_app {V S u v : Term} (hne : hd S ≠ .var 1) (h : psub V S = .app u v) :
    ∃ a b, S = .app a b ∧ hd a ≠ .var 1 ∧ psub V a = u ∧ psub V b = v := by
  cases S with
  | app a b => simp only [psub, Term.app.injEq] at h; exact ⟨a, b, rfl, hne, h.1, h.2⟩
  | var n =>
    have : n ≠ 1 := fun e => hne (by rw [e]; rfl)
    simp [psub, this] at h
  | _ => cases h

theorem psub_atom {V S c : Term} (hne : hd S ≠ .var 1) (hc : ∀ a b, c ≠ .app a b)
    (h : psub V S = c) : S = c := by
  cases S with
  | var n =>
    have : n ≠ 1 := fun e => hne (by rw [e]; rfl)
    simpa only [psub, this, if_false] using h
  | app a b => exact absurd h.symm (hc _ _)
  | _ => exact h

/-- **複製された右側の項は頭に現れない**。S の最初の葉が z でなければ、S[z:=V] の頭部簡約の一段は、
    S の頭部簡約の一段に V を代入したもの。 -/
theorem lift_hstep {V e w : Term} (h : HStep e w) : ∀ {S}, hd S ≠ .var 1 → psub V S = e →
    ∃ S', HStep S S' ∧ w = psub V S' := by
  induction h with
  | b =>
    intro S hS e
    obtain ⟨a1, c, rfl, h1, e1, rfl⟩ := psub_app hS e
    obtain ⟨a2, b, rfl, h2, e2, rfl⟩ := psub_app h1 e1
    obtain ⟨a3, a, rfl, h3, e3, rfl⟩ := psub_app h2 e2
    cases psub_atom h3 (by simp) e3
    exact ⟨_, .b, rfl⟩
  | w =>
    intro S hS e
    obtain ⟨a1, b, rfl, h1, e1, rfl⟩ := psub_app hS e
    obtain ⟨a2, a, rfl, h2, e2, rfl⟩ := psub_app h1 e1
    cases psub_atom h2 (by simp) e2
    exact ⟨_, .w, rfl⟩
  | i =>
    intro S hS e
    obtain ⟨a1, a, rfl, h1, e1, rfl⟩ := psub_app hS e
    cases psub_atom h1 (by simp) e1
    exact ⟨_, .i, rfl⟩
  | left c _ ih =>
    intro S hS e
    obtain ⟨a, b, rfl, h1, e1, rfl⟩ := psub_app hS e
    obtain ⟨a', st, rfl⟩ := ih h1 e1
    exact ⟨.app a' b, .left _ st, rfl⟩

/-- 最初の葉は葉列の先頭。 -/
theorem leaves_hd (t : Term) : ∃ l, leaves t = hd t :: l := by
  induction t with
  | app a b ia _ => obtain ⟨l, e⟩ := ia; exact ⟨l ++ leaves b, by simp [leaves, hd, e]⟩
  | _ => exact ⟨[], rfl⟩

/-- 葉列が Σ*x… の項の最初の葉は、定数か x で、z ではない。 -/
theorem hd_ne_z {X : List Nat} {t : Term} (h : TailForm (2 :: X) t) : hd t ≠ .var 1 := by
  obtain ⟨cs, hcs, e⟩ := h
  obtain ⟨l, el⟩ := leaves_hd t
  rw [el] at e
  cases cs with
  | nil => simp only [List.nil_append, List.map_cons, List.cons.injEq] at e; rw [e.1]; simp
  | cons c cs =>
    simp only [List.cons_append, List.cons.injEq] at e
    intro h
    rw [e.1] at h
    exact not_const_var (h ▸ hcs c (by simp))

/-- 射影の簡約列。実際の項 S[z:=V] の x が2個を超えず、y も増えないなら、
    頭部簡約の列はすべて S の側で起こり、葉列 Σ*x z y^k が保たれる。 -/
theorem lift_hred {V S0 w : Term} {k : Nat} (h : HRed (psub V S0) w)
    (hS : TailForm (2 :: 1 :: List.replicate k 3) S0) (hV : count 2 V = 1)
    (b2 : count 2 w ≤ 2) (b3 : count 3 w ≤ k) :
    ∃ S, HRed S0 S ∧ w = psub V S ∧ TailForm (2 :: 1 :: List.replicate k 3) S := by
  induction h with
  | refl => exact ⟨S0, .refl _, rfl, hS⟩
  | @tail m w _ st ih =>
    have m2 := st.step.mono 2
    have m3 := st.step.mono 3
    obtain ⟨S, rS, rfl, tS⟩ := ih (by omega) (by omega)
    obtain ⟨S', hs, rfl⟩ := lift_hstep st (hd_ne_z tS) rfl
    refine ⟨S', .tail rS hs, rfl, tail_invariant tS hs.step ?_⟩
    rw [count_psub _ _ (by decide)] at b2 b3
    rw [hV] at b2
    have c1 : count 1 S = 1 := by
      rw [tail_count tS]; simp [List.count_replicate, List.count_cons]
    have c2 : count 2 S = 1 := by
      rw [tail_count tS]; simp [List.count_replicate, List.count_cons]
    have c3 : count 3 S = k := by
      rw [tail_count tS]; simp [List.count_replicate, List.count_cons]
    have s1 := hs.step.mono 1
    have s2 := hs.step.mono 2
    intro v
    by_cases h1 : v = 1
    · subst h1; omega
    · by_cases h2 : v = 2
      · subst h2; omega
      · by_cases h3 : v = 3
        · subst h3; omega
        · have : count v S = 0 := by
            rw [tail_count tS]
            simp [List.count_replicate, List.count_cons, Ne.symm h1, Ne.symm h2, Ne.symm h3]
          rw [hs.step.zero this]; exact Nat.zero_le _

/-! ## 4. 主命題 -/

theorem leaves_capps (h : Term) (As : List Term) :
    leaves (capps h As) = leaves h ++ As.flatMap leaves := by
  induction As generalizing h with
  | nil => simp [capps]
  | cons A As ih =>
    have := ih (.app h A)
    simp only [leaves] at this
    simpa [capps] using this

/-- 終点の形。S[z:=V] = x N₁…N_m なら、S も x A₁…A_m の形。 -/
theorem spine_inv {V : Term} (n : Nat) : ∀ {S : Term} {Ns : List Term}, Ns.length = n →
    hd S ≠ .var 1 → psub V S = capps (.var 2) Ns →
    ∃ As, S = capps (.var 2) As ∧ As.map (psub V) = Ns := by
  induction n with
  | zero =>
    intro S Ns hn hS e
    cases Ns with
    | cons => cases hn
    | nil => exact ⟨[], psub_atom hS (by simp [capps]) e, rfl⟩
  | succ n ih =>
    intro S Ns hn hS e
    rcases snoc_cases Ns with rfl | ⟨Ns, N, rfl⟩
    · cases hn
    · rw [capps_snoc] at e
      obtain ⟨a, b, rfl, ha, ea, eb⟩ := psub_app hS e
      obtain ⟨As, rfl, eAs⟩ := ih (by simpa using hn) ha ea
      exact ⟨As ++ [b], by rw [capps_snoc], by simp [eAs, eb]⟩

theorem length_flatMap_leaves (As : List Term) : As.length ≤ (As.flatMap leaves).length := by
  induction As with
  | nil => exact Nat.le_refl _
  | cons A As ih =>
    have := leaves_length_pos A
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

/-- **終点の同定**。引数の個数と葉の個数がどちらも k+1 なので、最初の引数は z そのもの。 -/
theorem endpoint {V S N : Term} {Rs : List Term} {k : Nat} (hk : Rs.length = k)
    (hS : leaves S = .var 2 :: .var 1 :: List.replicate k (.var 3))
    (e : psub V S = capps (.var 2) (N :: Rs)) : V = N := by
  have hd1 : hd S ≠ .var 1 := by
    obtain ⟨l, el⟩ := leaves_hd S
    rw [hS] at el
    simp only [List.cons.injEq] at el
    rw [← el.1]; simp
  obtain ⟨As, rfl, eA⟩ := spine_inv (V := V) (S := S) _ rfl hd1 e
  cases As with
  | nil => cases eA
  | cons A As =>
    simp only [List.map_cons, List.cons.injEq] at eA
    have hl : As.length = k := by rw [← hk, ← eA.2]; simp
    rw [leaves_capps] at hS
    simp only [leaves, List.flatMap_cons, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at hS
    have h1 := congrArg List.length hS
    have h2 := length_flatMap_leaves As
    simp only [List.length_append, List.length_cons, List.length_replicate] at h1
    have h3 := leaves_length_pos A
    have hA : A = .var 1 := by
      cases A with
      | app a b =>
        have := leaves_length_pos a
        have := leaves_length_pos b
        simp only [leaves, List.length_append] at h1
        omega
      | _ => simp only [leaves, List.cons_append, List.cons.injEq] at hS; exact hS.1
    subst hA
    simpa [psub] using eA.1

/-- **主命題**。wd(T) ∈ Σ*x y^k の項が、頭部簡約で x N R₁…R_k に達し、N が x をちょうど1個、
    R_i が x を含まず、y が増えていないとする。このとき閉項 U と引数 B⃗ があって、
    右のコピーを z に替えた項 S₀ = U N z B⃗ は、変数だけの項 S（葉列 x z y^k）へ簡約される。 -/
theorem main_head {T N : Term} {Rs : List Term} {k : Nat}
    (hT : TailForm (2 :: List.replicate k 3) T)
    (h : HRed T (capps (.var 2) (N :: Rs))) (hk : Rs.length = k)
    (ce : count 2 (capps (.var 2) (N :: Rs)) = 2)
    (c3 : count 3 (capps (.var 2) (N :: Rs)) ≤ k) :
    ∃ (U : Term) (Bs : List Term) (S : Term),
      Red (capps (.app (.app U N) (.var 1)) Bs) S ∧
      leaves S = .var 2 :: .var 1 :: List.replicate k (.var 3) ∧
      TailForm (2 :: 1 :: List.replicate k 3) (capps (.app (.app U N) (.var 1)) Bs) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = capps (.var 2) (N :: Rs) := ⟨_, rfl⟩
  rw [← hZ] at h ce c3
  have T2 : count 2 T = 1 := by rw [tail_count hT]; simp [List.count_replicate]
  have T3 : count 3 T = k := by
    rw [tail_count hT]; simp [List.count_replicate, List.count_cons]
  have Tv : ∀ v, v ≠ 2 → v ≠ 3 → count v T = 0 := fun v h2 h3 => by
    rw [tail_count hT]
    simp [List.count_replicate, List.count_cons, Ne.symm h2, Ne.symm h3]
  obtain ⟨u, u', hu, cu, st, cu', rest⟩ := first_increase h T2 ce
  have m1 := hu.red.mono 3
  have m2 := st.step.mono 3
  have m3 := rest.red.mono 3
  have tu : TailForm (2 :: List.replicate k 3) u := tail_invariant_red hT hu.red (fun v => by
    by_cases h2 : v = 2
    · subst h2; omega
    · by_cases h3 : v = 3
      · subst h3; omega
      · rw [red_zero hu.red (Tv v h2 h3)]; exact Nat.zero_le _)
  obtain ⟨U, V, Bs, rfl, tV, tS⟩ := dup_step st
    (by intro h; have := List.eq_of_mem_replicate h; omega) tu cu' (fun v h2 => by
      by_cases h3 : v = 3
      · subst h3; omega
      · rw [st.step.zero (red_zero hu.red (Tv v h2 h3))]; exact Nat.zero_le _)
  have cV : count 2 V = 1 := by rw [tail_count tV]; rfl
  -- 複製直後の項は S₀[z:=V]
  have z0 : count 1 (capps (.app (.app U V) V) Bs) = 0 :=
    st.step.zero (red_zero hu.red (Tv 1 (by decide) (by decide)))
  have e0 : psub V (capps (.app (.app U V) (.var 1)) Bs) = capps (.app (.app U V) V) Bs := by
    have key : ∀ (Bs : List Term) (g : Term), psub V (capps g Bs) =
        capps (psub V g) (Bs.map (psub V)) := by
      intro Bs
      induction Bs with
      | nil => intro g; rfl
      | cons A Bs ih => intro g; exact ih (.app g A)
    have cz : ∀ (Bs : List Term) (g : Term), count 1 (capps g Bs) = 0 →
        count 1 g = 0 ∧ ∀ A ∈ Bs, count 1 A = 0 := by
      intro Bs
      induction Bs with
      | nil => intro g h; exact ⟨h, by simp⟩
      | cons A Bs ih =>
        intro g h
        obtain ⟨h1, h2⟩ := ih (.app g A) h
        simp only [count, Nat.add_eq_zero_iff] at h1
        exact ⟨h1.1, by simpa [h1.2] using h2⟩
    obtain ⟨z1, z2⟩ := cz _ _ z0
    simp only [count, Nat.add_eq_zero_iff] at z1
    rw [key]
    have hB : Bs.map (psub V) = Bs :=
      (List.map_congr_left (fun A hA => psub_id (z2 A hA))).trans (List.map_id' Bs)
    rw [hB]
    simp [psub, psub_id z1.1.1, psub_id z1.1.2]
  rw [← e0] at rest
  obtain ⟨S, rS, eS, tS'⟩ := lift_hred rest tS cV (by omega) c3
  have lS : leaves S = .var 2 :: .var 1 :: List.replicate k (.var 3) := by
    obtain ⟨cs, hcs, e⟩ := tS'
    cases cs with
    | nil => simpa using e
    | cons c cs =>
      exfalso
      have hc := hcs c (by simp)
      have key : hd (psub V S) = hd S := by
        have := hd_ne_z ⟨_, hcs, e⟩
        clear eS rS e
        induction S with
        | app a b ia _ => exact ia this
        | var n =>
          have : n ≠ 1 := fun h => this (by rw [h]; rfl)
          simp [psub, this]
        | _ => rfl
      obtain ⟨l1, e1⟩ := leaves_hd S
      obtain ⟨l2, e2⟩ := leaves_hd (psub V S)
      have e3 : leaves Z = .var 2 :: (N :: Rs).flatMap leaves := by
        rw [hZ, leaves_capps]; rfl
      rw [key, ← eS, e3] at e2
      rw [e1] at e
      simp only [List.cons.injEq, List.cons_append] at e e2
      rw [← e.1, ← e2.1] at hc
      exact not_const_var hc
  have eV : V = N := endpoint hk lS (by rw [← eS, hZ])
  subst eV
  exact ⟨U, Bs, S, rS.red, lS, tS⟩

/-! ## 5. 主定理 -/

/-- 主命題の k = 0 の場合と合流性から: wd(T) ∈ Σ*x、T →h* x N、c_x(N) = 1 なら、
    N のどの簡約先も x を2個以上含まない。 -/
theorem tail_stable {T N P : BWI.Term} (hT : TailForm [2] (lab 2 T))
    (h : HRed (lab 2 T) (.app (.var 2) (lab 2 N))) (hN : BWI.count N = 1)
    (hp : BWI.Red N P) : BWI.count P ≤ 1 := by
  have cx : ∀ v t, count v (.app (.var 2) (lab 2 t)) =
      (if v = 2 then 1 else 0) + if v = 2 then BWI.count t else 0 := fun v t => by
    simp [count, count_lab]
  obtain ⟨U, Bs, S, rS, lS, tS⟩ := main_head (k := 0) (N := lab 2 N) (Rs := []) hT h rfl
    (by have := cx 2 N; simp [hN] at this; simpa [capps] using this)
    (by have := cx 3 N; simp at this; simp [capps, this])
  -- 葉列が Σ*x z なので、余分な引数はない
  have hBs : Bs = [] := by
    rcases snoc_cases Bs with rfl | ⟨Bs, A, rfl⟩
    · rfl
    · exfalso
      rw [capps_snoc] at tS
      obtain ⟨X1, X2, e, h1, h2, hj⟩ := tail_app_split tS
      have hz : 0 < count 1 (capps (.app (.app U (lab 2 N)) (.var 1)) Bs) := by
        have key : ∀ (Bs : List Term) (g : Term), count 1 g ≤ count 1 (capps g Bs) := by
          intro Bs
          induction Bs with
          | nil => intro g; exact Nat.le_refl _
          | cons A Bs ih =>
            intro g
            exact Nat.le_trans (by simp [count]) (ih (.app g A))
        have := key Bs (.app (.app U (lab 2 N)) (.var 1))
        simp only [count] at this
        exact Nat.lt_of_lt_of_le (by simp) this
      rw [tail_count h1] at hz
      match X1, e, hz with
      | [], _, hz => simp at hz
      | [a], e, hz =>
        simp only [List.replicate, List.cons_append, List.nil_append, List.cons.injEq] at e
        rw [← e.1] at hz; simp at hz
      | a :: b :: X1, e, _ =>
        simp only [List.replicate, List.cons_append, List.cons.injEq, List.nil_eq,
          List.append_eq_nil_iff] at e
        obtain ⟨-, -, -, rfl⟩ := e
        rcases hj with hj | hj
        · cases hj
        · exact leaves_ne_nil A (by simpa using hj)
  subst hBs
  have eS : erase S = .app .x .x := by
    cases S with
    | app a b =>
      simp only [leaves, List.replicate] at lS
      have hl := congrArg List.length lS
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      have ha := leaves_length_pos a
      have hb := leaves_length_pos b
      cases a with
      | app a a' =>
        have := leaves_length_pos a
        have := leaves_length_pos a'
        simp only [leaves, List.length_append] at hl ha
        omega
      | var n =>
        cases b with
        | app b b' =>
          have := leaves_length_pos b
          have := leaves_length_pos b'
          simp only [leaves, List.length_append, List.length_cons, List.length_nil] at hl
          omega
        | var m => rfl
        | _ => simp [leaves] at lS
      | _ => simp [leaves] at lS
    | _ => simp [leaves] at lS
  have r1 : BWI.Red (.app (.app (erase U) N) .x) (.app .x .x) := by
    have := erase_red rS
    rw [eS] at this
    simpa [capps, erase, erase_lab] using this
  have r2 : BWI.Red (.app (.app (erase U) N) .x) (.app (.app (erase U) P) .x) :=
    BWI.Red.left (BWI.Red.right hp _) _
  obtain ⟨d, hd, hd'⟩ := BWI.confluence r1 r2
  rw [BWI.xx_normal hd] at hd'
  have := hd'.mono
  simp only [BWI.count] at this
  omega

theorem lab_erase {t : Term} (h : ∀ v, v ≠ 2 → count v t = 0) : lab 2 (erase t) = t := by
  induction t with
  | app a b ia ib =>
    have ha : ∀ v, v ≠ 2 → count v a = 0 := fun v hv => by
      have := h v hv; simp only [count] at this; omega
    have hb : ∀ v, v ≠ 2 → count v b = 0 := fun v hv => by
      have := h v hv; simp only [count] at this; omega
    simp [erase, lab, ia ha, ib hb]
  | var n =>
    by_cases e : n = 2
    · subst e; rfl
    · have := h n e; simp [count] at this
  | _ => rfl

open BWI BWI.Term in
/-- **主定理**。文面は `BWI.no_turing_fpc` と同じ。 -/
theorem no_turing_fpc (F : BWI.Term) (closed : Closed F) :
    ¬ BWI.Red (F ⬝ x) (x ⬝ (F ⬝ x)) := by
  intro h
  have hF : BWI.count F = 0 := closed
  -- 頭部簡約への分解: Fx →h* xM、M →* Fx
  obtain ⟨M, hM, rM⟩ := factorization (v := 2) (lab_red 2 h)
  have Mv : ∀ v, v ≠ 2 → MultiVar.count v M = 0 := fun v hv => by
    have := red_zero hM.red (v := v) (by rw [count_lab]; simp [hv])
    simp only [MultiVar.count] at this; omega
  have eM := lab_erase Mv
  rw [← eM] at hM
  have rN : BWI.Red (erase M) (F ⬝ x) := by
    have := erase_red rM
    rwa [erase_lab] at this
  have cN : BWI.count (erase M) = 1 := by
    have h1 := rN.mono
    have h2 : BWI.count (erase M) ≠ 0 := fun h0 => by
      have : Closed (F ⬝ x) := by
        have key : ∀ {a b : BWI.Term}, BWI.Red a b → Closed a → Closed b := by
          intro a b r
          induction r with
          | refl => exact id
          | tail _ st ih => exact fun h => st.closed (ih h)
        exact key rN h0
      simp [Closed, BWI.count] at this
    simp only [BWI.count, hF] at h1
    omega
  -- M →* Fx →* x(Fx) は x を2個持つ
  have := tail_stable (closed_lab_tail closed 2) hM cN (rN.trans h)
  simp [BWI.count, hF] at this

open BWI BWI.Term in
theorem not_exists_turing_fpc : ¬ ∃ F : BWI.Term, Closed F ∧ BWI.Red (F ⬝ x) (x ⬝ (F ⬝ x)) := by
  rintro ⟨F, closed, h⟩
  exact no_turing_fpc F closed h

/-- 2つのモジュールの主定理は同じ命題である。 -/
example : @HeadProof.no_turing_fpc = @BWI.no_turing_fpc := rfl

#print axioms HeadProof.factorization
#print axioms HeadProof.main_head
#print axioms HeadProof.not_exists_turing_fpc

end HeadProof
