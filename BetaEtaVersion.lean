import BetaVersion
import HeadProof

/-! # βη 版の非存在

  主定理 `not_exists_turing_fpc_betaEta`: 閉じた BWI 項 F で ⟦F⟧x →βη* x(⟦F⟧x) となるものはない。

  組み立て:
  1. η 展開の関係 `EtaExp` と、β 簡約のシミュレーション（η の後回し）
  2. x を頭に持つ項の η 展開に十分な数の引数を与えると、x を頭に持つ項へ β 簡約される
  3. 頭部簡約の対応を、変数 x・y を持つ CL 項へ広げる
  4. `HeadProof.main_head`（頭部簡約による主命題）を k 個の y がある場合に使う
  5. β の合流性と出現数から矛盾を出す（η を含む合流性は使わない） -/
/-! ## 4. CL の主命題（`HeadProof.main_head` から）

  変数の名前: x = 2、z = 1（右のコピーの位置）、y = 3（あとから与えた引数。k 個とも同じ名前でよい）。 -/
namespace EtaSep
open MultiVar Layered HeadProof

abbrev capps := HeadProof.capps
theorem capps_snoc (h : Term) (As : List Term) (A : Term) :
    capps h (As ++ [A]) = .app (capps h As) A := HeadProof.capps_snoc h As A

/-- 定数を含まない項（変数だけの木）。 -/
def OnlyX : BWI.Term → Prop
  | .x => True
  | .app a b => OnlyX a ∧ OnlyX b
  | _ => False

theorem onlyX_erase {t : Term} (h : ∀ l ∈ leaves t, ∃ v, l = .var v) : OnlyX (erase t) := by
  induction t with
  | app a b ia ib =>
    simp only [leaves, List.mem_append] at h
    exact ⟨ia (fun l hl => h l (.inl hl)), ib (fun l hl => h l (.inr hl))⟩
  | var => trivial
  | B => obtain ⟨v, hv⟩ := h .B (by simp [leaves]); cases hv
  | W => obtain ⟨v, hv⟩ := h .W (by simp [leaves]); cases hv
  | I => obtain ⟨v, hv⟩ := h .I (by simp [leaves]); cases hv

/-- 文脈 C のあとに引数を並べる。 -/
def spineCtx : List BWI.Term → BWI.Ctx → BWI.Ctx
  | [], C => C
  | A :: As, C => spineCtx As (.left C A)

theorem spineCtx_fill (N : Term) : ∀ (Bs : List Term) (C : BWI.Ctx) (g : Term),
    erase g = C.fill (erase N) →
    erase (capps g Bs) = (spineCtx (Bs.map erase) C).fill (erase N) := by
  intro Bs
  induction Bs with
  | nil => intro C g h; exact h
  | cons A Bs ih => intro C g h; exact ih (.left C (erase A)) (.app g A) (by simp [erase, h, BWI.Ctx.fill])

theorem erase_count_leaves {t : Term} (h : ∀ l ∈ leaves t, ∃ v, l = .var v) :
    BWI.count (erase t) = (leaves t).length := by
  induction t with
  | app a b ia ib =>
    simp only [leaves, List.mem_append] at h
    simp [erase, BWI.count, leaves, ia (fun l hl => h l (.inl hl)), ib (fun l hl => h l (.inr hl))]
  | var => rfl
  | B => obtain ⟨v, hv⟩ := h .B (by simp [leaves]); cases hv
  | W => obtain ⟨v, hv⟩ := h .W (by simp [leaves]); cases hv
  | I => obtain ⟨v, hv⟩ := h .I (by simp [leaves]); cases hv

theorem erase_count_ge {X : List Nat} {t : Term} (h : TailForm X t) :
    X.length ≤ BWI.count (erase t) := by
  obtain ⟨cs, _, e⟩ := h
  have key : ∀ t : Term, BWI.count (erase t) =
      ((leaves t).filter (fun l => !(l == .B || l == .W || l == .I))).length := by
    intro t
    induction t with
    | app a b ia ib => simp [erase, BWI.count, leaves, ia, ib]
    | _ => rfl
  rw [key, e, List.filter_append, List.length_append]
  have : ((X.map Term.var).filter (fun l => !(l == .B || l == .W || l == .I))).length = X.length := by
    clear e
    induction X with
    | nil => rfl
    | cons a X ih => simp_all
  omega

/-- `main_head` を、変数を1種類にした `BWI.Term` の文脈の形に直したもの。 -/
theorem main_eta {T Q : Term} {Rs : List Term} {k : Nat} (hk : Rs.length = k)
    (hT : TailForm (2 :: List.replicate k 3) T)
    (h : HRed T (capps (.var 2) (Q :: Rs))) (q2 : count 2 Q = 1)
    (qv : ∀ v, v ≠ 2 → count v Q = 0) (hR : ∀ R ∈ Rs, count 2 R = 0)
    (h3 : count 3 (capps (.var 2) (Q :: Rs)) ≤ k) :
    ∃ (C : BWI.Ctx) (N : BWI.Term), BWI.Red (C.fill (erase Q)) N ∧ OnlyX N ∧
      BWI.count N = k + 2 ∧ k + 1 ≤ C.weight := by
  have ce : count 2 (capps (.var 2) (Q :: Rs)) = 2 := by
    have key : ∀ (Rs : List Term) (h : Term), (∀ R ∈ Rs, count 2 R = 0) →
        count 2 (capps h Rs) = count 2 h := by
      intro Rs
      induction Rs with
      | nil => intro h _; rfl
      | cons R Rs ih =>
        intro h hR
        have := ih (.app h R) (fun R' h => hR R' (by simp [h]))
        simp only [count, hR R (by simp)] at this
        exact this
    have := key Rs (.app (.var 2) Q) hR
    have e : capps (.var 2) (Q :: Rs) = capps (.app (.var 2) Q) Rs := rfl
    rw [e, this]; simp [count, q2]
  obtain ⟨U, Bs, S, rS, lS, tS⟩ := main_head hT h hk ce h3
  have vS : ∀ l ∈ leaves S, ∃ v, l = .var v := by
    rw [lS]
    intro l hl
    simp only [List.mem_cons, List.mem_replicate] at hl
    rcases hl with rfl | rfl | ⟨_, rfl⟩ <;> exact ⟨_, rfl⟩
  have eC := spineCtx_fill Q Bs (.left (.right (erase U) .hole) .x)
    (.app (.app U Q) (.var 1)) rfl
  have cQ : BWI.count (erase Q) = 1 := by
    rw [erase_count (fun v _ h2 => qv v h2), qv 0 (by decide), q2]
  refine ⟨spineCtx (Bs.map erase) (.left (.right (erase U) .hole) .x), erase S, ?_, onlyX_erase vS, ?_, ?_⟩
  · rw [← eC]; exact erase_red rS
  · rw [erase_count_leaves vS, lS]; simp
  · have h1 := erase_count_ge tS
    rw [eC, BWI.Ctx.count_fill, cQ] at h1
    simp at h1
    omega

end EtaSep

namespace BWI.Beta
open EtaSep (capps capps_snoc)

/-! ## 1. βη 簡約と η 展開 -/

/-- 一段 η 簡約 λy. M y → M（y は M に自由に現れない）。任意の位置で行える。 -/
inductive Eta : LTerm → LTerm → Prop
  | eta (M) : Eta (.lam (.app (ren Nat.succ M) (.bvar 0))) M
  | appL : Eta a a' → Eta (.app a b) (.app a' b)
  | appR : Eta b b' → Eta (.app a b) (.app a b')
  | lam : Eta a a' → Eta (.lam a) (.lam a')

/-- 一段 βη 簡約。 -/
def BetaEta (a b : LTerm) : Prop := Beta a b ∨ Eta a b

/-- 0段以上の βη 簡約。 -/
inductive BERed : LTerm → LTerm → Prop
  | refl (a) : BERed a a
  | tail : BERed a b → BetaEta b c → BERed a c

/-- `EtaExp M N`: M は N の η 展開（M →η* N）。 -/
inductive EtaExp : LTerm → LTerm → Prop
  | var (n) : EtaExp (.bvar n) (.bvar n)
  | x : EtaExp .x .x
  | lam : EtaExp M N → EtaExp (.lam M) (.lam N)
  | app : EtaExp M N → EtaExp M' N' → EtaExp (.app M M') (.app N N')
  | eta : EtaExp P (.app (ren Nat.succ N) (.bvar 0)) → EtaExp (.lam P) N

theorem EtaExp.refl (t : LTerm) : EtaExp t t := by
  induction t with
  | bvar => exact .var _
  | x => exact .x
  | lam _ ih => exact .lam ih
  | app _ _ ia ib => exact .app ia ib

theorem ren_succ_up (t : LTerm) (ρ : Nat → Nat) :
    ren (upRen ρ) (ren Nat.succ t) = ren Nat.succ (ren ρ t) := by
  simp only [ren_ren]; rfl

theorem sub_succ_up (t : LTerm) (σ : Nat → LTerm) :
    sub (upSub σ) (ren Nat.succ t) = ren Nat.succ (sub σ t) := by
  simp only [sub_ren, ren_sub]; rfl

theorem EtaExp.rename (h : EtaExp M N) (ρ : Nat → Nat) : EtaExp (ren ρ M) (ren ρ N) := by
  induction h generalizing ρ with
  | var => exact .var _
  | x => exact .x
  | lam _ ih => exact .lam (ih _)
  | app _ _ ia ib => exact .app (ia _) (ib _)
  | eta _ ih =>
    refine .eta ?_
    have := ih (upRen ρ)
    simpa only [ren, ren_succ_up, upRen] using this

theorem EtaExp.up {σ τ : Nat → LTerm} (hs : ∀ n, EtaExp (σ n) (τ n)) :
    ∀ n, EtaExp (upSub σ n) (upSub τ n) := by
  intro n; cases n with
  | zero => exact .var _
  | succ n => exact (hs n).rename _

theorem EtaExp.substitute (h : EtaExp M N) {σ τ : Nat → LTerm}
    (hs : ∀ n, EtaExp (σ n) (τ n)) : EtaExp (sub σ M) (sub τ N) := by
  induction h generalizing σ τ with
  | var n => exact hs n
  | x => exact .x
  | lam _ ih => exact .lam (ih (EtaExp.up hs))
  | app _ _ ia ib => exact .app (ia hs) (ib hs)
  | eta _ ih =>
    refine .eta ?_
    have := ih (EtaExp.up hs)
    simpa only [sub, sub_succ_up, upSub] using this

theorem EtaExp.sub_same (h : EtaExp M N) (σ : Nat → LTerm) : EtaExp (sub σ M) (sub σ N) :=
  h.substitute (fun _ => .refl _)

theorem EtaExp.trans (h : EtaExp M N) (k : EtaExp N K) : EtaExp M K := by
  induction h generalizing K with
  | var => exact k
  | x => exact k
  | lam h ih =>
    cases k with
    | lam k => exact .lam (ih k)
    | eta k => exact .eta (ih k)
  | app _ _ ia ib =>
    cases k with
    | app k l => exact .app (ia k) (ib l)
  | eta _ ih => exact .eta (ih (.app (k.rename _) (.var 0)))

theorem Eta.exp (h : Eta M N) : EtaExp M N := by
  induction h with
  | eta => exact .eta (.refl _)
  | appL _ ih => exact .app ih (.refl _)
  | appR _ ih => exact .app (.refl _) ih
  | lam _ ih => exact .lam ih

/-- η 展開は自由変数の出現数を変えない。 -/
theorem EtaExp.mass_eq (h : EtaExp M N) (w : Nat → Nat) (z : Nat) :
    mass w z M = mass w z N := by
  induction h generalizing w with
  | var => rfl
  | x => rfl
  | lam _ ih => exact ih _
  | app _ _ ia ib => simp only [mass, ia, ib]
  | eta _ ih => simp only [mass, ih, mass_ren]; rfl

theorem Beta.rename (h : Beta a b) (ρ : Nat → Nat) : Beta (ren ρ a) (ren ρ b) := by
  induction h generalizing ρ with
  | beta => rw [ren_inst]; exact .beta
  | appL _ ih => exact .appL (ih _)
  | appR _ ih => exact .appR (ih _)
  | lam _ ih => exact .lam (ih _)

/-- 頭の redex を縮約して代入に直す。 -/
theorem beta_cons (P Z : LTerm) (σ : Nat → LTerm) :
    Beta (.app (sub σ (.lam P)) Z) (sub (consSub Z σ) P) := by
  have h := Beta.beta (M := sub (upSub σ) P) (N := Z)
  have e : inst 0 Z (sub (upSub σ) P) = sub (consSub Z σ) P := by
    rw [inst_zero_sub, sub_sub]
    congr 1; funext n; cases n with
    | zero => rfl
    | succ n => simp only [upSub, sub_cons_shift, sub_vars, consSub]
  rwa [e] at h

theorem cons_exp {Z A : LTerm} (h : EtaExp Z A) (σ : Nat → LTerm) :
    ∀ n, EtaExp (consSub Z σ n) (consSub A σ n) := by
  intro n; cases n with
  | zero => exact h
  | succ n => exact .refl _

/-- **η の後回しの核**。η 展開は β 簡約をシミュレートする。 -/
theorem EtaExp.simulate (h : EtaExp M N) :
    (∀ (σ : Nat → LTerm) N', Beta N N' → ∃ M', BRed (sub σ M) M' ∧ EtaExp M' (sub σ N')) ∧
    (∀ (σ : Nat → LTerm) K Z A, N = .lam K → EtaExp Z A →
      ∃ M', BRed (.app (sub σ M) Z) M' ∧ EtaExp M' (sub (consSub A σ) K)) := by
  induction h with
  | var => exact ⟨fun _ _ h => (by cases h), fun _ _ _ _ e _ => (by cases e)⟩
  | x => exact ⟨fun _ _ h => (by cases h), fun _ _ _ _ e _ => (by cases e)⟩
  | @lam M N h ih =>
    refine ⟨fun σ N' st => ?_, fun σ K Z A e hz => ?_⟩
    · cases st with
      | lam st =>
        obtain ⟨M', hr, he⟩ := ih.1 (upSub σ) _ st
        exact ⟨_, hr.lam, .lam he⟩
    · cases e
      exact ⟨_, .single (beta_cons _ _ _), h.substitute (cons_exp hz σ)⟩
  | @app M N M' N' h h' ih ih' =>
    refine ⟨fun σ L st => ?_, fun _ _ _ _ e _ => (by cases e)⟩
    cases st with
    | @beta K _ =>
      obtain ⟨P, hr, he⟩ := ih.2 σ K _ _ rfl (h'.sub_same σ)
      refine ⟨P, hr, ?_⟩
      have e : sub (consSub (sub σ N') σ) K = sub σ (inst 0 N' K) := by
        rw [inst_zero_sub, sub_sub]
        congr 1; funext n; cases n <;> rfl
      rwa [e] at he
    | appL st =>
      obtain ⟨P, hr, he⟩ := ih.1 σ _ st
      exact ⟨_, hr.appL _, .app he (h'.sub_same σ)⟩
    | appR st =>
      obtain ⟨P, hr, he⟩ := ih'.1 σ _ st
      exact ⟨_, hr.appR _, .app (h.sub_same σ) he⟩
  | @eta P N h ih =>
    refine ⟨fun σ N' st => ?_, fun σ K Z A e hz => ?_⟩
    · obtain ⟨P', hr, he⟩ := ih.1 (upSub σ) _ (.appL (st.rename Nat.succ))
      refine ⟨_, hr.lam, .eta ?_⟩
      simpa only [sub, sub_succ_up, upSub] using he
    · subst e
      obtain ⟨P', hr, he⟩ := ih.1 (consSub Z σ) _ .beta
      refine ⟨P', (BRed.single (beta_cons P Z σ)).trans hr, ?_⟩
      have e : sub (consSub Z σ) (inst 0 (.bvar 0) (ren (upRen Nat.succ) K)) =
          sub (consSub Z σ) K := by
        rw [inst_zero_sub, sub_ren, sub_sub]
        congr 1; funext n; cases n <;> rfl
      rw [e] at he
      exact he.trans ((EtaExp.refl K).substitute (cons_exp hz σ))

theorem EtaExp.simulate_step (h : EtaExp M N) (st : Beta N N') :
    ∃ M', BRed M M' ∧ EtaExp M' N' := by
  have := h.simulate.1 LTerm.bvar N' st
  simpa only [sub_vars] using this

theorem EtaExp.simulate_red (h : EtaExp M N) (st : BRed N N') :
    ∃ M', BRed M M' ∧ EtaExp M' N' := by
  induction st with
  | refl => exact ⟨M, .refl _, h⟩
  | tail _ s ih =>
    obtain ⟨P, hr, he⟩ := ih
    obtain ⟨P', hr', he'⟩ := he.simulate_step s
    exact ⟨P', hr.trans hr', he'⟩

/-- **η の後回し**。M →βη* N なら、M →β* P →η* N となる P がある。 -/
theorem eta_postponement (h : BERed M N) : ∃ P, BRed M P ∧ EtaExp P N := by
  induction h with
  | refl => exact ⟨_, .refl _, .refl _⟩
  | tail _ st ih =>
    obtain ⟨P, hr, he⟩ := ih
    rcases st with st | st
    · obtain ⟨P', hr', he'⟩ := he.simulate_step st
      exact ⟨P', hr.trans hr', he'⟩
    · exact ⟨P, hr, he.trans st.exp⟩

/-! ## 2. x を頭に持つ項の η 展開 -/

/-- h A₁ … A_m。 -/
def apps (h : LTerm) (As : List LTerm) : LTerm := As.foldl .app h

theorem apps_snoc (h : LTerm) (As : List LTerm) (A : LTerm) :
    apps h (As ++ [A]) = .app (apps h As) A := by simp [apps]

theorem apps_append (h : LTerm) (As Bs : List LTerm) :
    apps h (As ++ Bs) = apps (apps h As) Bs := by simp [apps]

theorem BRed.apps (h : BRed a b) (As : List LTerm) : BRed (apps a As) (Beta.apps b As) := by
  induction As generalizing a b with
  | nil => exact h
  | cons A As ih => exact ih (h.appL A)

theorem sub_apps (σ : Nat → LTerm) (h : LTerm) (As : List LTerm) :
    sub σ (apps h As) = apps (sub σ h) (As.map (sub σ)) := by
  induction As generalizing h with
  | nil => rfl
  | cons A As ih => exact ih _

theorem ren_apps (ρ : Nat → Nat) (h : LTerm) (As : List LTerm) :
    ren ρ (apps h As) = apps (ren ρ h) (As.map (ren ρ)) := by
  induction As generalizing h with
  | nil => rfl
  | cons A As ih => exact ih _

theorem snoc_cases {α} (l : List α) : l = [] ∨ ∃ l' a, l = l' ++ [a] := by
  rcases List.eq_nil_or_concat l with h | ⟨l', a, h⟩
  · exact .inl h
  · exact .inr ⟨l', a, by simpa using h⟩

/-- リストの項ごとの関係。 -/
inductive All2 (r : α → β → Prop) : List α → List β → Prop
  | nil : All2 r [] []
  | cons : r a b → All2 r as bs → All2 r (a :: as) (b :: bs)

theorem All2.append {r : α → β → Prop} (h : All2 r as bs) (k : All2 r cs ds) :
    All2 r (as ++ cs) (bs ++ ds) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

/-- **引数を与えて η 展開をほどく**。P が x A₁…A_m の η 展開なら、ある k があって、
    P に任意の引数 Z₁…Z_k を与えると、x A₁'…A_m' Y₁…Y_k に β 簡約される。
    A_i' は A_i の、Y_j は Z_j の η 展開である。 -/
theorem EtaExp.unfold (h : EtaExp P T) :
    ∀ As, T = apps .x As → ∃ k, ∀ (σ : Nat → LTerm) (Zs : List LTerm), Zs.length = k →
      ∃ As' Ys, BRed (apps (sub σ P) Zs) (apps .x (As' ++ Ys)) ∧
        All2 EtaExp As' (As.map (sub σ)) ∧ All2 EtaExp Ys Zs := by
  induction h with
  | var =>
    intro As e
    rcases snoc_cases As with rfl | ⟨As, A, rfl⟩
    · cases e
    · rw [apps_snoc] at e; cases e
  | x =>
    intro As e
    rcases snoc_cases As with rfl | ⟨As, A, rfl⟩
    · refine ⟨0, fun σ Zs hz => ⟨[], [], ?_, .nil, ?_⟩⟩
      · cases Zs with
        | nil => exact .refl _
        | cons => cases hz
      · cases Zs with
        | nil => exact .nil
        | cons => cases hz
    · rw [apps_snoc] at e; cases e
  | lam =>
    intro As e
    rcases snoc_cases As with rfl | ⟨As, A, rfl⟩
    · cases e
    · rw [apps_snoc] at e; cases e
  | @app P1 N1 P2 N2 h1 h2 ih _ =>
    intro As e
    rcases snoc_cases As with rfl | ⟨As, A, rfl⟩
    · cases e
    · rw [apps_snoc] at e
      cases e
      obtain ⟨k, hk⟩ := ih As rfl
      cases k with
      | zero =>
        refine ⟨0, fun σ Zs hz => ?_⟩
        cases Zs with
        | cons => cases hz
        | nil =>
          obtain ⟨As', Ys, hr, ha, hy⟩ := hk σ [] rfl
          cases hy
          refine ⟨As' ++ [sub σ P2], [], ?_, ?_, .nil⟩
          · rw [List.append_nil, apps_snoc]
            rw [List.append_nil] at hr
            exact hr.appL _
          · rw [List.map_append]
            exact ha.append (.cons (h2.sub_same σ) .nil)
      | succ k =>
        refine ⟨k, fun σ Zs hz => ?_⟩
        obtain ⟨As', Ys, hr, ha, hy⟩ := hk σ (sub σ P2 :: Zs) (by simp [hz])
        cases hy with
        | @cons Y _ Ys _ h3 hy =>
          refine ⟨As' ++ [Y], Ys, ?_, ?_, hy⟩
          · rw [List.append_assoc]; exact hr
          · rw [List.map_append]
            exact ha.append (.cons (h3.trans (h2.sub_same σ)) .nil)
  | @eta P N h ih =>
    intro As e
    subst e
    obtain ⟨k, hk⟩ := ih (As.map (ren Nat.succ) ++ [.bvar 0]) (by
      rw [apps_snoc, ren_apps]; rfl)
    refine ⟨k + 1, fun σ Zs hz => ?_⟩
    cases Zs with
    | nil => cases hz
    | cons Z Zs =>
      obtain ⟨Bs, Ys, hr, ha, hy⟩ := hk (consSub Z σ) Zs (by simpa using hz)
      have e : (As.map (ren Nat.succ) ++ [LTerm.bvar 0]).map (sub (consSub Z σ)) =
          As.map (sub σ) ++ [Z] := by
        simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, sub, consSub]
        congr 1
        apply List.map_congr_left
        intro t _
        exact sub_cons_shift t Z σ
      rw [e] at ha
      obtain ⟨As', B, rfl, ha', hb⟩ : ∃ As' B, Bs = As' ++ [B] ∧
          All2 EtaExp As' (As.map (sub σ)) ∧ EtaExp B Z := by
        clear e hk hr hy ih h
        generalize As.map (sub σ) = Cs at ha
        induction Cs generalizing Bs with
        | nil =>
          cases ha with | cons hb hn => cases hn; exact ⟨[], _, rfl, .nil, hb⟩
        | cons C Cs ih =>
          cases ha with
          | cons hb hn =>
            obtain ⟨As', B, rfl, h1, h2⟩ := ih _ hn
            exact ⟨_ :: As', B, rfl, .cons hb h1, h2⟩
      refine ⟨As', B :: Ys, ?_, ha', .cons hb hy⟩
      refine ((BRed.single (beta_cons P Z σ)).apps Zs).trans ?_
      simpa using hr

/-! ## 3. 標準化と頭部簡約の対応（変数が2種類以上の CL 項） -/

/-- 標準化の帰結: x N₁…N_m への簡約は、弱頭部簡約と引数の中の簡約に分けられる。 -/
theorem Standard.apps_inv {a : LTerm} : ∀ {Ns : List LTerm}, Standard a (apps .x Ns) →
    ∃ Ms, WRed a (apps .x Ms) ∧ All2 BRed Ms Ns := by
  intro Ns
  generalize hn : Ns.length = n
  induction n generalizing a Ns with
  | zero =>
    intro h
    cases Ns with
    | nil => exact ⟨[], h.x_inv, .nil⟩
    | cons => cases hn
  | succ n ih =>
    intro h
    rcases snoc_cases Ns with rfl | ⟨Ns, N, rfl⟩
    · cases hn
    · rw [apps_snoc] at h
      obtain ⟨u, v, hu, hb, hc⟩ := h.app_inv
      obtain ⟨Ms, hw, hs⟩ := ih (by simpa using hn) hb
      refine ⟨Ms ++ [v], ?_, hs.append (.cons hc.red .nil)⟩
      rw [apps_snoc]
      exact hu.trans (hw.appL v)

abbrev CTerm := MultiVar.Term
open HeadProof (HStep)

/-- 変数を複数持つ CL 項の λ 解釈。変数 2 を自由変数 x に、ほかの変数 n を、
    束縛されていない添字 n に写す。 -/
def trv : CTerm → LTerm
  | .B => .lam (.lam (.lam (.app (.bvar 2) (.app (.bvar 1) (.bvar 0)))))
  | .W => .lam (.lam (.app (.app (.bvar 1) (.bvar 0)) (.bvar 0)))
  | .I => .lam (.bvar 0)
  | .var n => if n = 2 then .x else .bvar n
  | .app a b => .app (trv a) (trv b)

theorem ren_as_sub (t : LTerm) (ρ : Nat → Nat) : ren ρ t = sub (fun n => .bvar (ρ n)) t := by
  rw [← sub_ren, sub_vars]

theorem inst_lift (t N : LTerm) (k : Nat) : inst k N (lift (k + 1) 0 t) = lift k 0 t := by
  simp only [inst_eq_sub, lift_eq_ren, sub_ren]
  rw [ren_as_sub]
  congr 1; funext n
  simp [instSub, bump, show ¬ n + (k + 1) < k by omega, show n + (k + 1) ≠ k by omega]

theorem lift_zero (t : LTerm) : lift 0 0 t = t := by
  have hb : bump 0 0 = id := by funext n; simp [bump]
  rw [lift_eq_ren, hb, ren_id]

theorem inst_lift_zero (t N : LTerm) : inst 0 N (lift 1 0 t) = t := by
  rw [inst_lift, lift_zero]

theorem trv_b_path (a b c : CTerm) :
    WPath 3 (trv (.app (.app (.app .B a) b) c)) (trv (.app a (.app b c))) := by
  have seq := WPath.cons (WeakHead.appL (WeakHead.appL
    (WeakHead.beta (M := .lam (.lam (.app (.bvar 2) (.app (.bvar 1) (.bvar 0)))))
      (N := trv a)) (b := trv b)) (b := trv c))
    (WPath.cons (WeakHead.appL WeakHead.beta) (WPath.cons WeakHead.beta (WPath.refl _)))
  simpa [trv, inst, inst_lift, inst_lift_zero, lift_zero] using seq

theorem trv_w_path (a b : CTerm) :
    WPath 2 (trv (.app (.app .W a) b)) (trv (.app (.app a b) b)) := by
  have seq := WPath.cons (WeakHead.appL
    (WeakHead.beta (M := .lam (.app (.app (.bvar 1) (.bvar 0)) (.bvar 0))) (N := trv a))
    (b := trv b)) (WPath.cons WeakHead.beta (WPath.refl _))
  simpa [trv, inst, inst_lift, inst_lift_zero, lift_zero] using seq

theorem trv_i_path (a : CTerm) : WPath 1 (trv (.app .I a)) (trv a) := by
  have seq := WPath.cons (WeakHead.beta (M := .bvar 0) (N := trv a)) (WPath.refl _)
  simpa [trv, inst, lift_zero] using seq

/-- 引数が足りず、λ 抽象に翻訳される CL 項。 -/
inductive PartialV : CTerm → Prop
  | b : PartialV .B
  | ba : PartialV (.app .B a)
  | bab : PartialV (.app (.app .B a) b)
  | w : PartialV .W
  | wa : PartialV (.app .W a)
  | i : PartialV .I

inductive NeutralV : CTerm → Prop
  | var (n) : NeutralV (.var n)
  | app : NeutralV a → NeutralV (.app a b)

theorem partialV_to_lam {t : CTerm} (h : PartialV t) :
    ∃ n a, WPath n (trv t) (.lam a) := by
  cases h with
  | b => exact ⟨0, _, .refl _⟩
  | ba => exact ⟨1, _, .cons .beta (.refl _)⟩
  | bab => exact ⟨2, _, .cons (.appL .beta) (.cons .beta (.refl _))⟩
  | w => exact ⟨0, _, .refl _⟩
  | wa => exact ⟨1, _, .cons .beta (.refl _)⟩
  | i => exact ⟨0, _, .refl _⟩

theorem neutralV_stuck {t : CTerm} (h : NeutralV t) :
    (∀ v, trv t ≠ .lam v) ∧ ∀ u, ¬ WeakHead (trv t) u := by
  induction h with
  | var n =>
    by_cases h : n = 2
    · simp only [trv, h, if_true]; exact ⟨by simp, fun u st => by cases st⟩
    · simp only [trv, h, if_false]; exact ⟨by simp, fun u st => by cases st⟩
  | @app a b ha ih =>
    refine ⟨by simp [trv], ?_⟩
    intro u st
    change WeakHead (.app (trv a) (trv b)) u at st
    generalize he : trv a = l at st
    cases st with
    | appL st => exact ih.2 _ (by rw [he]; exact st)
    | beta => exact ih.1 _ he

theorem clv_head_cases (t : CTerm) : PartialV t ∨ NeutralV t ∨
    ∃ u k, 0 < k ∧ HStep t u ∧ WPath k (trv t) (trv u) := by
  induction t with
  | B => exact .inl .b
  | W => exact .inl .w
  | I => exact .inl .i
  | var n => exact .inr (.inl (.var n))
  | app a b ia _ =>
    rcases ia with hp | hn | ⟨u, k, hk, st, path⟩
    · cases hp with
      | b => exact .inl .ba
      | ba => exact .inl .bab
      | bab => exact .inr (.inr ⟨_, 3, by decide, .b, trv_b_path _ _ _⟩)
      | w => exact .inl .wa
      | wa => exact .inr (.inr ⟨_, 2, by decide, .w, trv_w_path _ _⟩)
      | i => exact .inr (.inr ⟨_, 1, by decide, .i, trv_i_path _⟩)
    · exact .inr (.inl (.app hn))
    · exact .inr (.inr ⟨.app u b, k, hk, .left _ st, path.appL _⟩)

theorem trv_capps (h : CTerm) (As : List CTerm) :
    trv (capps h As) = apps (trv h) (As.map trv) := by
  induction As generalizing h with
  | nil => rfl
  | cons A As ih => exact ih _

theorem trv_apps_inv {t : CTerm} : ∀ {Ns : List LTerm}, trv t = apps .x Ns →
    ∃ Qs, t = capps (.var 2) Qs ∧ Qs.map trv = Ns := by
  induction t with
  | app a b ia _ =>
    intro Ns h
    rcases snoc_cases Ns with rfl | ⟨Ns, N, rfl⟩
    · cases h
    · rw [apps_snoc] at h
      obtain ⟨ha, hb⟩ := LTerm.app.inj h
      obtain ⟨Qs, rfl, rfl⟩ := ia ha
      exact ⟨Qs ++ [b], by rw [capps_snoc], by simp [hb]⟩
  | var n =>
    intro Ns h
    rcases snoc_cases Ns with rfl | ⟨Ns, N, rfl⟩
    · by_cases e : n = 2
      · subst e; exact ⟨[], rfl, rfl⟩
      · simp [trv, e, apps] at h
    · rw [apps_snoc] at h
      by_cases e : n = 2 <;> simp [trv, e] at h
  | _ =>
    intro Ns h
    rcases snoc_cases Ns with rfl | ⟨Ns, N, rfl⟩
    · cases h
    · rw [apps_snoc] at h; cases h

theorem apps_x_not_lam (Ns : List LTerm) (a : LTerm) : apps .x Ns ≠ .lam a := by
  rcases snoc_cases Ns with rfl | ⟨Ns, N, rfl⟩
  · intro h; cases h
  · rw [apps_snoc]; intro h; cases h

theorem apps_x_normal (Ns : List LTerm) : ∀ u, ¬ WeakHead (apps .x Ns) u := by
  generalize hn : Ns.length = n
  induction n generalizing Ns with
  | zero =>
    cases Ns with
    | nil => intro u h; cases h
    | cons => cases hn
  | succ n ih =>
    rcases snoc_cases Ns with rfl | ⟨Ns, N, rfl⟩
    · cases hn
    · rw [apps_snoc]
      intro u h
      generalize he : apps .x Ns = l at h
      cases h with
      | beta => exact apps_x_not_lam _ _ he
      | appL h => exact ih Ns (by simpa using hn) _ (by rw [he]; exact h)

/-- **頭部簡約の対応**。λ 側で x N₁…N_m に達するなら、CL 側でも x Q₁…Q_m に達する。 -/
theorem headv_correspondence (n : Nat) (t : CTerm) (Ns : List LTerm)
    (h : WPath n (trv t) (apps .x Ns)) :
    ∃ Qs, HeadProof.HRed t (capps (.var 2) Qs) ∧ Qs.map trv = Ns := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    rcases clv_head_cases t with hp | hn | ⟨u, k, hk, st, path⟩
    · obtain ⟨k, a, path⟩ := partialV_to_lam hp
      obtain ⟨m, _, rest⟩ := path.cancel h (apps_x_normal Ns)
      exact absurd rest.lam_stuck (apps_x_not_lam _ _)
    · obtain ⟨Qs, rfl, hQ⟩ := trv_apps_inv (h.eq_of_normal (neutralV_stuck hn).2)
      exact ⟨Qs, .refl _, hQ⟩
    · obtain ⟨m, he, rest⟩ := path.cancel h (apps_x_normal Ns)
      obtain ⟨Qs, hr, hQ⟩ := ih m (by omega) u rest
      exact ⟨Qs, (HeadProof.HRed.tail (.refl _) st).trans hr, hQ⟩

/-! ## 5. 主定理 -/

/-- 自由変数 v の出現数。λ 側と CL 側で一致する。 -/
theorem trv_count_two (t : CTerm) :
    MultiVar.count 2 t = mass (fun _ => 0) 1 (trv t) := by
  induction t with
  | app a b ia ib => simp only [MultiVar.count, trv, mass, ia, ib]
  | var n =>
    by_cases h : n = 2
    · subst h; simp [MultiVar.count, trv, mass]
    · simp [MultiVar.count, trv, mass, h, Ne.symm h]
  | _ => simp [MultiVar.count, trv, mass]

theorem trv_count {v : Nat} (hv : v ≠ 2) (t : CTerm) :
    MultiVar.count v t = mass (fun n => if n = v then 1 else 0) 0 (trv t) := by
  induction t with
  | app a b ia ib => simp only [MultiVar.count, trv, mass, ia, ib]
  | var n =>
    by_cases h : n = 2
    · subst h; simp [MultiVar.count, trv, mass, hv]
    · by_cases e : n = v
      · subst e; simp [MultiVar.count, trv, mass, h]
      · simp [MultiVar.count, trv, mass, h, e, Ne.symm e]
  | _ => simp [MultiVar.count, trv, mass]

theorem trv_nonErasing (t : CTerm) : NonErasing (trv t) := by
  induction t with
  | app a b ia ib => exact ⟨ia, ib⟩
  | var n => by_cases h : n = 2 <;> simp [trv, h, NonErasing]
  | _ => simp [trv, NonErasing, occ, mass]

/-- 変数が x だけの項では、2つの翻訳は一致する。 -/
theorem trv_lab (t : Term) : trv (Layered.lab 2 t) = tr t := by
  induction t with
  | app a b ia ib => simp [Layered.lab, trv, tr, ia, ib]
  | _ => rfl

theorem tr_erase {t : CTerm} (h : ∀ v, v ≠ 2 → MultiVar.count v t = 0) :
    tr (Layered.erase t) = trv t := by
  induction t with
  | app a b ia ib =>
    have ha : ∀ v, v ≠ 2 → MultiVar.count v a = 0 := fun v hv => by
      have := h v hv; simp only [MultiVar.count] at this; omega
    have hb : ∀ v, v ≠ 2 → MultiVar.count v b = 0 := fun v hv => by
      have := h v hv; simp only [MultiVar.count] at this; omega
    simp [Layered.erase, trv, tr, ia ha, ib hb]
  | var n =>
    by_cases e : n = 2
    · subst e; rfl
    · have := h n e; simp [MultiVar.count] at this
  | _ => rfl

theorem BRed.mass_zero {a b : LTerm} (h : BRed a b) (w : Nat → Nat) (z : Nat)
    (ha : mass w z a = 0) : mass w z b = 0 := by
  induction h with
  | refl => exact ha
  | tail _ st ih => exact st.mass_zero _ _ ih

/-- 閉項の翻訳には、束縛されていない変数がない。 -/
theorem tr_mass_zero (t : Term) (w : Nat → Nat) (h : count t = 0) : mass w 0 (tr t) = 0 := by
  induction t with
  | app a b ia ib =>
    simp only [count, Nat.add_eq_zero_iff] at h
    simp [tr, mass, ia h.1, ib h.2]
  | _ => rfl

/-- 変数だけの項の翻訳は β 正規形。 -/
theorem onlyX_normal {N : Term} (h : EtaSep.OnlyX N) :
    (∀ v, tr N ≠ .lam v) ∧ ∀ u, ¬ Beta (tr N) u := by
  induction N with
  | app a b ia ib =>
    refine ⟨by simp [tr], fun u st => ?_⟩
    have ia := ia h.1
    have ib := ib h.2
    change Beta (.app (tr a) (tr b)) u at st
    generalize ea : tr a = a' at st ia
    generalize eb : tr b = b' at st ib
    cases st with
    | beta => exact ia.1 _ rfl
    | appL st => exact ia.2 _ st
    | appR st => exact ib.2 _ st
  | x => exact ⟨by simp [tr], fun u st => by cases st⟩
  | _ => exact False.elim h

/-- CL の文脈の穴に λ 項を入れる。 -/
def lfill : Ctx → LTerm → LTerm
  | .hole, M => M
  | .left C t, M => .app (lfill C M) (tr t)
  | .right t C, M => .app (tr t) (lfill C M)

theorem lfill_tr (C : Ctx) (t : Term) : lfill C (tr t) = tr (C.fill t) := by
  induction C with
  | hole => rfl
  | left C s ih => simp [lfill, Ctx.fill, tr, ih]
  | right s C ih => simp [lfill, Ctx.fill, tr, ih]

theorem lfill_red (C : Ctx) {M N : LTerm} (h : BRed M N) :
    BRed (lfill C M) (lfill C N) := by
  induction C with
  | hole => exact h
  | left C s ih => exact ih.appL _
  | right s C ih => exact ih.appR _

theorem lfill_count (C : Ctx) (M : LTerm) : countX (lfill C M) = C.weight + countX M := by
  induction C with
  | hole => simp [lfill, Ctx.weight]
  | left C s ih =>
    have e : countX (lfill (.left C s) M) = countX (lfill C M) + countX (tr s) := rfl
    rw [e, ih, ← tr_count]; simp only [Ctx.weight]; omega
  | right s C ih =>
    have e : countX (lfill (.right s C) M) = countX (tr s) + countX (lfill C M) := rfl
    rw [e, ih, ← tr_count]; simp only [Ctx.weight]; omega

theorem All2.mem_left {r : α → β → Prop} (h : All2 r as bs) (ha : a ∈ as) :
    ∃ b ∈ bs, r a b := by
  induction h with
  | nil => cases ha
  | cons h _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, by simp, h⟩
    · obtain ⟨b, hb, k⟩ := ih ha
      exact ⟨b, by simp [hb], k⟩

theorem All2.length {r : α → β → Prop} (h : All2 r as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **βη 版の非存在**。閉じた BWI 項 F で ⟦F⟧x →βη* x(⟦F⟧x) となるものはない。
    右辺の ⟦F⟧ は左辺と同じ λ 項である。 -/
theorem no_turing_fpc_betaEta (F : Term) (closed : Closed F) :
    ¬ BERed (.app (tr F) .x) (.app .x (.app (tr F) .x)) := by
  intro h
  have hF : count F = 0 := closed
  -- 1. η の後回し
  obtain ⟨P, hP, eP⟩ := eta_postponement h
  have cP : countX P = 2 := by
    have := eP.mass_eq (fun _ => 0) 1
    have e : countX (tr F) = 0 := by rw [← tr_count]; exact hF
    simp only [countX] at e ⊢
    rw [this]; simp [mass, e]
  -- 2. y を k 個与える
  obtain ⟨k, hk⟩ := eP.unfold [.app (tr F) .x] rfl
  obtain ⟨As', Ys, hr, ha, hy⟩ := hk LTerm.bvar (List.replicate k (.bvar 3)) (by simp)
  rw [sub_vars] at hr
  obtain ⟨N0, rfl, hN0⟩ : ∃ N0, As' = [N0] ∧ EtaExp N0 (.app (tr F) .x) := by
    cases ha with
    | cons h1 h2 => cases h2; exact ⟨_, rfl, by simpa only [sub_vars] using h1⟩
  -- 3. CL の簡約に直す
  obtain ⟨T, hTdef⟩ : ∃ T : CTerm, T = capps (Layered.lab 2 (F ⬝ Term.x))
      (List.replicate k (.var 3)) := ⟨_, rfl⟩
  have eT : trv T = apps (.app (tr F) .x) (List.replicate k (.bvar 3)) := by
    rw [hTdef, trv_capps, trv_lab]
    simp [trv, tr]
  have hbig : BRed (trv T) (apps .x (N0 :: Ys)) := by
    rw [eT]; exact (hP.apps _).trans hr
  obtain ⟨Ms, hw, hM⟩ := hbig.standard.apps_inv
  obtain ⟨n, hn⟩ := hw.path
  obtain ⟨Qs, hT, eQ⟩ := headv_correspondence n T Ms hn
  cases Qs with
  | nil => subst eQ; cases hM
  | cons Q Rs =>
  subst eQ
  simp only [List.map_cons] at hM
  cases hM with
  | cons hQ hRs =>
  -- 4. 出現数
  have mF : ∀ w, mass w 0 (tr F) = 0 := fun w => tr_mass_zero F w hF
  have n2 : mass (fun _ => 0) 1 N0 = 1 := by
    have e : countX (tr F) = 0 := by rw [← tr_count]; exact hF
    simp only [countX] at e
    rw [hN0.mass_eq]; simp [mass, e]
  have q2 : MultiVar.count 2 Q = 1 := by
    have hle := hQ.mass_mono (trv_nonErasing Q) (fun _ => 0) 1
    rw [n2, ← trv_count_two] at hle
    have hn : MultiVar.count 2 Q ≠ 0 := by
      intro hz
      have := hQ.mass_zero (fun _ => 0) 1 (by rw [← trv_count_two]; exact hz)
      omega
    omega
  have qv : ∀ v, v ≠ 2 → MultiVar.count v Q = 0 := fun v hv => by
    have hle := hQ.mass_mono (trv_nonErasing Q) (fun n => if n = v then 1 else 0) 0
    rw [hN0.mass_eq, ← trv_count hv] at hle
    simp only [mass, mF] at hle
    omega
  have hRY : ∀ R ∈ Rs, ∃ Y, BRed (trv R) Y ∧ EtaExp Y (.bvar 3) := fun R hR => by
    obtain ⟨Y, hY, h1⟩ := hRs.mem_left (List.mem_map_of_mem (f := trv) hR)
    obtain ⟨Z, hZ, h2⟩ := hy.mem_left hY
    rw [List.eq_of_mem_replicate hZ] at h2
    exact ⟨Y, h1, h2⟩
  have r2 : ∀ R ∈ Rs, MultiVar.count 2 R = 0 := fun R hR => by
    obtain ⟨Y, h1, h2⟩ := hRY R hR
    have hle := h1.mass_mono (trv_nonErasing R) (fun _ => 0) 1
    rw [h2.mass_eq, ← trv_count_two] at hle
    simp only [mass] at hle
    omega
  have r3 : ∀ R ∈ Rs, MultiVar.count 3 R ≤ 1 := fun R hR => by
    obtain ⟨Y, h1, h2⟩ := hRY R hR
    have hle := h1.mass_mono (trv_nonErasing R) (fun n => if n = 3 then 1 else 0) 0
    rw [h2.mass_eq, ← trv_count (by decide)] at hle
    simpa [mass] using hle
  have len : Rs.length = k := by
    have h1 := hRs.length
    have h2 := hy.length
    simp at h1 h2; omega
  have c3 : MultiVar.count 3 (capps (.var 2) (Q :: Rs)) ≤ k := by
    have key : ∀ (Rs : List CTerm) (h : CTerm), (∀ R ∈ Rs, MultiVar.count 3 R ≤ 1) →
        MultiVar.count 3 (capps h Rs) ≤ MultiVar.count 3 h + Rs.length := by
      intro Rs
      induction Rs with
      | nil => intro h _; exact Nat.le_refl _
      | cons R Rs ih =>
        intro h hR
        have h1 := ih (.app h R) (fun R' h => hR R' (by simp [h]))
        have h2 := hR R (by simp)
        simp only [MultiVar.count] at h1
        simp only [List.length_cons]
        have h3 : capps h (R :: Rs) = capps (.app h R) Rs := rfl
        rw [h3]; omega
    have h1 := key Rs (.app (.var 2) Q) r3
    simp only [MultiVar.count, qv 3 (by decide)] at h1
    have h3 : capps (.var 2) (Q :: Rs) = capps (.app (.var 2) Q) Rs := rfl
    rw [h3]; simp at h1; omega
  have tT : Layered.TailForm (2 :: List.replicate k 3) T := by
    obtain ⟨cs, hcs, e⟩ := Layered.closed_lab_tail closed 2
    refine ⟨cs, hcs, ?_⟩
    have key : ∀ (k : Nat) (h : CTerm), Layered.leaves (capps h (List.replicate k (.var 3))) =
        Layered.leaves h ++ List.replicate k (.var 3) := by
      intro k
      induction k with
      | zero => intro h; simp [HeadProof.capps]
      | succ k ih =>
        intro h
        have h3 : capps h (List.replicate (k + 1) (.var 3)) =
            capps (.app h (.var 3)) (List.replicate k (.var 3)) := rfl
        rw [h3, ih]; simp [Layered.leaves, List.replicate_succ]
    rw [hTdef, key, e]; simp
  -- 5. CL の主命題と、β の合流性
  obtain ⟨C, N, hN, oN, cN, wC⟩ := EtaSep.main_eta len tT hT q2 qv r2 c3
  obtain ⟨P', hP', eP'⟩ := hN0.simulate_red hP
  have cP' : countX P' = 2 := by
    simp only [countX] at cP ⊢; rw [eP'.mass_eq]; exact cP
  have other : BRed (tr (C.fill (Layered.erase Q))) (lfill C P') := by
    rw [← lfill_tr]
    apply lfill_red
    rw [tr_erase qv]
    exact hQ.trans hP'
  obtain ⟨d, hd, he⟩ := beta_confluence (tr_red hN) other
  have ed : d = tr N := by
    clear he
    induction hd with
    | refl => rfl
    | tail _ st ih => subst ih; exact False.elim ((onlyX_normal oN).2 _ st)
  subst ed
  have ne : NonErasing (lfill C P') := other.nonErasing (tr_nonErasing _)
  have hm := he.count_mono ne
  rw [lfill_count, cP', ← tr_count, cN] at hm
  omega

/-- 主定理の存在形。 -/
theorem not_exists_turing_fpc_betaEta :
    ¬ ∃ F : Term, Closed F ∧ BERed (.app (tr F) .x) (.app .x (.app (tr F) .x)) := by
  rintro ⟨F, closed, h⟩
  exact no_turing_fpc_betaEta F closed h

/-- β 版は βη 版から従う。 -/
theorem BRed.betaEta (h : BRed a b) : BERed a b := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih (.inl st)

example (F : Term) (closed : Closed F) :
    ¬ BRed (.app (tr F) .x) (.app .x (.app (tr F) .x)) :=
  fun h => no_turing_fpc_betaEta F closed h.betaEta

/-- 定義の確認1: Turing の不動点コンビネータでは、同じ形の βη 簡約が実際にある。 -/
theorem turing_betaEta :
    BERed (.app (.app turingX turingX) .x) (.app .x (.app (.app turingX turingX) .x)) :=
  turing_strong.betaEta

/-- 定義の確認2: Θ = W(B(BI)) では、⟦Θ⟧x →βη* xx に η が要る（k = 1 の例）。 -/
theorem eta_example :
    BERed (.app (tr (Term.W ⬝ (Term.B ⬝ (Term.B ⬝ Term.I)))) .x) (.app .x .x) := by
  have h1 : BRed (tr (Term.W ⬝ (Term.B ⬝ (Term.B ⬝ Term.I)) ⬝ Term.x))
      (tr (Term.B ⬝ Term.I ⬝ (Term.x ⬝ Term.x))) :=
    tr_red (.tail (.tail (.refl _) .w) .b)
  have h2 : BRed (tr (Term.B ⬝ Term.I ⬝ (Term.x ⬝ Term.x)))
      (.lam (.app (.app .x .x) (.bvar 0))) :=
    .tail (.tail (.tail (.refl _) (.appL .beta)) .beta) (.lam .beta)
  exact .tail (h1.trans h2).betaEta (.inr (.eta (.app .x .x)))

#print axioms eta_postponement
#print axioms EtaSep.main_eta
#print axioms no_turing_fpc_betaEta
#print axioms not_exists_turing_fpc_betaEta
#print axioms eta_example

end BWI.Beta
