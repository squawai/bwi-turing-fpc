import BWI

namespace BWI.Beta
open BWI

/-- λ項。束縛変数はde Bruijn添字、自由変数はCL版と同じく原子 x の一種類だけ。 -/
inductive LTerm where
  | bvar : Nat → LTerm
  | x : LTerm
  | lam : LTerm → LTerm
  | app : LTerm → LTerm → LTerm
  deriving DecidableEq, Repr

/-- 添字 c 以上の束縛変数を d だけ持ち上げる。 -/
def lift (d c : Nat) : LTerm → LTerm
  | .bvar n => if n < c then .bvar n else .bvar (n + d)
  | .x => .x
  | .lam M => .lam (lift d (c + 1) M)
  | .app M N => .app (lift d c M) (lift d c N)

/-- 添字 k に N を代入し、k より大きい添字を1つ下げる（β縮約用）。 -/
def inst (k : Nat) (N : LTerm) : LTerm → LTerm
  | .bvar n => if n < k then .bvar n else if n = k then lift k 0 N else .bvar (n - 1)
  | .x => .x
  | .lam M => .lam (inst (k + 1) N M)
  | .app M M' => .app (inst k N M) (inst k N M')

/-- 一段β簡約。λの下を含む任意の位置で簡約できる。 -/
inductive Beta : LTerm → LTerm → Prop
  | beta : Beta (.app (.lam M) N) (inst 0 N M)
  | appL : Beta a a' → Beta (.app a b) (.app a' b)
  | appR : Beta b b' → Beta (.app a b) (.app a b')
  | lam : Beta a a' → Beta (.lam a) (.lam a')

/-- 反射推移閉包（0段以上）。 -/
inductive BRed : LTerm → LTerm → Prop
  | refl (a) : BRed a a
  | tail : BRed a b → Beta b c → BRed a c

/-- BWI項のλ解釈。B = λabc.a(bc), W = λab.abb, I = λa.a。 -/
def tr : Term → LTerm
  | .B => .lam (.lam (.lam (.app (.bvar 2) (.app (.bvar 1) (.bvar 0)))))
  | .W => .lam (.lam (.app (.app (.bvar 1) (.bvar 0)) (.bvar 0)))
  | .I => .lam (.bvar 0)
  | .x => .x
  | .app a b => .app (tr a) (tr b)

def turingX : LTerm := .lam (.lam (.app (.bvar 0) (.app (.app (.bvar 1) (.bvar 1)) (.bvar 0))))

theorem turing_strong :
    BRed (.app (.app turingX turingX) .x) (.app .x (.app (.app turingX turingX) .x)) :=
  .tail (.tail (.refl _) (.appL .beta)) (by
    show Beta (.app (inst 0 turingX (.lam (.app (.bvar 0) (.app (.app (.bvar 1) (.bvar 1)) (.bvar 0))))) .x) _
    simp only [inst, lift, turingX]; exact .beta)

theorem tr_BWB :
    BRed (tr (Term.B ⬝ Term.W ⬝ Term.B)) (.lam (.lam (.app (.bvar 1) (.app (.bvar 0) (.bvar 0))))) :=
  .tail (.tail (.tail (.tail (.tail (.tail (.refl _) (.appL .beta)) .beta) (.lam .beta))
    (.lam (.lam (.appL (.appL .beta))))) (.lam (.lam (.appL .beta)))) (.lam (.lam .beta))

/-- Scope at binder depth n; the distinguished free atom x is allowed. -/
def Scoped (n : Nat) : LTerm → Prop
  | .bvar k => k < n
  | .x => True
  | .lam t => Scoped (n + 1) t
  | .app a b => Scoped n a ∧ Scoped n b

def LClosed (t : LTerm) : Prop := Scoped 0 t

theorem scoped_mono {t : LTerm} {n m : Nat} (h : Scoped n t) (hn : n ≤ m) :
    Scoped m t := by
  induction t generalizing n m with
  | bvar k => exact Nat.lt_of_lt_of_le h hn
  | x => trivial
  | lam t ih => exact ih h (by omega)
  | app a b ia ib => exact ⟨ia h.1 hn, ib h.2 hn⟩

theorem scoped_lift {t : LTerm} {c : Nat} (h : Scoped c t) (d : Nat) :
    lift d c t = t := by
  induction t generalizing c with
  | bvar n => simp [lift, show n < c from h]
  | x => rfl
  | lam t ih => simp only [lift]; rw [ih h]
  | app a b ia ib => simp only [lift]; rw [ia h.1, ib h.2]

theorem scoped_inst {t : LTerm} {k : Nat} (h : Scoped k t) (N : LTerm) :
    inst k N t = t := by
  induction t generalizing k with
  | bvar n => simp [inst, show n < k from h]
  | x => rfl
  | lam t ih => simp only [inst]; rw [ih h]
  | app a b ia ib => simp only [inst]; rw [ia h.1, ib h.2]

theorem tr_closed (t : Term) : LClosed (tr t) := by
  induction t <;> simp_all [tr, LClosed, Scoped]

theorem closed_lift {t : LTerm} (h : LClosed t) (d c : Nat) : lift d c t = t :=
  scoped_lift (scoped_mono h (Nat.zero_le _)) d

theorem closed_inst {t : LTerm} (h : LClosed t) (k : Nat) (N : LTerm) : inst k N t = t :=
  scoped_inst (scoped_mono h (Nat.zero_le _)) N

/-- Renaming and simultaneous substitution are auxiliary operations only. -/
def upRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

def ren (ρ : Nat → Nat) : LTerm → LTerm
  | .bvar n => .bvar (ρ n)
  | .x => .x
  | .lam t => .lam (ren (upRen ρ) t)
  | .app a b => .app (ren ρ a) (ren ρ b)

def upSub (σ : Nat → LTerm) : Nat → LTerm
  | 0 => .bvar 0
  | n + 1 => ren Nat.succ (σ n)

def sub (σ : Nat → LTerm) : LTerm → LTerm
  | .bvar n => σ n
  | .x => .x
  | .lam t => .lam (sub (upSub σ) t)
  | .app a b => .app (sub σ a) (sub σ b)

theorem upRen_comp (ρ τ : Nat → Nat) :
    (fun n => upRen ρ (upRen τ n)) = upRen (fun n => ρ (τ n)) := by
  funext n; cases n <;> rfl

theorem ren_ren (t : LTerm) (ρ τ : Nat → Nat) :
    ren ρ (ren τ t) = ren (fun n => ρ (τ n)) t := by
  induction t generalizing ρ τ with
  | bvar => rfl
  | x => rfl
  | lam t ih => simp only [ren, ih, upRen_comp]
  | app a b ia ib => simp only [ren, ia, ib]

theorem ren_id (t : LTerm) : ren id t = t := by
  have hu : upRen id = id := by funext n; cases n <;> rfl
  induction t <;> simp_all [ren]

theorem sub_ren (t : LTerm) (σ : Nat → LTerm) (ρ : Nat → Nat) :
    sub σ (ren ρ t) = sub (fun n => σ (ρ n)) t := by
  induction t generalizing σ ρ with
  | bvar => rfl
  | x => rfl
  | lam t ih =>
    simp only [ren, sub, ih]
    congr 2; funext n; cases n <;> rfl
  | app a b ia ib => simp only [ren, sub, ia, ib]

theorem ren_sub (t : LTerm) (ρ : Nat → Nat) (σ : Nat → LTerm) :
    ren ρ (sub σ t) = sub (fun n => ren ρ (σ n)) t := by
  induction t generalizing ρ σ with
  | bvar => rfl
  | x => rfl
  | lam t ih =>
    simp only [ren, sub, ih]
    congr 2; funext n; cases n with
    | zero => rfl
    | succ n => simp only [upSub, ren_ren]; rfl
  | app a b ia ib => simp only [ren, sub, ia, ib]

theorem sub_sub (t : LTerm) (σ τ : Nat → LTerm) :
    sub σ (sub τ t) = sub (fun n => sub σ (τ n)) t := by
  induction t generalizing σ τ with
  | bvar => rfl
  | x => rfl
  | lam t ih =>
    simp only [sub, ih]
    congr 2; funext n; cases n with
    | zero => rfl
    | succ n => simp only [upSub, sub_ren, ren_sub]
  | app a b ia ib => simp only [sub, ia, ib]

theorem sub_vars (t : LTerm) : sub LTerm.bvar t = t := by
  have hu : upSub LTerm.bvar = LTerm.bvar := by funext n; cases n <;> rfl
  induction t <;> simp_all [sub]

def bump (d c n : Nat) : Nat := if n < c then n else n + d

theorem lift_eq_ren (t : LTerm) (d c : Nat) : lift d c t = ren (bump d c) t := by
  have hu (c) : upRen (bump d c) = bump d (c + 1) := by
    funext n; cases n with
    | zero => simp [upRen, bump]
    | succ n => simp only [upRen, bump]; split <;> split <;> omega
  induction t generalizing c with
  | bvar n => simp only [lift, ren, bump]; split <;> rfl
  | x => rfl
  | lam t ih => simp only [lift, ren, hu, ih]
  | app a b ia ib => simp only [lift, ren, ia, ib]

theorem lift_lift_zero (t : LTerm) (a b : Nat) :
    lift a 0 (lift b 0 t) = lift (b + a) 0 t := by
  simp only [lift_eq_ren, ren_ren]
  congr 1; funext n; simp [bump]; omega

def instSub (k : Nat) (N : LTerm) (n : Nat) : LTerm :=
  if n < k then .bvar n else if n = k then lift k 0 N else .bvar (n - 1)

theorem upSub_instSub (k : Nat) (N : LTerm) :
    upSub (instSub k N) = instSub (k + 1) N := by
  funext n; cases n with
  | zero => simp [upSub, instSub]
  | succ n =>
    simp only [upSub, instSub]
    by_cases h : n < k
    · simp [h, show n + 1 < k + 1 by omega, ren]
    · by_cases e : n = k
      · subst n
        simp only [Nat.lt_irrefl, ↓reduceIte]
        have hs : Nat.succ = bump 1 0 := by funext n; simp [bump]
        rw [hs, ← lift_eq_ren, lift_lift_zero]
      · simp [h, e, show ¬ n + 1 < k + 1 by omega,
          ren]
        congr 1; omega

theorem inst_eq_sub (t : LTerm) (k : Nat) (N : LTerm) :
    inst k N t = sub (instSub k N) t := by
  induction t generalizing k with
  | bvar => rfl
  | x => rfl
  | lam t ih => simp only [inst, sub, upSub_instSub, ih]
  | app a b ia ib => simp only [inst, sub, ia, ib]

def consSub (N : LTerm) (σ : Nat → LTerm) : Nat → LTerm
  | 0 => N
  | n + 1 => σ n

theorem inst_zero_sub (t N : LTerm) : inst 0 N t = sub (consSub N LTerm.bvar) t := by
  rw [inst_eq_sub]
  have hb : bump 0 0 = id := by funext n; simp [bump]
  congr 1; funext n; cases n <;> simp [instSub, consSub, lift_eq_ren, hb, ren_id]

theorem sub_cons_shift (t N : LTerm) (σ : Nat → LTerm) :
    sub (consSub N σ) (ren Nat.succ t) = sub σ t := by
  rw [sub_ren]; rfl

theorem sub_inst (t N : LTerm) (σ : Nat → LTerm) :
    sub σ (inst 0 N t) = inst 0 (sub σ N) (sub (upSub σ) t) := by
  simp only [inst_zero_sub, sub_sub]
  congr 1; funext n; cases n with
  | zero => rfl
  | succ n => simp only [consSub, sub, upSub, sub_cons_shift, sub_vars]

theorem ren_inst (t N : LTerm) (ρ : Nat → Nat) :
    ren ρ (inst 0 N t) = inst 0 (ren ρ N) (ren (upRen ρ) t) := by
  simp only [inst_zero_sub, ren_sub, sub_ren]
  congr 1; funext n; cases n <;> rfl


section
variable {a b c a' b' : LTerm}

theorem BRed.single (h : Beta a b) : BRed a b := .tail (.refl _) h

theorem BRed.trans (h : BRed a b) (k : BRed b c) : BRed a c := by
  induction k with
  | refl => exact h
  | tail _ st ih => exact .tail ih st

theorem BRed.appL (h : BRed a b) (c : LTerm) : BRed (.app a c) (.app b c) := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih (.appL st)

theorem BRed.appR (h : BRed a b) (c : LTerm) : BRed (.app c a) (.app c b) := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih (.appR st)

theorem BRed.lam (h : BRed a b) : BRed (.lam a) (.lam b) := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih (.lam st)

theorem BRed.app (h : BRed a a') (k : BRed b b') :
    BRed (.app a b) (.app a' b') := (h.appL _).trans (k.appR _)

end

inductive Parallel : LTerm → LTerm → Prop
  | var (n) : Parallel (.bvar n) (.bvar n)
  | x : Parallel .x .x
  | lam : Parallel a a' → Parallel (.lam a) (.lam a')
  | app : Parallel a a' → Parallel b b' → Parallel (.app a b) (.app a' b')
  | beta : Parallel a a' → Parallel b b' → Parallel (.app (.lam a) b) (inst 0 b' a')

section
variable {a b c a' b' : LTerm}

theorem Parallel.refl (t : LTerm) : Parallel t t := by
  induction t with
  | bvar => exact .var _
  | x => exact .x
  | lam _ ih => exact .lam ih
  | app _ _ ia ib => exact .app ia ib

theorem Beta.parallel (h : Beta a b) : Parallel a b := by
  induction h with
  | beta => exact .beta (.refl _) (.refl _)
  | appL _ ih => exact .app ih (.refl _)
  | appR _ ih => exact .app (.refl _) ih
  | lam _ ih => exact .lam ih

theorem Parallel.red (h : Parallel a b) : BRed a b := by
  induction h with
  | var => exact .refl _
  | x => exact .refl _
  | lam _ ih => exact ih.lam
  | app _ _ ia ib => exact ia.app ib
  | beta _ _ ia ib => exact .tail (ia.lam.app ib) .beta

theorem Parallel.rename (h : Parallel a b) (ρ : Nat → Nat) :
    Parallel (ren ρ a) (ren ρ b) := by
  induction h generalizing ρ with
  | var => exact .var _
  | x => exact .x
  | lam _ ih => exact .lam (ih _)
  | app _ _ ia ib => exact .app (ia _) (ib _)
  | beta _ _ ia ib => rw [ren_inst]; exact .beta (ia _) (ib _)

theorem Parallel.substitute (h : Parallel a b) {σ τ : Nat → LTerm}
    (hs : ∀ n, Parallel (σ n) (τ n)) : Parallel (sub σ a) (sub τ b) := by
  have hu {σ τ : Nat → LTerm} (hs : ∀ n, Parallel (σ n) (τ n)) :
      ∀ n, Parallel (upSub σ n) (upSub τ n) := by
    intro n; cases n with
    | zero => exact .var _
    | succ n => exact (hs n).rename _
  induction h generalizing σ τ with
  | var n => exact hs n
  | x => exact .x
  | lam _ ih => exact .lam (ih (hu hs))
  | app _ _ ia ib => exact .app (ia hs) (ib hs)
  | beta _ _ ia ib => rw [sub_inst]; exact .beta (ia (hu hs)) (ib hs)

theorem Parallel.inst (h : Parallel a a') (k : Parallel b b') :
    Parallel (inst 0 b a) (inst 0 b' a') := by
  simp only [inst_zero_sub]
  apply h.substitute
  intro n; cases n with
  | zero => exact k
  | succ n => exact .var _

def developBeta : LTerm → LTerm
  | .bvar n => .bvar n
  | .x => .x
  | .lam t => .lam (developBeta t)
  | .app (.lam a) b => inst 0 (developBeta b) (developBeta a)
  | .app a b => .app (developBeta a) (developBeta b)

theorem Parallel.lam_inv (h : Parallel (.lam a) b) :
    ∃ b', b = .lam b' ∧ Parallel a b' := by
  cases h with | lam h => exact ⟨_, rfl, h⟩

theorem beta_triangle (h : Parallel a b) : Parallel b (developBeta a) := by
  induction h with
  | var => exact .var _
  | x => exact .x
  | lam _ ih => exact .lam ih
  | @app a a' b b' ha hb ia ib =>
    cases a with
    | lam a =>
      obtain ⟨c, rfl, _⟩ := ha.lam_inv
      obtain ⟨d, ed, hd⟩ := ia.lam_inv
      cases ed
      exact .beta hd ib
    | bvar n => exact .app ia ib
    | x => exact .app ia ib
    | app u v => exact .app ia ib
  | beta _ _ ia ib => exact ia.inst ib

theorem Parallel.diamond (h : Parallel a b) (k : Parallel a c) :
    ∃ d, Parallel b d ∧ Parallel c d := ⟨developBeta a, beta_triangle h, beta_triangle k⟩

end

inductive PRed : LTerm → LTerm → Prop
  | refl (a) : PRed a a
  | tail : PRed a b → Parallel b c → PRed a c

section
variable {a b c a' b' : LTerm}

theorem BRed.parallel (h : BRed a b) : PRed a b := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih st.parallel

theorem PRed.red (h : PRed a b) : BRed a b := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact ih.trans st.red

theorem parallel_strip (h : Parallel a b) (k : PRed a c) :
    ∃ d, PRed b d ∧ Parallel c d := by
  induction k with
  | refl => exact ⟨_, .refl _, h⟩
  | tail _ st ih =>
    obtain ⟨d, hd, he⟩ := ih
    obtain ⟨e, hb, hc⟩ := he.diamond st
    exact ⟨e, .tail hd hb, hc⟩

theorem parallel_confluence (h : PRed a b) (k : PRed a c) :
    ∃ d, PRed b d ∧ PRed c d := by
  induction h generalizing c with
  | refl => exact ⟨_, k, .refl _⟩
  | tail _ st ih =>
    obtain ⟨d, hd, he⟩ := ih k
    obtain ⟨e, hb, hc⟩ := parallel_strip st hd
    exact ⟨e, hb, .tail he hc⟩

theorem beta_confluence (h : BRed a b) (k : BRed a c) :
    ∃ d, BRed b d ∧ BRed c d := by
  obtain ⟨d, hd, he⟩ := parallel_confluence h.parallel k.parallel
  exact ⟨d, hd.red, he.red⟩


end

/-- Weighted free occurrences, with locally bound variables assigned weight zero. -/
def mass (w : Nat → Nat) (z : Nat) : LTerm → Nat
  | .bvar n => w n
  | .x => z
  | .lam t => mass (fun n => match n with | 0 => 0 | k + 1 => w k) z t
  | .app a b => mass w z a + mass w z b

def countX (t : LTerm) : Nat := mass (fun _ => 0) 1 t

def occ (k : Nat) (t : LTerm) : Nat := mass (fun n => if n = k then 1 else 0) 0 t

def NonErasing : LTerm → Prop
  | .bvar _ => True
  | .x => True
  | .lam t => NonErasing t ∧ 0 < occ 0 t
  | .app a b => NonErasing a ∧ NonErasing b

theorem mass_ren (t : LTerm) (w : Nat → Nat) (z : Nat) (ρ : Nat → Nat) :
    mass w z (ren ρ t) = mass (fun n => w (ρ n)) z t := by
  induction t generalizing w ρ with
  | bvar => rfl
  | x => rfl
  | lam t ih =>
    simp only [ren, mass, ih]
    congr 1; funext n; cases n <;> rfl
  | app a b ia ib => simp only [ren, mass, ia, ib]

theorem mass_sub (t : LTerm) (w : Nat → Nat) (z : Nat) (σ : Nat → LTerm) :
    mass w z (sub σ t) = mass (fun n => mass w z (σ n)) z t := by
  induction t generalizing w σ with
  | bvar => rfl
  | x => rfl
  | lam t ih =>
    simp only [sub, mass, ih]
    congr 1; funext n; cases n with
    | zero => rfl
    | succ n => simp only [upSub, mass_ren]
  | app a b ia ib => simp only [sub, mass, ia, ib]

theorem mass_zero (t : LTerm) : mass (fun _ => 0) 0 t = 0 := by
  have hz : (fun n => match n with | 0 => 0 | k + 1 => (0 : Nat)) = fun _ => 0 := by
    funext n; cases n <;> rfl
  induction t <;> simp_all [mass]

theorem mass_add (t : LTerm) (u w : Nat → Nat) (v z : Nat) :
    mass (fun n => u n + w n) (v + z) t = mass u v t + mass w z t := by
  induction t generalizing u w with
  | bvar => rfl
  | x => rfl
  | lam t ih =>
    simp only [mass]
    rw [← ih]
    congr 1; funext n; cases n <;> rfl
  | app a b ia ib => simp only [mass, ia, ib]; omega

theorem mass_mul (t : LTerm) (w : Nat → Nat) (z d : Nat) :
    mass (fun n => w n * d) (z * d) t = mass w z t * d := by
  induction t generalizing w with
  | bvar => rfl
  | x => rfl
  | lam t ih =>
    simp only [mass]
    rw [← ih]
    congr 1; funext n; cases n <;> simp
  | app a b ia ib => simp only [mass, ia, ib, Nat.add_mul]

theorem occ_rename_up (t : LTerm) (ρ : Nat → Nat) :
    occ 0 (ren (upRen ρ) t) = occ 0 t := by
  simp only [occ, mass_ren]
  congr 1; funext n; cases n <;> simp [upRen]

theorem occ_sub_up (t : LTerm) (σ : Nat → LTerm) :
    occ 0 (sub (upSub σ) t) = occ 0 t := by
  simp only [occ, mass_sub]
  congr 1; funext n; cases n with
  | zero => simp [upSub, mass]
  | succ n => simp [upSub, mass_ren, mass_zero]

theorem nonErasing_ren {t : LTerm} (h : NonErasing t) (ρ : Nat → Nat) :
    NonErasing (ren ρ t) := by
  induction t generalizing ρ with
  | bvar => trivial
  | x => trivial
  | lam t ih => exact ⟨ih h.1 _, by rw [occ_rename_up]; exact h.2⟩
  | app a b ia ib => exact ⟨ia h.1 _, ib h.2 _⟩

theorem nonErasing_sub {t : LTerm} (h : NonErasing t) (σ : Nat → LTerm)
    (hs : ∀ n, NonErasing (σ n)) : NonErasing (sub σ t) := by
  induction t generalizing σ with
  | bvar n => exact hs n
  | x => trivial
  | lam t ih =>
    refine ⟨ih h.1 _ ?_, ?_⟩
    · intro n; cases n with
      | zero => trivial
      | succ n => exact nonErasing_ren (hs n) _
    · rw [occ_sub_up]; exact h.2
  | app a b ia ib => exact ⟨ia h.1 _ hs, ib h.2 _ hs⟩

theorem mass_inst (t N : LTerm) (w : Nat → Nat) (z : Nat) :
    mass w z (inst 0 N t) = mass w z (.lam t) + occ 0 t * mass w z N := by
  rw [inst_zero_sub, mass_sub]
  have hw : (fun n => mass w z (consSub N LTerm.bvar n)) =
      (fun n => (match n with | 0 => 0 | k + 1 => w k) +
        (if n = 0 then 1 else 0) * mass w z N) := by
    funext n; cases n <;> simp [consSub, mass]
  rw [hw, ← Nat.add_zero z, mass_add]
  simp only [Nat.add_zero]
  have hm := mass_mul t (fun n => if n = 0 then 1 else 0) 0 (mass w z N)
  simp only [Nat.zero_mul] at hm
  rw [hm]
  rfl

theorem Beta.mass_mono {a b : LTerm} (h : Beta a b) (ha : NonErasing a)
    (w : Nat → Nat) (z : Nat) : mass w z a ≤ mass w z b := by
  induction h generalizing w with
  | @beta M N =>
    rw [mass_inst]
    have hm := Nat.mul_le_mul_right (mass w z N) ha.1.2
    simp only [mass]
    omega
  | appL _ ih => exact Nat.add_le_add_right (ih ha.1 w) _
  | appR _ ih => exact Nat.add_le_add_left (ih ha.2 w) _
  | lam _ ih => exact ih ha.1 _

theorem Beta.nonErasing {a b : LTerm} (h : Beta a b) (ha : NonErasing a) : NonErasing b := by
  induction h with
  | beta =>
    rw [inst_zero_sub]
    apply nonErasing_sub ha.1.1
    intro n; cases n with
    | zero => exact ha.2
    | succ => trivial
  | appL _ ih => exact ⟨ih ha.1, ha.2⟩
  | appR _ ih => exact ⟨ha.1, ih ha.2⟩
  | lam h ih =>
    exact ⟨ih ha.1, Nat.lt_of_lt_of_le ha.2 (h.mass_mono ha.1 _ 0)⟩


theorem BRed.nonErasing {a b : LTerm} (h : BRed a b) (ha : NonErasing a) : NonErasing b := by
  induction h with
  | refl => exact ha
  | tail _ st ih => exact st.nonErasing ih

theorem BRed.mass_mono {a b : LTerm} (h : BRed a b) (ha : NonErasing a)
    (w : Nat → Nat) (z : Nat) : mass w z a ≤ mass w z b := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail red st ih => exact Nat.le_trans ih (st.mass_mono (red.nonErasing ha) w z)

theorem BRed.count_mono {a b : LTerm} (h : BRed a b) (ha : NonErasing a) :
    countX a ≤ countX b := h.mass_mono ha _ _

theorem Beta.mass_zero {a b : LTerm} (h : Beta a b) (w : Nat → Nat) (z : Nat)
    (ha : mass w z a = 0) : mass w z b = 0 := by
  induction h generalizing w with
  | beta => rw [mass_inst]; simp only [mass, Nat.add_eq_zero_iff] at ha; simp [mass, ha.1, ha.2]
  | appL _ ih => simp only [mass, Nat.add_eq_zero_iff] at ha ⊢; exact ⟨ih w ha.1, ha.2⟩
  | appR _ ih => simp only [mass, Nat.add_eq_zero_iff] at ha ⊢; exact ⟨ha.1, ih w ha.2⟩
  | lam _ ih => exact ih _ ha

theorem BRed.count_zero {a b : LTerm} (h : BRed a b) (ha : countX a = 0) : countX b = 0 := by
  induction h with
  | refl => exact ha
  | tail _ st ih => exact st.mass_zero _ _ ih

theorem tr_nonErasing (t : Term) : NonErasing (tr t) := by
  induction t <;> simp_all [tr, NonErasing, occ, mass]

theorem tr_count (t : Term) : count t = countX (tr t) := by
  induction t <;> simp_all [tr, count, countX, mass]

theorem tr_step {a b : Term} (h : Step a b) : BRed (tr a) (tr b) := by
  induction h with
  | @b a b c =>
    have seq := BRed.tail (BRed.tail (BRed.single (Beta.appL (Beta.appL
      (Beta.beta (M := .lam (.lam (.app (.bvar 2) (.app (.bvar 1) (.bvar 0))))) (N := tr a))
      (b := tr b)) (b := tr c))) (Beta.appL .beta)) Beta.beta
    simpa [tr, inst, lift, closed_lift (tr_closed a), closed_lift (tr_closed b),
        closed_inst (tr_closed a), closed_inst (tr_closed b), closed_lift (tr_closed c)] using seq
  | @w a b =>
    have seq := BRed.tail (BRed.single (Beta.appL
      (Beta.beta (M := .lam (.app (.app (.bvar 1) (.bvar 0)) (.bvar 0))) (N := tr a))
      (b := tr b))) Beta.beta
    simpa [tr, inst, lift, closed_lift (tr_closed a), closed_inst (tr_closed a), closed_lift (tr_closed b)] using seq
  | @i a =>
    exact .single (by simpa [tr, inst, closed_lift (tr_closed a)] using
      (Beta.beta (M := .bvar 0) (N := tr a)))
  | left _ ih => exact ih.appL _
  | right _ ih => exact ih.appR _

theorem tr_red {a b : Term} (h : Red a b) : BRed (tr a) (tr b) := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact ih.trans (tr_step st)

theorem tr_context (C : Ctx) {a b : Term} (h : BRed (tr a) (tr b)) :
    BRed (tr (C.fill a)) (tr (C.fill b)) := by
  induction C with
  | hole => exact h
  | left C t ih => exact ih.appL _
  | right t C ih => exact ih.appR _


/-- Weak head steps never descend under a lambda. They suffice at the x-headed endpoint. -/
inductive WeakHead : LTerm → LTerm → Prop
  | beta : WeakHead (.app (.lam M) N) (inst 0 N M)
  | appL : WeakHead a a' → WeakHead (.app a b) (.app a' b)

inductive WRed : LTerm → LTerm → Prop
  | refl (a) : WRed a a
  | tail : WRed a b → WeakHead b c → WRed a c

section
variable {a b c a' b' : LTerm}

theorem WeakHead.betaStep (h : WeakHead a b) : Beta a b := by
  induction h with
  | beta => exact .beta
  | appL _ ih => exact .appL ih

theorem WeakHead.rename (h : WeakHead a b) (ρ : Nat → Nat) :
    WeakHead (ren ρ a) (ren ρ b) := by
  induction h with
  | beta => rw [ren_inst]; exact .beta
  | appL _ ih => exact .appL ih

theorem WeakHead.substitute (h : WeakHead a b) (σ : Nat → LTerm) :
    WeakHead (sub σ a) (sub σ b) := by
  induction h with
  | beta => rw [sub_inst]; exact .beta
  | appL _ ih => exact .appL ih

theorem WRed.single (h : WeakHead a b) : WRed a b := .tail (.refl _) h

theorem WRed.trans (h : WRed a b) (k : WRed b c) : WRed a c := by
  induction k with
  | refl => exact h
  | tail _ st ih => exact .tail ih st

theorem WRed.appL (h : WRed a b) (c : LTerm) : WRed (.app a c) (.app b c) := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih (.appL st)

theorem WRed.red (h : WRed a b) : BRed a b := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih st.betaStep
end

/-- Standard reductions: head steps precede descent into the two subterms. -/
inductive Standard : LTerm → LTerm → Prop
  | var (n) : Standard (.bvar n) (.bvar n)
  | x : Standard .x .x
  | lam : Standard a a' → Standard (.lam a) (.lam a')
  | app : Standard a a' → Standard b b' → Standard (.app a b) (.app a' b')
  | head : WeakHead a b → Standard b c → Standard a c

section
variable {a b c a' b' : LTerm}

theorem Standard.refl (t : LTerm) : Standard t t := by
  induction t with
  | bvar => exact .var _
  | x => exact .x
  | lam _ ih => exact .lam ih
  | app _ _ ia ib => exact .app ia ib

theorem Standard.prepend (h : WRed a b) (k : Standard b c) : Standard a c := by
  induction h with
  | refl => exact k
  | tail _ st ih => exact ih (.head st k)

theorem Standard.red (h : Standard a b) : BRed a b := by
  induction h with
  | var => exact .refl _
  | x => exact .refl _
  | lam _ ih => exact ih.lam
  | app _ _ ia ib => exact ia.app ib
  | head st _ ih => exact (BRed.single st.betaStep).trans ih

theorem Standard.rename (h : Standard a b) (ρ : Nat → Nat) :
    Standard (ren ρ a) (ren ρ b) := by
  induction h generalizing ρ with
  | var => exact .var _
  | x => exact .x
  | lam _ ih => exact .lam (ih _)
  | app _ _ ia ib => exact .app (ia _) (ib _)
  | head st _ ih => exact .head (st.rename _) (ih _)

theorem Standard.substitute (h : Standard a b) {σ τ : Nat → LTerm}
    (hs : ∀ n, Standard (σ n) (τ n)) : Standard (sub σ a) (sub τ b) := by
  induction h generalizing σ τ with
  | var n => exact hs n
  | x => exact .x
  | lam _ ih =>
    apply Standard.lam; apply ih
    intro n; cases n with
    | zero => exact .var _
    | succ n => exact (hs n).rename _
  | app _ _ ia ib => exact .app (ia hs) (ib hs)
  | head st _ ih => exact .head (st.substitute _) (ih hs)

theorem Standard.inst (h : Standard a a') (k : Standard b b') :
    Standard (inst 0 b a) (inst 0 b' a') := by
  simp only [inst_zero_sub]
  apply h.substitute
  intro n; cases n with
  | zero => exact k
  | succ n => exact .var _

theorem Standard.app_inv (h : Standard a (.app b c)) :
    ∃ u v, WRed a (.app u v) ∧ Standard u b ∧ Standard v c := by
  generalize he : LTerm.app b c = t at h
  induction h with
  | app hb hc => cases he; exact ⟨_, _, .refl _, hb, hc⟩
  | head st h ih =>
    obtain ⟨u, v, hu, hb, hc⟩ := ih he
    exact ⟨u, v, (WRed.single st).trans hu, hb, hc⟩
  | var => cases he
  | x => cases he
  | lam => cases he

theorem Standard.lam_inv (h : Standard a (.lam b)) :
    ∃ u, WRed a (.lam u) ∧ Standard u b := by
  generalize he : LTerm.lam b = t at h
  induction h with
  | lam hb => cases he; exact ⟨_, .refl _, hb⟩
  | head st h ih =>
    obtain ⟨u, hu, hb⟩ := ih he
    exact ⟨u, (WRed.single st).trans hu, hb⟩
  | var => cases he
  | x => cases he
  | app => cases he

theorem Standard.x_inv (h : Standard a .x) : WRed a .x := by
  generalize he : LTerm.x = t at h
  induction h with
  | x => exact .refl _
  | head st h ih => exact (WRed.single st).trans (ih he)
  | var => cases he
  | lam => cases he
  | app => cases he

theorem Standard.append_step (h : Standard a b) (st : Beta b c) : Standard a c := by
  induction st generalizing a with
  | beta =>
    obtain ⟨u, v, hu, hb, hc⟩ := h.app_inv
    obtain ⟨w, hw, hs⟩ := hb.lam_inv
    exact Standard.prepend (hu.trans ((hw.appL v).trans (.single .beta))) (hs.inst hc)
  | appL st ih =>
    obtain ⟨u, v, hu, hb, hc⟩ := h.app_inv
    exact Standard.prepend hu (.app (ih hb) hc)
  | appR st ih =>
    obtain ⟨u, v, hu, hb, hc⟩ := h.app_inv
    exact Standard.prepend hu (.app hb (ih hc))
  | lam st ih =>
    obtain ⟨u, hu, hb⟩ := h.lam_inv
    exact Standard.prepend hu (.lam (ih hb))

theorem BRed.standard (h : BRed a b) : Standard a b := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact ih.append_step st

theorem head_decomposition (h : BRed a (.app .x b)) :
    ∃ b₀, WRed a (.app .x b₀) ∧ BRed b₀ b := by
  obtain ⟨u, v, hu, hx, hb⟩ := h.standard.app_inv
  exact ⟨v, hu.trans (hx.x_inv.appL v), hb.red⟩
end


inductive WPath : Nat → LTerm → LTerm → Prop
  | refl (a) : WPath 0 a a
  | cons : WeakHead a b → WPath n b c → WPath (n + 1) a c

section
variable {a b c : LTerm} {n k : Nat}

theorem WeakHead.deterministic (h : WeakHead a b) (g : WeakHead a c) : b = c := by
  induction h generalizing c with
  | beta => cases g with
    | beta => rfl
    | appL g => cases g
  | appL h ih => cases g with
    | beta => cases h
    | appL g => exact congrArg (fun t => LTerm.app t _) (ih g)

theorem WPath.trans (h : WPath n a b) (g : WPath k b c) : WPath (k + n) a c := by
  induction h with
  | refl => exact g
  | cons st _ ih => exact .cons st (ih g)

theorem WPath.appL (h : WPath n a b) (c : LTerm) : WPath n (.app a c) (.app b c) := by
  induction h with
  | refl => exact .refl _
  | cons st _ ih => exact .cons (.appL st) ih

theorem WPath.red (h : WPath n a b) : WRed a b := by
  induction h with
  | refl => exact .refl _
  | cons st _ ih => exact (WRed.single st).trans ih

theorem WRed.path (h : WRed a b) : ∃ n, WPath n a b := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | tail _ st ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨1 + n, hn.trans (.cons st (.refl _))⟩

theorem WPath.cancel (pre : WPath k a b) (h : WPath n a c)
    (hc : ∀ d, ¬ WeakHead c d) : ∃ m, n = m + k ∧ WPath m b c := by
  induction pre generalizing n with
  | refl => exact ⟨n, rfl, h⟩
  | cons st tail ih =>
    cases h with
    | refl => exact False.elim (hc _ st)
    | cons st' tail' =>
      cases st.deterministic st'
      obtain ⟨m, he, hm⟩ := ih tail'
      exact ⟨m, by omega, hm⟩

theorem weak_xapp_normal (t : LTerm) : ∀ u, ¬ WeakHead (.app .x t) u := by
  intro u h; cases h with | appL h => cases h

theorem WPath.eq_of_normal (h : WPath n a b) (hn : ∀ d, ¬ WeakHead a d) : a = b := by
  cases h with
  | refl => rfl
  | cons st _ => exact False.elim (hn _ st)

theorem WPath.lam_stuck (h : WPath n (.lam a) b) : b = .lam a := by
  cases h with
  | refl => rfl
  | cons st _ => cases st
end

/-- The CL weak-head normal forms that translate to an abstraction. -/
inductive PartialCL : Term → Prop
  | b : PartialCL .B
  | ba : PartialCL (.B ⬝ a)
  | bab : PartialCL (.B ⬝ a ⬝ b)
  | w : PartialCL .W
  | wa : PartialCL (.W ⬝ a)
  | i : PartialCL .I

inductive NeutralCL : Term → Prop
  | x : NeutralCL .x
  | app : NeutralCL a → NeutralCL (a ⬝ b)

theorem partial_to_lam {t : Term} (h : PartialCL t) :
    ∃ n a, WPath n (tr t) (.lam a) := by
  cases h with
  | b => exact ⟨0, _, .refl _⟩
  | ba => exact ⟨1, _, .cons .beta (.refl _)⟩
  | bab => exact ⟨2, _, .cons (.appL .beta) (.cons .beta (.refl _))⟩
  | w => exact ⟨0, _, .refl _⟩
  | wa => exact ⟨1, _, .cons .beta (.refl _)⟩
  | i => exact ⟨0, _, .refl _⟩

theorem neutral_stuck {t : Term} (h : NeutralCL t) : ∀ u, ¬ WeakHead (tr t) u := by
  induction h with
  | x => intro u st; cases st
  | @app a b ha ih =>
    have hnlam : ∀ v, tr a ≠ .lam v := by
      intro v; cases ha <;> simp [tr]
    intro u st
    change WeakHead (.app (tr a) (tr b)) u at st
    generalize he : tr a = l at st
    cases st with
    | appL st => exact ih _ (by rw [he]; exact st)
    | beta => exact hnlam _ he

theorem tr_b_path (a b c : Term) :
    WPath 3 (tr (.B ⬝ a ⬝ b ⬝ c)) (tr (a ⬝ (b ⬝ c))) := by
  have seq := WPath.cons (WeakHead.appL (WeakHead.appL
    (WeakHead.beta (M := .lam (.lam (.app (.bvar 2) (.app (.bvar 1) (.bvar 0)))))
      (N := tr a)) (b := tr b)) (b := tr c))
    (WPath.cons (WeakHead.appL WeakHead.beta) (WPath.cons WeakHead.beta (WPath.refl _)))
  simpa [tr, inst, lift, closed_lift (tr_closed a), closed_lift (tr_closed b),
    closed_lift (tr_closed c), closed_inst (tr_closed a), closed_inst (tr_closed b)] using seq

theorem tr_w_path (a b : Term) :
    WPath 2 (tr (.W ⬝ a ⬝ b)) (tr (a ⬝ b ⬝ b)) := by
  have seq := WPath.cons (WeakHead.appL
    (WeakHead.beta (M := .lam (.app (.app (.bvar 1) (.bvar 0)) (.bvar 0))) (N := tr a))
    (b := tr b)) (WPath.cons WeakHead.beta (WPath.refl _))
  simpa [tr, inst, lift, closed_lift (tr_closed a), closed_lift (tr_closed b),
    closed_inst (tr_closed a)] using seq

theorem tr_i_path (a : Term) : WPath 1 (tr (.I ⬝ a)) (tr a) := by
  have seq := WPath.cons (WeakHead.beta (M := .bvar 0) (N := tr a)) (WPath.refl _)
  simpa [tr, inst, closed_lift (tr_closed a)] using seq

theorem cl_head_cases (t : Term) : PartialCL t ∨ NeutralCL t ∨
    ∃ u k, 0 < k ∧ Step t u ∧ WPath k (tr t) (tr u) := by
  induction t with
  | B => exact .inl .b
  | W => exact .inl .w
  | I => exact .inl .i
  | x => exact .inr (.inl .x)
  | app a b ia _ =>
    rcases ia with hp | hn | ⟨u, k, hk, st, path⟩
    · cases hp with
      | b => exact .inl .ba
      | ba => exact .inl .bab
      | bab => exact .inr (.inr ⟨_, 3, by decide, .b, tr_b_path _ _ _⟩)
      | w => exact .inl .wa
      | wa => exact .inr (.inr ⟨_, 2, by decide, .w, tr_w_path _ _⟩)
      | i => exact .inr (.inr ⟨_, 1, by decide, .i, tr_i_path _⟩)
    · exact .inr (.inl (.app hn))
    · exact .inr (.inr ⟨u ⬝ b, k, hk, .left st, path.appL _⟩)

theorem tr_x_inv {t : Term} (h : tr t = .x) : t = .x := by
  cases t <;> simp_all [tr]

theorem tr_xapp_inv {t : Term} {N : LTerm} (h : tr t = .app .x N) :
    ∃ Q, t = .x ⬝ Q ∧ tr Q = N := by
  cases t <;> simp only [tr] at h
  all_goals try cases h
  case app a b =>
    obtain ⟨ha, hb⟩ := LTerm.app.inj h
    cases tr_x_inv ha
    exact ⟨b, rfl, hb⟩

theorem head_correspondence_path (n : Nat) (t : Term) (N : LTerm)
    (h : WPath n (tr t) (.app .x N)) :
    ∃ Q, Red t (.x ⬝ Q) ∧ tr Q = N := by
  induction n using Nat.strongRecOn generalizing t N with
  | ind n ih =>
    rcases cl_head_cases t with hp | hn | ⟨u, k, hk, st, path⟩
    · obtain ⟨k, a, path⟩ := partial_to_lam hp
      obtain ⟨m, _, rest⟩ := path.cancel h (weak_xapp_normal N)
      have he := rest.lam_stuck
      cases he
    · have he : tr t = .app .x N := h.eq_of_normal (neutral_stuck hn)
      obtain ⟨Q, rfl, hQ⟩ := tr_xapp_inv he
      exact ⟨Q, .refl _, hQ⟩
    · obtain ⟨m, he, rest⟩ := path.cancel h (weak_xapp_normal N)
      obtain ⟨Q, hr, hQ⟩ := ih m (by omega) u N rest
      exact ⟨Q, (Star.single st).trans hr, hQ⟩

theorem head_correspondence {t : Term} {N : LTerm}
    (h : WRed (tr t) (.app .x N)) : ∃ Q, Red t (.x ⬝ Q) ∧ tr Q = N := by
  obtain ⟨n, hn⟩ := h.path
  exact head_correspondence_path n t N hn



/-- Head reduction also descends below lambdas, but contracts a root redex first. -/
inductive Head : LTerm → LTerm → Prop
  | beta : Head (.app (.lam M) N) (inst 0 N M)
  | lam : Head a a' → Head (.lam a) (.lam a')
  | appL : (∀ t, a ≠ .lam t) → Head a a' → Head (.app a b) (.app a' b)

inductive HRed : LTerm → LTerm → Prop
  | refl (a) : HRed a a
  | tail : HRed a b → Head b c → HRed a c

section
variable {a b : LTerm}

theorem WeakHead.not_lam (h : WeakHead a b) : ∀ t, a ≠ .lam t := by
  cases h <;> intro t he <;> cases he

theorem WeakHead.head (h : WeakHead a b) : Head a b := by
  induction h with
  | beta => exact .beta
  | appL st ih => exact .appL st.not_lam ih

theorem WRed.head (h : WRed a b) : HRed a b := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih st.head

theorem Head.not_lam_source (h : Head a b) (hb : ∀ t, b ≠ .lam t) :
    ∀ t, a ≠ .lam t := by
  cases h with
  | beta => intro t he; cases he
  | appL => intro t he; cases he
  | lam => exact False.elim (hb _ rfl)

theorem Head.weak (h : Head a b) (ha : ∀ t, a ≠ .lam t) : WeakHead a b := by
  induction h with
  | beta => exact .beta
  | lam => exact False.elim (ha _ rfl)
  | appL hn _ ih => exact .appL (ih hn)

theorem HRed.weak (h : HRed a b) (hb : ∀ t, b ≠ .lam t) : WRed a b := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih =>
    have hn := st.not_lam_source hb
    exact .tail (ih hn) (st.weak hn)

theorem head_decomposition_full (h : BRed a (.app .x b)) :
    ∃ b₀, HRed a (.app .x b₀) ∧ BRed b₀ b := by
  obtain ⟨b₀, hh, hr⟩ := head_decomposition h
  exact ⟨b₀, hh.head, hr⟩

theorem head_correspondence_full {t : Term} {N : LTerm}
    (h : HRed (tr t) (.app .x N)) : ∃ Q, Red t (.x ⬝ Q) ∧ tr Q = N := by
  exact head_correspondence (h.weak (by intro u he; cases he))
end


theorem beta_x_irred {a : LTerm} (h : Beta .x a) : False := by cases h

theorem beta_xx_irred {a : LTerm} (h : Beta (.app .x .x) a) : False := by
  cases h with
  | appL h => exact beta_x_irred h
  | appR h => exact beta_x_irred h

theorem beta_xx_normal {a : LTerm} (h : BRed (.app .x .x) a) : a = .app .x .x := by
  induction h with
  | refl => rfl
  | tail _ st ih => subst ih; exact False.elim (beta_xx_irred st)

/-- No closed BWI term has the specified syntactically recurrent beta unfolding. -/
theorem no_turing_fpc_beta (F : Term) (closed : Closed F) :
    ¬ BRed (.app (tr F) .x) (.app .x (.app (tr F) .x)) := by
  intro h
  have hF : count F = 0 := closed
  have hFx : countX (tr (F ⬝ Term.x)) = 1 := by rw [← tr_count]; simp [count, hF]
  obtain ⟨N, head, innerBeta⟩ := head_decomposition h
  obtain ⟨Q, hCL, hQ⟩ := head_correspondence (t := F ⬝ Term.x) head
  rw [← hQ] at innerBeta
  have hcount : count Q = 1 := by
    have hle := innerBeta.count_mono (tr_nonErasing Q)
    change countX (tr Q) ≤ countX (tr (F ⬝ Term.x)) at hle
    rw [hFx, ← tr_count] at hle
    have hn : count Q ≠ 0 := by
      intro hz
      have he := innerBeta.count_zero (by rw [← tr_count]; exact hz)
      change countX (tr (F ⬝ Term.x)) = 0 at he
      omega
    omega
  have ht : count (Term.x ⬝ Q) = 2 := by simp [count, hcount]
  obtain ⟨u, v, hu, st, hv, rest⟩ := first_split (One.app closed .var) hCL ht
  obtain ⟨s, q, C, hs, hq, eq, ec, wc⟩ := hu.split st hv
  rw [eq] at rest
  obtain ⟨s', q', hs', _, outer, inner, endpoint⟩ :=
    hs.separate_red hq.count_eq rest (by omega)
  obtain ⟨es, eq'⟩ := hs'.endpoint endpoint.symm
  rw [es] at outer
  rw [eq'] at inner
  have other : BRed (tr s) (tr (C.fill (Term.x ⬝ (F ⬝ Term.x)))) := by
    rw [ec]
    exact tr_context C ((tr_red inner).trans (innerBeta.trans h))
  obtain ⟨d, hd, he⟩ := beta_confluence (tr_red outer) other
  have ed := beta_xx_normal hd
  rw [ed] at he
  have hm := he.count_mono (tr_nonErasing _)
  rw [← tr_count, C.count_fill, wc] at hm
  simp [count, hF, countX, mass] at hm

theorem not_exists_turing_fpc_beta :
    ¬ ∃ F : Term, Closed F ∧ BRed (.app (tr F) .x) (.app .x (.app (tr F) .x)) := by
  rintro ⟨F, closed, h⟩
  exact no_turing_fpc_beta F closed h

#check no_turing_fpc_beta
#print axioms no_turing_fpc_beta
#print axioms not_exists_turing_fpc_beta
#print axioms turing_strong
#print axioms tr_BWB


end BWI.Beta
