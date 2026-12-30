import Std

/-! BWI reduction on finite raw terms with one distinguished fresh variable.
    Closed terms use only B, W, I and application. No quotient or eta rule. -/
namespace BWI

inductive Term where
  | B | W | I | x
  | app : Term → Term → Term
  deriving DecidableEq, Repr
open Term
infixl:70 " ⬝ " => Term.app

def count : Term → Nat
  | .x => 1
  | .app a b => count a + count b
  | _ => 0

def Closed (t : Term) : Prop := count t = 0

inductive Step : Term → Term → Prop
  | b : Step (B ⬝ a ⬝ b ⬝ c) (a ⬝ (b ⬝ c))
  | w : Step (W ⬝ a ⬝ b) (a ⬝ b ⬝ b)
  | i : Step (I ⬝ a) a
  | left : Step a a' → Step (a ⬝ b) (a' ⬝ b)
  | right : Step b b' → Step (a ⬝ b) (a ⬝ b')

inductive Star (r : Term → Term → Prop) : Term → Term → Prop
  | refl (a) : Star r a a
  | tail : Star r a b → r b c → Star r a c
abbrev Red := Star Step

section
variable {a b c a' b' t : Term}
variable {r s : Term → Term → Prop}

namespace Star
 theorem single (h : r a b) : Star r a b := .tail (.refl _) h
 theorem trans (h : Star r a b) (k : Star r b c) : Star r a c := by
  induction k with
  | refl => exact h
  | tail _ step ih => exact .tail ih step
 theorem map (h : Star r a b) (f : Term → Term)
     (hf : ∀ {u v}, r u v → s (f u) (f v)) : Star s (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih => exact .tail ih (hf step)
 theorem lift (h : Star r a b) (hf : ∀ {u v}, r u v → Star s u v) : Star s a b := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih => exact ih.trans (hf step)
end Star

 theorem Red.left (h : Red a b) (c) : Red (a ⬝ c) (b ⬝ c) :=
  h.map (· ⬝ c) (fun h => .left h)
 theorem Red.right (h : Red a b) (c) : Red (c ⬝ a) (c ⬝ b) :=
  h.map (c ⬝ ·) (fun h => .right h)
 theorem Red.app (h : Red a a') (k : Red b b') : Red (a ⬝ b) (a' ⬝ b') :=
  (h.left b).trans (k.right a')

 theorem Step.mono (h : Step a b) : count a ≤ count b := by
  induction h <;> simp_all [count] <;> omega
 theorem Red.mono (h : Red a b) : count a ≤ count b := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ s ih => exact Nat.le_trans ih s.mono
 theorem Step.closed (h : Step a b) (ha : Closed a) : Closed b := by
  induction h <;> simp_all [Closed, count] <;> omega
 theorem closed_parts (h : Closed (a ⬝ b)) : Closed a ∧ Closed b := by
  simp_all [Closed, count]

end

/- Parallel reduction, including congruence and simultaneous root contractions. -/
inductive Par : Term → Term → Prop
  | refl : Par t t
  | app : Par a a' → Par b b' → Par (a ⬝ b) (a' ⬝ b')
  | b : Par a a' → Par b b' → Par c c' → Par (B ⬝ a ⬝ b ⬝ c) (a' ⬝ (b' ⬝ c'))
  | w : Par a a' → Par b b' → Par (W ⬝ a ⬝ b) (a' ⬝ b' ⬝ b')
  | i : Par a a' → Par (I ⬝ a) a'

section
variable {a b c a' b' t : Term}

 theorem Step.par (h : Step a b) : Par a b := by
  induction h with
  | b => exact .b .refl .refl .refl
  | w => exact .w .refl .refl
  | i => exact .i .refl
  | left _ ih => exact .app ih .refl
  | right _ ih => exact .app .refl ih
 theorem Par.red (h : Par a b) : Red a b := by
  induction h with
  | refl => exact .refl _
  | app _ _ ih ik => exact ih.app ik
  | b _ _ _ ih ik il =>
    exact ((Red.app ((Red.app (.refl B) ih).app ik) il)).trans (.single .b)
  | w _ _ ih ik => exact ((Red.app (.refl W) ih).app ik).trans (.single .w)
  | i _ ih => exact (ih.right I).trans (.single .i)

def dev : Term → Term
  | B ⬝ a ⬝ b ⬝ c => dev a ⬝ (dev b ⬝ dev c)
  | W ⬝ a ⬝ b => dev a ⬝ dev b ⬝ dev b
  | I ⬝ a => dev a
  | a ⬝ b => dev a ⬝ dev b
  | t => t

 theorem Par.atomB (h : Par B t) : t = B := by cases h; rfl
 theorem Par.atomW (h : Par W t) : t = W := by cases h; rfl
 theorem Par.atomI (h : Par I t) : t = I := by cases h; rfl
 theorem Par.partialB (h : Par (B ⬝ a) t) : ∃ a', t = B ⬝ a' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨_, rfl, .refl⟩
  | app hb ha => cases hb.atomB; exact ⟨_, rfl, ha⟩
 theorem Par.partialBB (h : Par (B ⬝ a ⬝ b) t) :
     ∃ a' b', t = B ⬝ a' ⬝ b' ∧ Par a a' ∧ Par b b' := by
  cases h with
  | refl => exact ⟨_, _, rfl, .refl, .refl⟩
  | app hab hb =>
    obtain ⟨a', rfl, ha⟩ := hab.partialB
    exact ⟨_, _, rfl, ha, hb⟩
 theorem Par.partialW (h : Par (W ⬝ a) t) : ∃ a', t = W ⬝ a' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨_, rfl, .refl⟩
  | app hw ha => cases hw.atomW; exact ⟨_, rfl, ha⟩

 theorem develop (t) : Par t (dev t) := by
  induction t using dev.induct with
  | case1 a b c ha hb hc => exact .b ha hb hc
  | case2 a b ha hb => exact .w ha hb
  | case3 a ha => exact .i ha
  | case4 a b h1 h2 h3 ha hb => simpa [dev, h1, h2, h3] using Par.app ha hb
  | case5 t h => cases t <;> simp_all [dev, Par.refl]

 theorem triangle (h : Par a b) : Par b (dev a) := by
  induction h with
  | refl => exact develop _
  | @app a a' b b' ha hb ia ib =>
    generalize he : a ⬝ b = t
    cases t using dev.induct with
    | case1 u v w _ _ _ =>
      cases he
      obtain ⟨u', v', rfl, hu, hv⟩ := ha.partialBB
      have ia' : Par (B ⬝ u' ⬝ v') (B ⬝ dev u ⬝ dev v) := ia
      obtain ⟨_, _, eq, iu, iv⟩ := ia'.partialBB
      cases eq
      exact .b iu iv ib
    | case2 u v _ _ =>
      cases he
      obtain ⟨u', rfl, hu⟩ := ha.partialW
      have ia' : Par (W ⬝ u') (W ⬝ dev u) := ia
      obtain ⟨_, eq, iu⟩ := ia'.partialW
      cases eq
      exact .w iu ib
    | case3 u _ =>
      cases he
      cases ha.atomI
      exact .i ib
    | case4 u v h1 h2 h3 _ _ =>
      cases he
      simpa only [dev, h1, h2, h3] using Par.app ia ib
    | case5 t ht => cases he; simp_all
  | b _ _ _ ia ib ic => exact .app ia (.app ib ic)
  | w _ _ ia ib => exact .app (.app ia ib) ib
  | i _ ia => exact ia

 theorem Par.diamond (h : Par a b) (k : Par a c) : ∃ d, Par b d ∧ Par c d :=
  ⟨dev a, triangle h, triangle k⟩

 theorem par_strip (h : Par a b) (k : Star Par a c) :
     ∃ d, Star Par b d ∧ Par c d := by
  induction k with
  | refl => exact ⟨_, .refl _, h⟩
  | tail _ s ih =>
    obtain ⟨d, hd, hc⟩ := ih
    obtain ⟨e, he, hf⟩ := hc.diamond s
    exact ⟨e, .tail hd he, hf⟩

 theorem par_confluence (h : Star Par a b) (k : Star Par a c) :
     ∃ d, Star Par b d ∧ Star Par c d := by
  induction h generalizing c with
  | refl => exact ⟨_, k, .refl _⟩
  | tail _ s ih =>
    obtain ⟨d, hd, hc⟩ := ih k
    obtain ⟨e, he, hf⟩ := par_strip s hd
    exact ⟨e, he, .tail hc hf⟩

 theorem confluence (h : Red a b) (k : Red a c) : ∃ d, Red b d ∧ Red c d := by
  obtain ⟨d, hd, he⟩ := par_confluence
    (h.lift (fun s => Star.single s.par)) (k.lift (fun s => Star.single s.par))
  exact ⟨d, hd.lift (fun p => p.red), he.lift (fun p => p.red)⟩

 theorem x_irred (h : Step x a) : False := by cases h
 theorem xx_irred (h : Step (x ⬝ x) a) : False := by
  cases h with
  | left h => exact x_irred h
  | right h => exact x_irred h
 theorem xx_normal (h : Red (x ⬝ x) a) : a = x ⬝ x := by
  induction h with
  | refl => rfl
  | tail _ s ih => subst ih; exact False.elim (xx_irred s)
end

/- Right-linear contexts: all leaves before the single variable are closed. -/
inductive One : Term → Prop
  | var : One x
  | app : Closed a → One b → One (a ⬝ b)

/- Outside projections: the last two leaves are the two variables, adjacent. -/
inductive Two : Term → Prop
  | last : One a → Two (a ⬝ x)
  | app : Closed a → Two b → Two (a ⬝ b)

def plug (s q : Term) : Term :=
  match s with
  | .app a b => a ⬝ plug b q
  | .x => q
  | t => t

inductive Ctx where
  | hole
  | left : Ctx → Term → Ctx
  | right : Term → Ctx → Ctx

def Ctx.fill : Ctx → Term → Term
  | .hole, t => t
  | .left C b, t => C.fill t ⬝ b
  | .right a C, t => a ⬝ C.fill t

def Ctx.weight : Ctx → Nat
  | .hole => 0
  | .left C b => C.weight + count b
  | .right a C => count a + C.weight

section
variable {a b c a' b' t s q : Term}
 theorem Ctx.count_fill (C : Ctx) (t : Term) : count (C.fill t) = C.weight + count t := by
  induction C <;> simp_all [Ctx.fill, Ctx.weight, count] <;> omega
 theorem Ctx.red (C : Ctx) (h : Red a b) : Red (C.fill a) (C.fill b) := by
  induction C with
  | hole => exact h
  | left C t ih => exact ih.left t
  | right t C ih => exact ih.right t
 theorem One.count_eq (h : One t) : count t = 1 := by
  induction h <;> simp_all [count, Closed]
 theorem Two.count_eq (h : Two t) : count t = 2 := by
  induction h with
  | last h => simp [count, h.count_eq]
  | app h _ ih => simp_all [count, Closed]
 theorem Two.count_plug (h : Two s) (q) : count (plug s q) = 1 + count q := by
  induction h with
  | last h => simp [plug, count, h.count_eq]
  | app h _ ih => simp_all [plug, count, Closed]
 theorem One.parts (h : One (a ⬝ b)) : Closed a ∧ One b := by
  cases h with | app ha hb => exact ⟨ha, hb⟩

 theorem One.preserve (ho : One t) (h : Step t a) (bound : count a ≤ 1) : One a := by
  induction ho generalizing a with
  | var => exact False.elim (x_irred h)
  | @app l r hl hr ih =>
    cases h with
    | b =>
      obtain ⟨h1, h2⟩ := closed_parts hl
      obtain ⟨_, h0⟩ := closed_parts h1
      exact .app h0 (.app h2 hr)
    | w =>
      have hc := hr.count_eq
      simp only [count] at bound
      omega
    | i => exact hr
    | left h => exact .app (h.closed hl) hr
    | right h =>
      have h0 : count l = 0 := hl
      exact .app hl (ih h (by simp_all [count]))

 theorem One.split (ho : One t) (h : Step t a) (hc : count a = 2) :
     ∃ (s q : Term) (C : Ctx), Two s ∧ One q ∧ a = plug s q ∧
       s = C.fill q ∧ C.weight = 1 := by
  induction ho generalizing a with
  | var => exact False.elim (x_irred h)
  | @app l r hl hr ih =>
    cases h with
    | b =>
      have he : count (B ⬝ _ ⬝ _ ⬝ r) = 1 := One.count_eq (.app hl hr)
      simp only [count] at hc he
      omega
    | w =>
      rename_i u
      have hu : Closed u := (closed_parts hl).2
      refine ⟨u ⬝ r ⬝ x, r, .left (.right u .hole) x,
        .last (.app hu hr), hr, rfl, rfl, ?_⟩
      simp [Ctx.weight, count, show count u = 0 from hu]
    | i => have he := hr.count_eq; omega
    | @left _ l' _ step =>
      have h0 := step.closed hl
      have he := hr.count_eq
      simp_all [count, Closed]
    | @right _ r' _ step =>
      have h0 : count l = 0 := hl
      obtain ⟨s, q, C, hs, hq, eq, ec, wc⟩ := ih step (by simp_all [count])
      refine ⟨l ⬝ s, q, .right l C, .app hl hs, hq, ?_, ?_, ?_⟩
      · simp [plug, eq]
      · simp [Ctx.fill, ec]
      · simp [Ctx.weight, h0, wc]
 theorem One.preserve_red (ho : One t) (h : Red t a) (bound : count a ≤ 1) : One a := by
  induction h with
  | refl => exact ho
  | tail _ step ih =>
    exact (ih (Nat.le_trans step.mono bound)).preserve step bound

 theorem first_split (ho : One t) (h : Red t a) (ha : count a = 2) :
     ∃ u v, One u ∧ Step u v ∧ count v = 2 ∧ Red v a := by
  induction h with
  | refl => have ht := ho.count_eq; omega
  | @tail u v red step ih =>
    by_cases hu : count u = 2
    · obtain ⟨r, s, hr, hs, hc, ht⟩ := ih hu
      exact ⟨r, s, hr, hs, hc, .tail ht step⟩
    · have hlow := Red.mono red
      have hhigh := step.mono
      have hstart := ho.count_eq
      have hu1 : count u ≤ 1 := by omega
      exact ⟨u, v, ho.preserve_red red hu1, step, ha, .refl _⟩

/- Every admissible actual step is inside the box or projects to an outside step.
   The proof is on the actual Step, not a restricted evaluation strategy. -/
 theorem Two.separate (hs : Two s) (hq : count q = 1)
     (h : Step (plug s q) t) (bound : count t ≤ 2) :
     ∃ s' q', Two s' ∧ count q' = 1 ∧ Red s s' ∧ Red q q' ∧ t = plug s' q' := by
  induction hs generalizing q t with
  | @last a ha =>
    change Step (a ⬝ q) t at h
    cases h with
    | b =>
      obtain ⟨hcu, hv⟩ := ha.parts
      have hu := (closed_parts hcu).2
      refine ⟨_, q, .app hu (.last hv), hq, .single .b, .refl _, rfl⟩
    | w =>
      have hc := ha.count_eq
      simp only [count] at hc bound
      omega
    | i => cases ha
    | @left _ a' _ step =>
      have h1 : count a' ≤ 1 := by simp_all [count]
      refine ⟨a' ⬝ x, q, .last (ha.preserve step h1), hq,
        .single (.left step), .refl _, rfl⟩
    | @right _ q' _ step =>
      have hc := ha.count_eq
      have hm := step.mono
      have h1 : count q' = 1 := by simp only [count] at bound; omega
      exact ⟨a ⬝ x, q', .last ha, h1, .refl _, .single step, rfl⟩
  | @app a b ha hb ih =>
    change Step (a ⬝ plug b q) t at h
    cases h with
    | b =>
      obtain ⟨hab, hv⟩ := closed_parts ha
      have hu := (closed_parts hab).2
      exact ⟨_, q, .app hu (.app hv hb), hq, .single .b, .refl _, rfl⟩
    | w =>
      have hc := hb.count_plug q
      simp only [count] at bound
      omega
    | i => exact ⟨b, q, hb, hq, .single .i, .refl _, rfl⟩
    | @left _ a' _ step =>
      exact ⟨a' ⬝ b, q, .app (step.closed ha) hb, hq,
        .single (.left step), .refl _, rfl⟩
    | @right _ t' _ step =>
      have h0 : count a = 0 := ha
      obtain ⟨s', q', hs', hq', hr, hqr, eq⟩ := ih hq step (by simp_all [count])
      exact ⟨a ⬝ s', q', .app ha hs', hq', hr.right a, hqr, by simp [plug, eq]⟩

 theorem Two.separate_red (hs : Two s) (hq : count q = 1)
     (h : Red (plug s q) t) (bound : count t ≤ 2) :
     ∃ s' q', Two s' ∧ count q' = 1 ∧ Red s s' ∧ Red q q' ∧ t = plug s' q' := by
  induction h with
  | refl => exact ⟨s, q, hs, hq, .refl _, .refl _, rfl⟩
  | tail _ step ih =>
    obtain ⟨s', q', hs', hq', hr, hqr, eq⟩ := ih (Nat.le_trans step.mono bound)
    rw [eq] at step
    obtain ⟨s'', q'', hs'', hq'', hr', hqr', eq'⟩ := hs'.separate hq' step bound
    exact ⟨s'', q'', hs'', hq'', hr.trans hr', hqr.trans hqr', eq'⟩

 theorem Two.endpoint (hs : Two s) (he : plug s q = x ⬝ t) :
     s = x ⬝ x ∧ q = t := by
  cases hs with
  | last ha =>
    simp only [plug, Term.app.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  | app ha hb =>
    simp only [plug, Term.app.injEq] at he
    obtain ⟨rfl, _⟩ := he
    simp [Closed, count] at ha

/-- No closed finite BWI term reduces F x to x (F x), even with arbitrary
    compatible reductions. Reflexive-transitive closure is used; therefore
    the positive-length formulation is excluded as well. -/
 theorem no_turing_fpc (F : Term) (closed : Closed F) :
     ¬ Red (F ⬝ x) (x ⬝ (F ⬝ x)) := by
  intro h
  have hF : count F = 0 := closed
  have htarget : count (x ⬝ (F ⬝ x)) = 2 := by simp [count, hF]
  obtain ⟨u, v, hu, step, hv, rest⟩ := first_split (One.app closed .var) h htarget
  obtain ⟨s, q, C, hs, hq, eq, ec, wc⟩ := hu.split step hv
  rw [eq] at rest
  obtain ⟨s', q', hs', hq', outer, inner, endpoint⟩ :=
    hs.separate_red hq.count_eq rest (by omega)
  obtain ⟨es, eq'⟩ := hs'.endpoint endpoint.symm
  rw [es] at outer
  rw [eq'] at inner
  have other : Red s (C.fill (x ⬝ (F ⬝ x))) := by
    rw [ec]
    exact C.red (inner.trans h)
  obtain ⟨d, hd, he⟩ := confluence outer other
  have ed := xx_normal hd
  rw [ed] at he
  have hm := he.mono
  rw [Ctx.count_fill, wc] at hm
  simp [count, hF] at hm

/-- No closed BWI term is a Turing-type fixed-point combinator. -/
 theorem not_exists_turing_fpc : ¬ ∃ F : Term, Closed F ∧ Red (F ⬝ x) (x ⬝ (F ⬝ x)) := by
  rintro ⟨F, closed, h⟩
  exact no_turing_fpc F closed h

#check no_turing_fpc
#print axioms confluence
#print axioms no_turing_fpc
#print axioms not_exists_turing_fpc
end
end BWI
