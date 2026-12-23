module

public import Fast.Fill

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

abbrev Library := List (Bank × Table)

def prepare : Library → Code
  | [] => .skip
  | (b,t)::l => fill b t ▷ prepare l

def includes (l : Library) (b : Bank) := b ∈ l.map Prod.fst

def good : Library → Prop
  | [] => True
  | (b,t)::l => b ≠ 31 ∧ b ≠ 0 ∧ t.depth ≤ 512 ∧ ¬includes l b ∧ good l

def Stock (q : Modulus) (l : Library) (m : Heap) :=
  ∀ b t, (b,t) ∈ l → Built q b t m

variable {a : Inv.Scale} {q : Modulus} {r : Tape} {m : Heap} {l : Library}

theorem prepare_run (h : Fits a q) (f : Fixed q r) (hl : good l) (m : Heap) :
    ∃ u, Run a.w a.s (prepare l) r m u (81*(l.length+1)*a.N) ∧ Stock q l u ∧ u 0=m 0 ∧
      ∀ j, ¬includes l j → j ≠ 31 → u j = m j := by
  induction l generalizing m with
  | nil =>
    refine ⟨m,Run.skip.more ?_,by simp [Stock],rfl,fun _ _ _ => rfl⟩
    simp; have := a.npos; omega
  | cons x l ih =>
    obtain ⟨b,t⟩ := x
    obtain ⟨hs,hb,ht,he,hg⟩ := hl
    obtain ⟨u,hu,h1,h2⟩ := fill_run (m:=m) h f b hs ht
    obtain ⟨v,hv,h3,h4,h5⟩ := ih hg u
    refine ⟨v,(hu.seq hv).more ?_,?_,h4.trans (h2 0 (Ne.symm hb) (by decide)),?_⟩
    · rw [List.length_cons,Nat.mul_succ 81 (l.length+1),Nat.add_mul]
      have := a.npos
      omega
    · intro j e hj
      rcases List.mem_cons.mp hj with h'|h'
      · cases h'
        exact h1.keep (h5 b he hs)
      exact h3 j e h'
    · intro j hj hj'
      simp only [includes,List.map_cons,List.mem_cons,not_or] at hj
      exact (h5 j hj.2 hj').trans (h2 j hj.1 hj')

def core : Library :=
  [(10,linear.term),(11,phase.term),(12,turn.term),(13,spread.term),(14,shrink.term)]

theorem core_good : good core := by
  simp only [core,good,includes,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil]
  decide

structure StockCore (q : Modulus) (m : Heap) : Prop where
  linear : Built q 10 Tab.linear.term m
  phase : Built q 11 Tab.phase.term m
  turn : Built q 12 Tab.turn.term m
  spread : Built q 13 Tab.spread.term m
  shrink : Built q 14 Tab.shrink.term m

theorem core_ready (h : Stock q core m) : StockCore q m :=
  ⟨h _ _ (by simp [core]),h _ _ (by simp [core]),h _ _ (by simp [core]),
    h _ _ (by simp [core]),h _ _ (by simp [core])⟩

/-- An execution that may change only one bank. -/
def Only (b : Bank) (m v : Heap) := ∀ j, j ≠ b → v j = m j

variable {b : Bank} {u v : Heap}

theorem Only.same (b : Bank) (m : Heap) : Only b m m := fun _ _ => rfl

theorem Only.wrote (m : Heap) (b : Bank) (a x : ℕ) :
    Only b m (wr m b a x) := fun _ e => wr_other e

theorem Only.thenOf (f : Only b m u) (g : Only b u v) : Only b m v :=
  fun j h => (g j h).trans (f j h)

theorem Only.keep (h : Only b m u) (e : b.val < 10) (k : StockCore q m) :
    StockCore q u := by
  have hn (i : Bank) (hi : 10 ≤ i.val) : u i=m i :=
    h i (by intro he; subst i; omega)
  exact ⟨k.linear.keep (hn _ (by decide)),k.phase.keep (hn _ (by decide)),
    k.turn.keep (hn _ (by decide)), k.spread.keep (hn _ (by decide)), k.shrink.keep (hn _ (by decide))⟩

end Fast.Tab
