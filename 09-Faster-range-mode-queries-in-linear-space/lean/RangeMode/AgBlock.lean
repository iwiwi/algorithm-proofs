module

public import RangeMode.AgTrace

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- A relocatable piece of ordinary instruction code. -/
structure Block where
  len : Nat
  code : Nat → Program
  length : ∀ pc, (code pc).length=len

namespace Block

def skip : Block := ⟨0,fun _ => [],fun _ => rfl⟩

def single (i : Instr) : Block := ⟨1,fun _ => [i],fun _ => rfl⟩

def seq (b c : Block) : Block where
  len := b.len+c.len
  code pc := b.code pc ++ c.code (pc+b.len)
  length pc := by rw [List.length_append,b.length,c.length]

def branch (i j : Nat) (yes no : Block) : Block where
  len := 1+(no.len+1)+yes.len
  code pc :=
    let u := pc+1
    let v := u+no.len+1
    [.branchLE i j v] ++ (no.code u ++ ([jump (v+yes.len)] ++ yes.code v))
  length pc := by simp only [List.length_append,List.length_cons,List.length_nil,
    yes.length,no.length]; omega

def loop (i j : Nat) (body : Block) : Block where
  len := 1+body.len+1
  code pc := [.branchLE j i (pc+1+body.len+1)] ++ (body.code (pc+1) ++ [jump pc])
  length pc := by simp only [List.length_append,List.length_cons,List.length_nil,body.length]; omega

def program (b : Block) := b.code 0 ++ [.halt]

end Block

/-- Budgeted execution. Only actual fetches in the flat code count. -/
def Goes (a : Arena) (b : Block) (r m x y : Tape) (t : Nat) : Prop :=
  ∀ (pc : Nat) (p : Program), At p pc (b.code pc) → Valid a.w ⟨pc,r,m⟩ →
    ∃ k≤t, Trace a p ⟨pc,r,m⟩ ⟨pc+b.len,x,y⟩ k

variable {a : Arena} {b c : Block} {r m x y u v : Tape} {t k : Nat}

theorem Goes.le (h : Goes a b r m x y t) (ht : t≤k) : Goes a b r m x y k := by
  intro pc p hc hv
  obtain ⟨j,hj,hx⟩ := h pc p hc hv
  exact ⟨j,Nat.le_trans hj ht,hx⟩

theorem Goes.skip : Goes a Block.skip r m r m 0 :=
  fun _ _ _ _ => ⟨0,Nat.le_refl _,Trace.nil ..⟩

theorem Goes.seq (h : Goes a b r m x y t) (g : Goes a c x y u v k) :
    Goes a (b.seq c) r m u v (t+k) := by
  intro pc p hc hv
  change At _ _ (b.code pc ++ c.code (pc+b.len)) at hc
  obtain ⟨i,hi,hx⟩ := h pc p hc.left hv
  have rest := hc.right
  rw [b.length] at rest
  obtain ⟨j,hj,hy⟩ := g _ p rest (hx.valid hv)
  rw [show pc+(b.seq c).len=pc+b.len+c.len from (Nat.add_assoc ..).symm]
  exact ⟨i+j,Nat.add_le_add hi hj,hx.thenDo hy⟩

theorem Goes.finish (h : Goes a b r m x y t) (hv : Valid a.w ⟨0,r,m⟩) :
    ∃ k≤t+1, Finishes b.program a.w ⟨0,r,m⟩ k ⟨b.len,x,y⟩ ∧
      Within a.hi b.program a.w ⟨0,r,m⟩ k ∧
      ∀ j≤k, EqTo a.lo (run b.program a.w ⟨0,r,m⟩ j).mem m := by
  have ph := At.here b.program
  unfold Block.program at ph
  obtain ⟨i,hi,hh⟩ := h 0 _ ph.left hv
  have halt := ph.right.one
  rw [b.length,Nat.zero_add] at halt
  rw [Nat.zero_add] at hh
  exact ⟨i+1,Nat.succ_le_succ hi,hh.finish halt⟩

theorem Goes.valid (h : Goes a b r m x y t) (hv : Valid a.w ⟨0,r,m⟩) :
    Small a.w x ∧ Small a.w y := by
  have ph := At.here b.program
  unfold Block.program at ph
  obtain ⟨_,_,hh⟩ := h 0 _ ph.left hv
  exact hh.valid hv

theorem Goes.keep (h : Goes a b r m x y t) (hv : Valid a.w ⟨0,r,m⟩) :
    EqTo a.lo y m := by
  have ph := At.here b.program
  unfold Block.program at ph
  obtain ⟨_,_,hh⟩ := h 0 _ ph.left hv
  exact hh.last

end RangeMode.AG
