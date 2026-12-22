module

public import RangeMode.AgMonitor

@[expose] public section

namespace RangeMode.AG
open RAM Machine

namespace Monitor

def trial (q : Program) (A : List Nat) (h : Nat) (m : Tape) (t l z : Nat) :=
  play q h (h+t) (words 20 A.length) (init [A.length,l,z,h] m) (t-1)

variable {q : Program} {A : List Nat} {m : Tape} {h t l z U w : Nat}
  {s : State} {i : Instr}

theorem tail_step (j : Nat) (hj : U≤j) :
    (turn h U w s i).mem j=s.mem j := by
  unfold turn; split
  · rename_i he
    have hu := ((safe_iff (w:=w)).mp he).1
    cases i with
    | store a b =>
      change s.reg a<U at hu
      rw [exec]; simp [put,show j≠s.reg a by omega]
    | _ => rfl
  rfl

theorem tail_play (j : Nat) (hj : U≤j) :
    (play q h U w s t).mem j=s.mem j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [play,tick]; split
    · exact ih
    exact (tail_step j hj).trans ih

theorem verdict (ht : 0<t) :
    Serves q A h m t l z ↔
      let out := trial q A h m t l z
      stopped q out ∧ EqTo (h+t) out.mem m ∧ Exact A l z (out.reg 0) := by
  let a := init [A.length,l,z,h] m
  let w := words 20 A.length
  constructor
  · rintro ⟨k,out,⟨hk,hr,hs⟩,hb,hw,hm,he,hx⟩
    have hh : trial q A h m t l z=out := by
      have hv : play q h (h+t) w a (k-1)=out :=
        (lockstep hw hm (Nat.sub_le k 1)).trans hr
      unfold trial
      rw [show t-1=(k-1)+(t-k) by omega,play_tail,hv,stall (halted hs _ _ _)]
    rw [hh]
    exact ⟨hs,fun j _ => congrFun he j,hx⟩
  rintro ⟨hs,hm,he⟩
  have hv : Trace ⟨w,h,h+t⟩ q a (trial q A h m t l z) (t-1) := accepts hs
  obtain ⟨hf,hw,hp⟩ := hv.finish hs
  refine ⟨_,_,hf,by omega,hw,hp,?_,he⟩
  funext j
  rcases Nat.lt_or_ge j (h+t) with hj|hj
  · exact hm _ hj
  exact tail_play _ hj

def footprint : Instr → Nat
  | .const d _ => d+1
  | .binary _ d x y => d+x+y+1
  | .branchLE x y pc => x+y+pc+1
  | .load d a | .store d a => d+a+1
  | .halt => 0

def extent (q : Program) := 4+q.length+(q.map footprint).sum

theorem member {q : Program} (hi : i∈q) : footprint i<extent q := by
  induction q with
  | nil => simp at hi
  | cons j q ih =>
    simp only [extent,List.map_cons,List.sum_cons,List.length_cons] at *
    rcases List.mem_cons.mp hi with rfl|h
    · omega
    have := ih h; omega

theorem length_le (q : Program) : q.length<extent q := by unfold extent; omega

theorem extent_pc {s : State} (hs : s.pc<extent q) :
    (tick q h U w s).pc<extent q := by
  rw [tick]; split
  · exact hs
  rename_i i he
  have hl := (List.getElem?_eq_some_iff.mp he).choose
  have hi := member (List.mem_of_getElem? he)
  have hh := length_le q
  unfold turn; split
  · cases i with
    | branchLE =>
      rw [exec]; simp only [footprint] at hi; dsimp only
      split <;> omega
    | halt => exact hs
    | _ => exact Nat.lt_of_le_of_lt hl hh
  exact hs

theorem trial_pc (q : Program) (h U w n : Nat) (r m : Tape) :
    (play q h U w ⟨0,r,m⟩ n).pc<extent q := by
  induction n with
  | zero => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (length_le _)
  | succ n ih => exact extent_pc ih

end Monitor

end RangeMode.AG
