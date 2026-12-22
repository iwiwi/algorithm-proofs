module

public import RangeMode.AgUniformSearch

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- Last address cleared by the preparation epilogue. Clamping is
needed because the asymptotic constant need not fit on small inputs. -/
def lastAddr (C h w : Nat) := min (C*h) (2^w-1)

structure Tail (C : Nat) where
  w : Nat
  h : Nat
  m : Tape
  width : 2<2^w
  header : h<2^w
  after : ∀ j, lastAddr C h w<j → m j=0

namespace Tail

variable {C : Nat}

def last (i : Tail C) := lastAddr C i.h i.w
def clear (i : Tail C) : Tape := fun j => if j<i.h then i.m j else 0
def block (i : Tail C) := paint i.m i.h (i.last-i.h) (fun _ => 0)
def arena (i : Tail C) := Arena.mk i.w 0 (i.last+1)
def env (C : Nat) : Env (Tail C) :=
  ⟨arena,1,fun i _ => i.h,m,fun i => i.last+1⟩

theorem lo (i : Tail C) (hc : 0<C) : i.h≤i.last :=
  Nat.le_min.mpr ⟨Nat.le_mul_of_pos_left _ hc,by have := i.header; omega⟩

theorem room : Room (env C) :=
  ⟨Tail.width,fun _ => Nat.le_refl _,fun i =>
    Nat.lt_of_le_of_lt (Nat.min_le_right ..) (Nat.sub_lt (by have := i.width; omega) (by decide))⟩

theorem bound (v : Tail C → Tape) {n : Tail C → Nat} (h : ∀ i, n i≤i.last+1) :
    Know (((env C).replace v).showing n) last := by
  have he := (room.replace v).showing h
  exact (Addr.literal he C).mul (Know.reg _ 0 Nat.zero_lt_one).addr he

theorem reset (hc : 0<C) : Act (env C) clear (fun i => i.last+1) := by
  have hh : Know (env C).bare Tail.h := Know.reg _ 0 Nat.zero_lt_one
  have hb : Know (env C).bare last := bound Tail.m (fun _ => Nat.zero_le _)
  have hr : Region (env C) (fun _ => 0) Tail.h (fun i => i.last-i.h) :=
    ⟨room,fun _ => Nat.zero_le _,fun _ => Nat.zero_le _,fun i => by
      change i.h+(i.last-i.h)≤i.last+1; have := i.lo hc; omega,hh,hb.sub hh⟩
  have ha : Act (env C) block (fun i => i.last-i.h) :=
    hr.fast (v:=fun _ _ => 0) ⟨fun _ _ => Know.zero _⟩
  have he := (room (C:=C)).replace block
  have hv : Know ((env C).replace block) last := bound block (n:=fun i => i.last+1)
    (fun _ => Nat.le_refl _)
  apply (ha.seq (Act.write he hv (Know.zero _) (fun _ => Nat.zero_le _)
    (fun _ => Nat.lt_succ_self _))).mono (s:=fun i => i.last+1) _ |>.congr
  · intro i k _
    change put i.block i.last 0 k=i.clear k
    have := i.lo hc
    unfold block clear put paint
    split
    · rw [ite_eq_right (by omega)]
    split
    · rw [ite_eq_right (by omega)]
    split
    · rfl
    exact i.after k (by change i.last<k; omega)
  intro i; omega

end Tail

def Tidies (C D : Nat) (b : Block) := ∀ (i : Tail C) (r : Tape), r 0=i.h →
  Valid i.w ⟨0,r,i.m⟩ →
  ∃ u, Goes i.arena b r i.m u i.clear (D*(i.last+2)) ∧ u 0=i.h

theorem cleanup {C : Nat} (hc : 0<C) : ∃ b D, Tidies C D b := by
  obtain ⟨b,D,hb⟩ := Tail.reset hc 1 id (fun _ hj => hj)
  refine ⟨b,D,?_⟩
  intro i r hr hv
  have hh : Ready (Tail.env C) i (r ∘ id) i.m := by
    refine ⟨?_,EqTo.refl _ _⟩
    intro j hj
    have he : j=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j; exact hr
  obtain ⟨u,hu,he⟩ := hb i r i.m hh hv
  have hs : overlay ((Tail.env C).seen i) i.clear i.m=i.clear := by
    funext j; unfold overlay; split
    · rfl
    rename_i h
    have ht : i.last<j := Nat.le_of_not_gt h
    rw [i.after j ht,Tail.clear,ite_eq_right (by have := i.lo hc; omega)]
  rw [hs] at hu
  exact ⟨u,hu,(he 0 Nat.zero_lt_one).trans hr⟩

variable {q : Program} {w t C h n : Nat} {s : State}

theorem cap_area (hv : Valid w s) (hh : n≤h)
    (hw : Within (C*n) q w s t) : Within (lastAddr C h w+1) q w s t := by
  intro j hj i hi
  have ha := hw j hj i hi
  have ht (k : Nat) (hu : (run q w s j).reg k<C*n) :
      (run q w s j).reg k<lastAddr C h w+1 := by
    have := Nat.mul_le_mul_left C hh
    have := (run_valid (p:=q) hv j).1 k
    unfold lastAddr; omega
  cases i <;> first | exact trivial | exact ht _ ha

theorem past_tail {U : Nat} (hw : Within U q w s t) {j : Nat} (hj : j≤t)
    {i : Nat} (hi : U≤i) : (run q w s j).mem i=s.mem i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    specialize ih (by omega)
    rw [run]; dsimp only; split
    · exact ih
    rename_i ins hf
    have hv := hw j hj ins hf
    cases ins with
    | store r k =>
      change (run q w s j).reg r<U at hv
      rw [exec]; dsimp only; rw [put,ite_eq_right (by omega)]; exact ih
    | _ => exact ih

theorem readyTail {A : List Nat} {p : State}
    (hc : 0<C) (hh : A.length≤p.reg 0)
    (hp : Valid (words 20 A.length) p)
    (hf : Finishes q (words 20 A.length) (startPre A) t p)
    (hw : Within (lastAddr C (p.reg 0) (words 20 A.length)+1) q
      (words 20 A.length) (startPre A) t) :
    ∀ j, lastAddr C (p.reg 0) (words 20 A.length)<j → p.mem j=0 := by
  intro j hj
  have hm := past_tail hw (Nat.sub_le t 1) hj
  rw [hf.2.1] at hm
  have hl : A.length≤lastAddr C (p.reg 0) (words 20 A.length) :=
    Nat.le_min.mpr ⟨Nat.le_trans hh (Nat.le_mul_of_pos_left _ hc),
      by have := hp.1 0; omega⟩
  exact hm.trans (beyond_list (xs:=A) (Nat.le_trans hl (Nat.le_of_lt hj)))

end RangeMode.AG
