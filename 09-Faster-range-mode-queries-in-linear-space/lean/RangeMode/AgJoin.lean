module

public import RangeMode.AgCarry

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Acc)

theorem spill_put (m : Tape) (d x : Nat) (xs : List Nat) (h : 0<xs.length) :
    spill (put m d x) d xs=spill m d xs := by
  cases xs with
  | nil => simp at h
  | cons y ys => rw [spill_cons,put_put,spill_cons]

theorem spill_join (m : Tape) (d : Nat) (a b : Acc) :
    let u := spill m d (recode a.finish)
    put (spill u (d+a.finish.length) b.finish) d (a.full.length+b.finish.length) =
      spill m d (recode (a.join b).finish) := by
  have hy : (a.join b).finish=a.full++b.finish := by simp [Acc.finish,Acc.join]
  have hx : recode a.finish = (a.finish.length::a.full)++[a.last] := rfl
  dsimp only
  rw [hx,spill_append,spill_one,List.length_cons,finish_len,spill_put _ _ _ _ (by
    rw [finish_len]; omega)]
  have hm := spill_append m d ((a.full.length+1)::a.full) b.finish
  rw [List.length_cons] at hm
  rw [←hm]
  rw [List.cons_append,spill_header,hy,recode,List.length_append]

variable {I : Type} {e : Env I} {d n : I → Nat} {a b : I → Acc} {u : I → Tape}

theorem Stored.tailValue (h : Stored e d (fun i => (a i).finish)) :
    Know e (fun i => (a i).last) := by
  have hl : Know e (fun i => (a i).full.length) :=
    (h.length.sub (Buffer.room h).one).congr (fun _ => by rw [finish_len]; omega)
  exact (h.cell hl (by intro i; rw [finish_len]; omega)).congr (fun _ => nth_last _ _)

theorem Pad.join (h : Pad e d (fun i => ((a i).join (b i)).finish.length+1))
    (ha : e.m=accMem u d a) (hx : Know (e.showing d) (fun i => (a i).finish.length))
    (hb : Carry (e.showing d) b) :
    Act e (accMem u d (fun i => (a i).join (b i))) (fun i => (b i).finish.length) := by
  have hf : ∀ i, d i+(a i).finish.length+(b i).finish.length ≤ e.seen i := by
    intro i
    have hh := h.fit i
    rw [join_len] at hh; rw [finish_len]; omega
  have hp (i : I) : 0<(b i).finish.length := by rw [finish_len]; omega
  have hv := hb.finish h.prefix (h.room.atWord (fun i => by
    have := hf i; rw [finish_len (a i)] at this; omega))
  have hw := h.room.atWord (x:=fun i => d i+(a i).finish.length)
    (fun i => by have := hp i; have := hf i; omega)
  have hr : Region e d (fun i => d i+(a i).finish.length) (fun i => (b i).finish.length) :=
    ⟨h.room,fun i => Nat.le_trans (h.low i) (Nat.le_add_right _ _),
      fun _ => Nat.le_add_right _ _,hf,h.base.add hx hw,hv.1⟩
  have hz := (hx.sub h.prefix.one).add hv.1 (h.room.atWord (fun i => by
    have := hf i; rw [finish_len (a i)] at this; dsimp; rw [finish_len (a i)]; omega))
  have hy : Know (e.showing d) (fun i => (a i).full.length+(b i).finish.length) :=
    hz.congr (by intro i; dsimp; rw [finish_len]; omega)
  have he := hr.intact (fun i => nth (b i).finish)
  have hm := h.room.replace (fill e (fun i => d i+(a i).finish.length) (fun i => (b i).finish.length) (fun i => nth (b i).finish))
  have hi := Act.write hm (h.base.pull he) ((hy.pull he).eval (fun i => (b i).finish.length))
    h.low (fun i => by have := h.fit i; change d i<e.seen i; omega)
  apply ((hr.constant hv.2).thenDo hi).congr
  intro i k _
  change put (spill (e.m i) _ (b i).finish) (d i) _ k = _
  rw [ha]
  exact congrFun (spill_join (u i) (d i) (a i) (b i)) k

theorem Extend.join (step : ∀ {J : Type} {g : Env J} {f : J → I},
    Refines e g f → Know g (fun i => (a (f i)).last) → Carry g (fun i => b (f i))) :
    Extend e a (fun i => (a i).join (b i)) (fun i => (b i).finish.length) := by
  have hh : ∀ i, (a i).finish.length≤((a i).join (b i)).finish.length :=
    fun i => by rw [join_len,finish_len,finish_len]; omega
  refine ⟨hh,?_⟩
  intro J g f d u hf hp hu
  let l := fun i => (a (f i)).last
  let n := fun i => (a (f i)).finish.length
  have ht := accMem_stored (hp.shrink (fun i => Nat.succ_le_succ (hh (f i)))) hu
  apply (ht.tailValue.eval _).act
  apply ((ht.length.next l).eval _).act
  have hb := step (hf.trans ((g.showing d).next_refines l)) (Know.bound (g.showing d) l)
  exact ((hp.next l).next n).join hu (Know.bound ((g.showing d).next l) n)
    (hb.pull (Env.next_refines _ n))

end RangeMode.AG
