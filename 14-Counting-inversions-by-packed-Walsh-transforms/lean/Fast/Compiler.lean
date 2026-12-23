module

public import Fast.TermEval

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

variable {A : Type} {d j w s : Nat} {r : Tape} {ρ v : A → Nat} {m : Heap}

theorem Term.compiled (q : Room d w s) (h : Ready d j r ρ v) (x : Term A) :
    Run w s (x.compile j ρ) r m (ws m (x.eval d v)) ((2^d)^x.depth) := by
  have he := enough q.width
  have hp : 0 < 2^d := by omega
  induction x generalizing j r m with
  | var a =>
    have e : Eval w s r m (.reg (ρ a)) (v a) :=
      .regEq (h.regs a) (q.word (Nat.le_of_lt (h.vals a)))
    apply (q.save e).more
    simp only [depth,Nat.pow_one,E.cost]; omega
  | lit k =>
    have e : Eval w s r m (.lit k) k := .lit (q.word (by have := k.isLt; omega))
    apply (q.save e).more
    simp only [depth,Nat.pow_one,E.cost]; omega
  | cap =>
    apply (q.save ((h.base q).sub q.one)).more
    simp only [depth,Nat.pow_one,U,cost_sub,E.cost]; omega
  | bin o x y hx hy =>
    have a := x.bound q.width h.vals
    have b := y.bound q.width h.vals
    have g := h.next (x.eval d v)
    let m' := ws (ws m (x.eval d v)) (y.eval d v)
    have e : Eval w s (put r j (x.eval d v)) m' (.reg j) (x.eval d v) :=
      .regEq put_eq (q.word (Nat.le_of_lt a))
    have l := ((o.sound q e (q.tmp b) a b).rem (g.base q) hp)
    have hl := q.over l
    have hb := (hx (m:=m) h).seq (Run.bind (i:=j) (q.tmp a) ((hy g).seq hl))
    rw [ws_ws] at hb
    apply hb.more
    have e1 := o.cost (j:=j)
    have e2 := bin_cost q.width (Nat.le_max_left x.depth y.depth) (Nat.le_max_right x.depth y.depth)
    simp only [depth]
    change (2^d)^x.depth + (2 + ((2^d)^y.depth + (1+_+1) + 1) + 1) + 1 ≤ _
    omega
  | pow x hx =>
    have a := x.bound q.width h.vals
    have hd : 0 < d := by have := q.width; omega
    have e := ((q.tmp (m:=m) a).rem (h.size q) hd).pow
      (Nat.lt_trans (Nat.mod_lt _ hd) (by have := q.wide; omega))
    apply ((hx h).seq (q.over e)).more
    have e2 := bin_cost q.width (Nat.le_refl x.depth) (Nat.le_refl x.depth)
    simp only [depth,cost_pow2,tmp,D,E.cost]
    omega
  | @sum A n f hn hf =>
    let k := n.eval d v
    let r' := put r j k
    have g := h.next k
    let body := fun i => f.eval d (extend v i)
    let z := fun i => total i body % 2^d
    let ms := fun i => ws m (z i)
    have a : k < 2^d := n.bound q.width h.vals
    have ek : Eval w s r' (ws m 0) (.reg j) k := .regEq put_eq (q.word (Nat.le_of_lt a))
    have loop : Run w s (.repeat (j+1) (.reg j)
        (.bind (j+2) tmp (f.compile (j+3) (extend ρ (j+1)) ▷ save ((E.reg (j+2)+tmp)%U))))
        r' (ws m 0) (ms k) (3+k*((2^d)^f.depth+40)) := by
      apply Run.loopFixed ms ((2^d)^f.depth+18) ek (by simp [ms,z,total]) rfl
      · intro i hi
        have hl := g.push (Nat.lt_trans hi a)
        have ha : z i < 2^d := Nat.mod_lt _ hp
        have hb : body i < 2^d := f.bound q.width hl.vals
        have hh := hl.next (z i)
        have hreg : Eval w s (put (put r' (j+1) i) (j+2) (z i)) (ws (ms i) (body i))
            (.reg (j+2)) (z i) := .regEq put_eq (q.word (Nat.le_of_lt ha))
        have e := (hreg.add (q.tmp hb) (q.double ha hb)).rem (hh.base q) hp
        have e' := e.change (y:=z (i+1)) (by simp only [z,total_succ,Nat.mod_add_mod])
        have hsave := q.over e'
        have eq : ws (ms i) (z (i+1)) = ms (i+1) := ws_ws _ _ _
        rw [eq] at hsave
        apply (Run.bind (i:=j+2) (q.tmp ha) ((hf hh).seq hsave)).more
        simp only [tmp,U,E.cost]; omega
      · simp only [E.cost,Nat.mul_add]; omega
    have h0 := q.over (x:=k) (m:=m) (r:=r') Eval.zero
    apply ((hn h).seq (Run.bind (i:=j) (q.tmp a) (h0.seq loop))).more
    have hb := sum_cost q.width (Nat.le_max_left n.depth f.depth) (Nat.le_max_right n.depth f.depth)
    have hh := Nat.mul_le_mul_right ((2^d)^f.depth+40) (Nat.le_of_lt a)
    simp only [depth,tmp,E.cost]; omega

end Fast.Tab
