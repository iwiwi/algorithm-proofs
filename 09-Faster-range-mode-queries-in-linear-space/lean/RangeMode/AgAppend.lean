module

public import RangeMode.AgWriter

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

theorem coded_append_left (v w : Mem) {n j : Nat} (hj : j<2*n) :
    coded (Thin.append n v w) j=coded v j :=
  coded_agree (a:=n) (fun _ h => ite_eq_left h) hj

theorem coded_append_right (v w : Mem) {n j : Nat} (hj : 2*n≤j) :
    coded (Thin.append n v w) j=coded w (j-2*n) := by
  unfold coded Thin.append
  rw [ite_eq_right (show ¬ j/2<n by omega),show (j-2*n)/2=j/2-n by omega,
    show (j-2*n)%2=j%2 by omega]

theorem outcome_join (r : Tape) {h d : Nat} (_hd : h<d) (n m : Nat) (v w : Mem) :
    put (outcome (outcome r h d n v) h (d+2*n) m w) h (n+m) =
      outcome r h d (n+m) (Thin.append n v w) := by
  funext j
  simp only [outcome,put,paint]
  by_cases he : j=h
  · simp [he]
  simp only [ite_eq_right he]
  by_cases h₁ : d≤j ∧ j<d+2*n
  · rw [ite_eq_right (by omega),ite_eq_left h₁,ite_eq_left (by omega),coded_append_left _ _ (by omega)]
  rw [ite_eq_right h₁]
  split
  · rw [ite_eq_left (by omega),coded_append_right _ _ (by omega),Nat.sub_sub]
  rw [ite_eq_right (by omega)]

variable {I : Type} {e : Env I} {l h d n m s t u : I → Nat} {v w : I → Mem}

theorem Zone.extend (p : Zone e l h d (fun i => 2*(n i+m i)+s i))
    (v : I → Mem) (b : Writes (e.showing l) m w t s) :
    Act (e.replace (output e h d n v))
      (output e h d (fun i => n i+m i) (fun i => Thin.append (n i) (v i) (w i))) t := by
  apply ((p.length n v).eval t).act
  let g := (e.replace (output e h d n v)).next n
  let a := fun i => d i+2*n i
  have hf : Refines (e.showing l) (g.showing l) id :=
    (e.hold (p.protect n v)).trans (Env.next_refines _ _)
  have hg : Room g := ⟨p.room.width,p.room.mem,p.room.high⟩
  have hn : Know (g.showing l) n := Know.bound ((e.replace (output e h d n v)).showing l) n
  have hz : Zone g l h a (fun i => 2*m i+s i) := by
    have hx := p.prefix.pull hf
    have hy := (p.dest.pull hf).addr.add (hx.two.addr.mul hn.addr hx) hx
    refine ⟨hg,p.header.pull hf,hy.know ?_,p.low,p.frozen,?_,?_,?_⟩
    · exact p.sized (by intro i; simp only [id_eq]; omega)
    · intro i; exact Nat.lt_of_lt_of_le (p.before i) (Nat.le_add_right ..)
    · intro i; change d i+2*n i+_ < e.seen i; have := p.fit i; omega
    intro i j hj
    change outcome (e.m i) (h i) (d i) (n i) (v i) (d i+2*n i+j)=0
    have := p.before i
    rw [outcome,put,ite_eq_right (by omega),paint,ite_eq_right (by omega),Nat.add_assoc]
    exact p.blank i _ (by omega)
  have hb := b hf hz
  have he := g.keep hz.visible hg.mem (hz.protect m w)
  have hm := hz.length m w
  have ht := (hn.pull he).add hm (show Word _ _ from p.sized
    (x:=fun i => n i+m i) (by intro i; omega))
  apply (hb.thenDo (Act.write (hg.replace _) (hz.header.pull he) (ht.eval t)
    hz.low hz.limit)).congr
  intro i
  exact fun j _ => congrFun (outcome_join (e.m i) (p.before i) (n i) (m i) (v i) (w i)) j

theorem Writes.append (a : Writes e n v t s) (b : Writes e m w u s) :
    Writes e (fun i => n i+m i) (fun i => Thin.append (n i) (v i) (w i))
      (fun i => t i+u i) s := by
  intro J g f l h d hf hz
  exact (a hf (hz.shrink (by intro i; dsimp only; omega))).seq (hz.extend _ (b.pull hf))

theorem Writes.join (a : Writes e n v t s) (b : Writes e m w t s) :
    Writes e (fun i => n i+m i) (fun i => Thin.append (n i) (v i) (w i)) t s :=
  (a.append b).atTime 2 (by intro i; omega)

end RangeMode.AG
