module

public import RangeMode.AgUnload

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin
variable {I : Type} {e : Env I} {l h d n m z s t u : I → Nat} {v w : I → Mem}

theorem Zone.second (p : Zone e l h d z) (hf : ∀ i, 2*n i+1+s i≤z i) (v : I → Mem) :
    Zone (e.replace (output e h d n v)) (cacheEnd d n) (cacheEnd d n)
      (fun i => d i+2*n i+1) s := by
  have hn (i) : 2*n i≤z i := by have := hf i; omega
  have hh := p.cachedRefines hn v
  have hg := p.prefix.pull hh
  have hc := p.cached hn v
  have hk : Know (cacheEnv e h d n v) (cacheEnd d n) :=
    ((p.dest.pull hh).addr.add (hg.two.addr.mul hc.length.addr hg) hg).know
      (p.sized (x:=cacheEnd d n) (by intro i; dsimp only [cacheEnd]; exact Nat.add_le_add_left (hn i) _))
  have hw : Word (e.showing l) (fun i => cacheEnd d n i+1) := p.sized (fun i => by
    have := hf i; dsimp only [cacheEnd]; omega)
  refine ⟨p.room.replace _,hk,hk.add hg.one hw,?_,fun _ => Nat.le_refl _,
    fun _ => Nat.lt_succ_self _,?_,?_⟩
  · intro i
    exact Nat.le_trans (p.low i) (Nat.le_trans (Nat.le_of_lt (p.before i)) (Nat.le_add_right ..))
  · intro i
    apply Nat.lt_of_le_of_lt _ (p.fit i)
    have := hf i; omega
  intro i j hj
  change outcome (e.m i) (h i) (d i) (n i) (v i) (d i+2*n i+1+j)=0
  have := p.before i
  rw [outcome,put,ite_eq_right (by omega),paint,ite_eq_right (by omega),Nat.add_assoc (d i),Nat.add_assoc]
  exact p.blank i _ (by have := hf i; omega)

theorem Zone.compact (p : Zone e l h d z) (hs : ∀ i, 2*n i+1+2*m i≤z i) (v w : I → Mem) :
    Act (e.replace (packed e h d n m v w)) (output e h d m w) (fun i => n i+m i) := by
  let r := packed e h d n m v w
  let T := fun i => n i+m i
  have hh := e.keep p.visible p.room.mem (v:=r)
    (fun i => carried_prefix _ (p.frozen i) (p.before i) _ _ _ _)
  have hg := p.room.replace r
  have hn : Know (e.replace r) n := by
    apply (hg.load (p.header.pull hh) p.limit).congr
    intro i
    have := p.before i
    simp only [r,Env.replace,packed,carried,outcome,put,paint,id_eq,ite_true]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  apply (hn.eval T).act
  let f := (e.replace r).next n
  have he := hg.pull ((e.replace r).next_refines n)
  have hk := hh.trans ((e.replace r).next_refines n)
  have hl (i) : d i+2*n i<f.seen i := by
    change _<e.seen i; have := p.fit i; have := hs i; omega
  have hd := ((p.dest.pull hk).addr.add
    (he.two.addr.mul (Know.bound (e.replace r) n).addr he) he).know (he.atWord hl)
  have hm : Know f m := (he.load hd hl).congr (fun i => carried_head ..)
  apply (hm.eval T).act
  exact ((p.next n).next m).move ((Know.bound (e.showing l) n).next m)
    (Know.bound ((e.showing l).next n) m) hs v w

theorem Zone.use (p : Zone e l h d z)
    (hs : ∀ i, 2*n i+1+(2*m i+s i)≤z i)
    (run : Writes (cacheEnv e h d n v) m w t s) :
    Act (e.replace (output e h d n v)) (output e h d m w) (fun i => t i+(n i+m i)) :=
  (run (Refines.refl _) (p.second hs v)).seq
    (p.compact (m:=m) (fun i => by have := hs i; omega) v w)

end RangeMode.AG
