module

public import RangeMode.AgWriteOffsets

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Ladder
variable {I : Type} {e : Env I} {l h d n j s t : I → Nat} {v : I → Nat → Mem}
  {w τ : I → Tape}

theorem Zone.grown (p : Zone e l h d (fun i => 2*storage (n i) (w i)+s i))
    (v : I → Nat → Mem) (j : I → Nat) (i : I) :
    EqTo (l i) (growing (e.m i) (h i) (d i) (n i) (w i) (v i) (j i)) (e.m i) := by
  have hl := Nat.le_trans (p.frozen i) (Nat.le_of_lt (p.before i))
  exact (EqTo.after (p.frozen i) _ _).trans
    ((paint_prefix (Nat.le_trans hl (Nat.le_add_right ..))).trans (paint_prefix hl))

theorem Zone.record (p : Zone e l h d (fun i => 2*storage (n i) (w i)+s i))
    (hn : Know (e.showing l) n) (hj : Know (e.showing l) j)
    (hi : ∀ i, j i<n i)
    (hw : Writes (e.showing l) (fun i => w i (j i)) (fun i => v i (j i)) t s) :
    Act (e.replace (fun i => growing (e.m i) (h i) (d i) (n i) (w i) (v i) (j i)))
      (fun i => growing (e.m i) (h i) (d i) (n i) (w i) (v i) (j i+1)) t := by
  let a := fun i => d i+2*n i
  let b := fun i => d i+2*j i
  let r := fun i => growing (e.m i) (h i) (d i) (n i) (w i) (v i) (j i)
  let m := fun i => directory (e.m i) (d i) (j i+1) (w i)
  let y := fun i => total (j i) (w i)
  let u := fun i => concat (w i) (v i) (j i)
  have hb : ∀ i, b i<e.seen i := by
    intro i
    have h1 := p.fit i; have := hi i; unfold storage at h1; unfold b; omega
  have hf := e.keep p.visible p.room.mem (p.grown v j)
  have hg := p.room.replace r
  have hk := (p.dest.addr.add (p.prefix.two.addr.mul hj.addr p.prefix) p.prefix).know
    (show Word (e.showing l) b from p.room.atWord hb)
  have hy : Know (e.replace r) y :=
    (hg.load (p.header.pull hf) p.limit).congr (fun i => by
      simp [r,y,Env.replace,growing,outcome,put])
  have hm : Act (e.replace r) (output (e.replace m) h a y u) t := by
    apply (Act.write hg (hk.pull hf) (hy.eval t) _ hb).congr
    · intro i
      have hz := p.blank i (2*j i+1) (by have := hi i; unfold storage; omega)
      exact fun k _ => congrFun (growing_push _ (p.before i) (hi i) (w i) (v i) hz) k
    intro i
    have := p.low i; have := p.before i
    change (e.a i).lo≤d i+2*j i; omega
  have hh := e.hold (u:=m) (d:=l) (fun i => paint_prefix
    (Nat.le_trans (p.frozen i) (Nat.le_of_lt (p.before i))))
  have hz : Zone (e.replace m) l h a (fun i => 2*(y i+w i (j i))+s i) := by
    have hd := (p.dest.addr.add (p.prefix.two.addr.mul hn.addr p.prefix) p.prefix).know
      (p.sized (x:=a) (by intro i; unfold a storage; omega))
    refine ⟨p.room.replace _,p.header.pull hh,hd.pull hh,p.low,p.frozen,
      fun i => Nat.lt_of_lt_of_le (p.before i) (Nat.le_add_right ..),?_,?_⟩
    · intro i
      have h1 := p.fit i; unfold storage at h1
      have hx : y i+w i (j i)≤total (n i) (w i) := partial_total (hi i) _
      change d i+2*n i+_ < e.seen i
      omega
    intro i k hk
    have := hi i
    have hx : y i+w i (j i)≤total (n i) (w i) := partial_total (hi i) _
    change paint (e.m i) (d i) (2*(j i+1)) _ (d i+2*n i+k)=0
    rw [paint,ite_eq_right (by omega),Nat.add_assoc]
    exact p.blank i _ (by unfold storage; omega)
  exact hm.thenDo (hz.extend u (hw.pull hh))

theorem Zone.assemble (p : Zone e l h d (fun i => 2*storage (n i) (w i)+s i))
    (hn : Know (e.showing l) n) (hw : Pieces (e.showing l) n w v τ s) :
    Act e (output e h d (fun i => storage (n i) (w i))
      (fun i => Ladder.assemble (n i) (w i) (v i))) (fun i => n i+total (n i) (τ i)) := by
  let r := fun i => growing (e.m i) (h i) (d i) (n i) (w i) (v i)
  let b := fun i => r i (n i)
  let T := fun i => n i+total (n i) (τ i)
  have hb : Act (e.replace (fun i => put (e.m i) (h i) 0)) b T := by
    apply Act.times (v:=r) (τ:=τ) p.started.room
      (hn.pull (e.keep p.visible p.room.mem (fun i => EqTo.after (p.frozen i) _ _)))
    · intro i; simp only [r,growing_start,Env.replace]; exact EqTo.refl _ _
    let k := Iter.i (n:=n)
    let a := (e.on k).next Iter.j
    have hf : Refines (e.showing l) (a.showing (l ∘ k)) k :=
      ((e.showing l).on_refines k).trans (Env.next_refines _ Iter.j)
    have hj : Know (a.showing (l ∘ k)) Iter.j := Know.bound ((e.showing l).on k) _
    exact ((p.on k).next Iter.j).record (hn.pull hf) hj Iter.lt (hw hf hj Iter.lt)
  have hg := p.room.replace b
  have hf := e.keep p.visible p.room.mem (p.grown v n)
  have hy : Know (e.replace b) (fun i => total (n i) (w i)) :=
    (hg.load (p.header.pull hf) p.limit).congr (fun i => by
      simp [b,r,Env.replace,growing,outcome,put])
  have hx : Know (e.replace b) (fun i => storage (n i) (w i)) :=
    (hn.pull hf).add hy (p.sized (x:=fun i => storage (n i) (w i)) (by intro i; omega))
  apply ((p.start.mono (fun i => Nat.zero_le (T i))).thenDo hb).thenDo
  apply (Act.write hg (p.header.pull hf) (hx.eval T) p.low p.limit).congr
  intro i
  exact fun j _ => congrFun (growing_end (e.m i) (p.before i) (n i) (w i) (v i)) j

theorem Pieces.assemble (p : Pieces e n w v τ s) (hn : Know e n) :
    Writes e (fun i => storage (n i) (w i)) (fun i => Ladder.assemble (n i) (w i) (v i))
      (fun i => n i+total (n i) (τ i)) s := by
  intro J g f l h d hf hz
  exact hz.assemble (hn.pull hf) (p.pull hf)

end RangeMode.AG
