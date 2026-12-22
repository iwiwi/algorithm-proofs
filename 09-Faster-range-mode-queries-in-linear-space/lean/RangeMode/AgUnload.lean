module

public import RangeMode.AgSlide

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

variable {I : Type} {e : Env I} {l h d n m z s t : I → Nat} {v w : I → Mem}

def packed (e : Env I) (h d n m : I → Nat) (v w : I → Mem) :=
  fun i => carried (e.m i) (h i) (d i) (n i) (m i) (v i) (w i)

theorem Zone.move (p : Zone e l h d z) (hn : Know (e.showing l) n)
    (hm : Know (e.showing l) m) (hs : ∀ i, 2*n i+1+2*m i≤z i) (v w : I → Mem) :
    Act (e.replace (packed e h d n m v w)) (output e h d m w) (fun i => n i+m i) := by
  let r := packed e h d n m v w
  let a := fun i => d i+2*n i+1
  let b := fun i => d i+2*m i
  let x := fun i => 2*m i
  let y := fun i => 2*n i+1
  let g := e.replace r
  have hf : Refines (e.showing l) (g.showing l) id :=
    e.hold (fun i => carried_prefix _ (p.frozen i) (p.before i) _ _ _ _)
  have hg := p.room.replace r
  have hx : Know (e.showing l) x := p.prefix.two.mul hm
    (p.sized (by intro i; have := hs i; omega))
  have hy : Know (e.showing l) y := ((p.prefix.two.addr.mul hn.addr p.prefix).add
    p.prefix.one.addr p.prefix).know (p.sized (by intro i; have := hs i; omega))
  have ha : Know (e.showing l) a := (p.dest.addr.add hy.addr p.prefix).know
    (p.sized (by intro i; unfold y; have := hs i; omega))
  have hb : Know (e.showing l) b := p.dest.add hx
    (p.sized (by intro i; have := hs i; omega))
  have hr : Region g l d x :=
    ⟨hg,fun i => Nat.le_trans (p.low i) (Nat.le_of_lt (p.before i)),
      fun i => Nat.le_trans (p.frozen i) (Nat.le_of_lt (p.before i)),
      fun i => by
        change d i+2*m i≤e.seen i
        have := p.fit i; have := hs i; omega,
      p.dest.pull hf,hx.pull hf⟩
  let u := fun i => coded (w i)
  have hw : Act g (fill g d x u) x := hr.slide (ha.pull hf) (by intro i; dsimp only [a,id_eq]; omega)
    (fun i => by
      change d i+2*n i+1+2*m i≤e.seen i
      have := p.fit i; have := hs i; omega)
    (fun i j hj => carried_copy _ _ _ _ _ _ _ _ hj)
  have hz := g.hold (u:=fill g d x u) (d:=l) (fun i => paint_prefix (hr.before i))
  have hp := hf.trans hz
  let f := g.replace (fill g d x u)
  have hd : Region f l b y :=
    ⟨hg.replace _,fun i => Nat.le_trans (hr.low i) (Nat.le_add_right ..),
      fun i => Nat.le_trans (hr.before i) (Nat.le_add_right ..),
      fun i => by
        change d i+2*m i+(2*n i+1)≤e.seen i
        have := p.fit i; have := hs i; omega,
      hb.pull hp,hy.pull hp⟩
  have hc := hd.fast (v:=fun _ _ => 0) ⟨fun _ _ => Know.zero _⟩
  have hk := hp.trans (hd.intact (fun _ _ => 0))
  have ht := Act.write (hd.room.replace _) (p.header.pull hk)
    ((hm.pull hk).eval (fun i => x i+y i)) p.low p.limit
  apply (((hw.seq hc).thenDo ht).atTime 2 (s:=fun i => n i+m i)
    (by intro i; dsimp only [x,y]; omega)).congr
  exact fun i j _ => congrFun (carried_finish _ (p.before i) _ _ _ _
    (fun k hk => p.blank i k (Nat.lt_of_lt_of_le hk (hs i)))) j

end RangeMode.AG
