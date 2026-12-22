module

public import RangeMode.AgTuple

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- Loop contexts expose the current index and all invariant registers. -/
structure Iter {I : Type} (n : I → Nat) where
  i : I
  j : Nat
  lt : j < n i

variable {I : Type} {e : Env I} {n : I → Nat} {s k : Nat} {i : I}
  {v : I → Nat → Tape} {ρ r m u : Tape}

def entry (j : Nat) (v : Tape) : Tape := fun q => if q=0 then j else v (q-1)

def Env.iter (e : Env I) (n : I → Nat) (s : Nat) (v : I → Nat → Tape) : Env (Iter n) :=
  (e.on Iter.i).more (1+s) (fun p => entry p.j (v p.i p.j))

theorem Env.iter_refines (e : Env I) (n : I → Nat) (s : Nat) (v : I → Nat → Tape) :
    Refines e (e.iter n s v) Iter.i := (e.on_refines Iter.i).trans (Env.more_refines ..)

theorem Know.iter {x : I → Nat} (h : Know e x) (n : I → Nat) (s : Nat) (v : I → Nat → Tape) :
    Know (e.iter n s v) (fun p => x p.i) := h.pull (e.iter_refines n s v)

theorem Know.index (e : Env I) (n : I → Nat) (s : Nat) (v : I → Nat → Tape) :
    Know (e.iter n s v) Iter.j := Know.field _ _ _ (by omega : 0<1+s)

theorem Know.acc (e : Env I) (n : I → Nat) (s : Nat) (v : I → Nat → Tape) {p : Nat} (hp : p<s) :
    Know (e.iter n s v) (fun j => v j.i j.j p) := by
  apply (Know.field (e.on (Iter.i : Iter n → I)) (1+s)
    (fun j => entry j.j (v j.i j.j)) (by omega : p+1<1+s)).congr
  intro j; simp [entry]

def aux (k s : Nat) := k+2+(1+s)

structure InLoop {I : Type} (e : Env I) (n : I → Nat) (s : Nat) (v : I → Nat → Tape)
    (k : Nat) (ρ : Tape) (i : I) (r m : Tape) (j : Nat) (u y : Tape) : Prop where
  saved : EqTo k u r
  same : y=m
  limit : u k=n i
  one : u (k+1)=1
  index : u (k+2)=j
  acc : Segment u (k+3) s (v i j)
  src : Ready e i (u ∘ ρ) y
  legal : Valid (e.a i).w ⟨0,u,y⟩

theorem InLoop.inputs {j : Nat} {y : Tape} (h : InLoop e n s v k ρ i r m j u y)
    (hj : j<n i) :
    Ready (e.iter n s v) ⟨i,j,hj⟩ (u ∘ slotNames e.d (k+2) ρ) y := by
  let p : Iter n := ⟨i,j,hj⟩
  have hh : Ready (e.on Iter.i) p (u ∘ ρ) y := ⟨h.src.regs,h.src.mem⟩
  apply hh.more
  intro d hd
  change d<1+s at hd
  change u (k+2+d) = entry j (v i j) d
  cases d with
  | zero => exact h.index
  | succ d =>
    rw [show k+2+d.succ=k+3+d by omega]
    simpa [entry] using h.acc d (by omega)

def again (k s : Nat) (b : Block) :=
  b.seq ((Block.moves (k+3) (aux k s) s).seq (Block.bin (k+2) .add (k+2) (k+1)))

theorem InLoop.next {j : Nat} {y w : Tape} (h : InLoop e n s v k ρ i r m j u y)
    (hj : j<n i) (hp : Names e.d k ρ) {b : Block} {t : Nat}
    (go : Goes (e.a i) b u y w y t) (eq : EqTo (aux k s) w u)
    (hw : Segment w (aux k s) s (v i (j+1))) :
    ∃ z, Goes (e.a i) (again k s b) u y z y (t+(s+1)) ∧
      InLoop e n s v k ρ i r m (j+1) z y := by
  have ha : k+3+s ≤ aux k s := by unfold aux; omega
  obtain ⟨z,gz,ez,hz,_⟩ := Goes.moveAll (a:=e.a i) (r:=w) (m:=y) ha
  have zv := hz.trans hw
  have zu := ez.trans (eq.weaken (by omega))
  have hl : j+1<2^(e.a i).w :=
    Nat.lt_of_le_of_lt hj (by rw [←h.limit]; exact h.legal.1 k)
  have hv : Op.apply .add (e.a i).w (z (k+2)) (z (k+1)) = j+1 := by
    rw [zu _ (by omega),zu _ (by omega),h.one,h.index]
    exact Nat.mod_eq_of_lt hl
  have hg := go.seq (gz.seq (Goes.bin_eq (k+2) .add (k+2) (k+1) hv))
  let d := put z (k+2) (j+1)
  have du : EqTo (k+2) d u := (zu.weaken (by omega)).put (Nat.le_refl _) _
  have dr := du.weaken (by omega : k≤k+2)
  refine ⟨d,hg,dr.trans h.saved,h.same,(du k (by omega)).trans h.limit,
    (du (k+1) (by omega)).trans h.one,by simp [d,put],?_,h.src.extend hp dr,hg.valid h.legal⟩
  intro q hq
  rw [show d=put z (k+2) (j+1) by rfl,put,ite_eq_right (by omega),zv q hq]

end RangeMode.AG
