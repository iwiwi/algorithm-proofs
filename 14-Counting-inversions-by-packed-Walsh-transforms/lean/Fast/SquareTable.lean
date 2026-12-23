module

public import Fast.Digits

@[expose] public section
namespace Fast.Shift
open Inv Inv.RAM Fast.Arith

def jE : E := .reg 8
def nextE := squareE jE + jE + jE + 1
def advance := Code.store 30 (offsetE+(jE+1)) nextE
def fill := Code.store 30 offsetE 0 ▷ .repeat 8 countE advance
def startup := findK ▷ fill

structure Prefix (a : Inv.Scale) (m : Heap) (i : ℕ) (v : Heap) : Prop where
  data : Image (cells a) m v
  key : v 10 0=a.K
  values : ∀ j, j ≤ i → v 30 (cells a+j)=j*j

structure Sim (a : Inv.Scale) (m v : Heap) : Prop where
  data : Image (cells a) m v
  squares : Squares a v

variable {a : Inv.Scale} {i x : ℕ} {m v : Heap} {r : Tape}

theorem preserved (h : Image (cells a) m v) (j : ℕ) :
    Image (cells a) m (wr v 30 (cells a+j) x) := by
  intro b i hi
  by_cases e : b=30
  · subst b
    rw [wr_self,put_ne (by simp +decide [reserve]; omega)]
    exact h _ _ hi
  rw [wr_other e]; exact h _ _ hi

theorem first (h : Image (cells a) m v) (hk : v 10 0=a.K) :
    Prefix a m 0 (wr v 30 (cells a) 0) := by
  refine ⟨preserved h 0,by simp +decide [hk],?_⟩
  intro j hj
  simp [show j=0 by omega]

theorem Prefix.succ (h : Prefix a m i v) :
    Prefix a m (i+1) (wr v 30 (cells a+(i+1)) ((i+1)*(i+1))) := by
  refine ⟨preserved h.data _,by simp +decide [h.key],?_⟩
  intro j hj
  rw [wr_self]
  by_cases e : j=i+1
  · subst j; rw [put_eq]
  rw [put_ne (by omega)]
  exact h.values j (by omega)

theorem step (r : Tape) (h : Prefix a m i v) (hi : i < 4*a.N) :
    ∃ z, Run (wide a) (capacity a) advance (put r 8 i) v z 60 ∧ Prefix a m (i+1) z := by
  let t := put r 8 i
  have ei : Fits a t v jE i := .regEq put_eq (small (by have := Fsmall a; omega))
  have ej := ei.add one (small (by have := Fsmall a; omega))
  have eo := offset_eval (r:=t) h.key
  have en := (eo.add ei (address_fit hi.le)).load (index_fit hi.le)
    (h.values i le_rfl) (square_fit hi.le)
  have id : i*i+i+i+1 = (i+1)*(i+1) := by ring
  have hw := square_fit (i:=i+1) hi
  rw [← id] at hw
  have ee : Fits a t v nextE ((i+1)*(i+1)) :=
    (((en.add ei (by omega)).add ei (by omega)).add one hw).change id
  have ea := eo.add ej (address_fit hi)
  exact ⟨_,(Run.store ea (index_fit hi) ee).more (by decide),h.succ⟩

theorem fill_run (r : Tape) (h : Image (cells a) m v) (hk : v 10 0=a.K) :
    ∃ z, Run (wide a) (capacity a) fill r v z (300*a.N) ∧ Sim a m z := by
  have es := Run.store (b:=30) (offset_eval (r:=r) hk) (index_fit (i:=0) (Nat.zero_le _))
    Eval.zero
  have hf := first h hk
  obtain ⟨z,hz,iz⟩ := Run.loopState (i:=8) (p:=advance) (r:=r) (Prefix a m) 60
    (count_eval hf.key) hf (fun _ hi _ v => step _ v hi) (t:=270*a.N) (by
      change 6+2+2*(4*a.N)+(4*a.N)*60 ≤ _
      have := a.npos; omega)
  refine ⟨z,(es.seq hz).more ?_,iz.data,iz.key,iz.values⟩
  change 8+270*a.N+1 ≤ _
  have := a.npos; omega

theorem startup_run {xs : List ℕ} (ha : a=scale xs.length) :
    ∃ v, Run (wide a) (capacity a) startup (init xs.length) (start xs) v (350*a.N) ∧
      Sim a (start xs) v := by
  obtain ⟨v,hv,iv,kv⟩ := find_reserved ha (cells a) _ (cap_pos a)
  obtain ⟨z,hz,sz⟩ := fill_run (init xs.length) iv kv
  exact ⟨z,(hv.seq hz).more (by have := a.npos; omega),sz⟩

end Fast.Shift
