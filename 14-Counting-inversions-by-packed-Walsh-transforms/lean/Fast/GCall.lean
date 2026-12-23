module

public import Fast.GClear

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

/-- Every preparation step writes the requested word to its assigned input
position. Reads may use arbitrary saved coordinates and preceding results. -/
def Setup (n : ℕ) (m : Heap) (body : Code) (d x : Tape) :=
  ∀ i, i < n → ∀ u, Saved n m u →
    Step n body (source n i) u (wr u 0 (d i) (x (d i))) 100

def Filled (n : ℕ) (m : Heap) (d x : Tape) (j : ℕ) (u : Heap) :=
  Saved n m u ∧ (∀ i, i < j → u 0 (d i) = x (d i)) ∧
  ∀ b i, i < localSize n → (b ≠ 0 ∨ n ≤ i) → u b i = 0

def call (body p : Code) := clear ▷ Code.repeat 1 (.reg 0) body ▷ p

theorem call_add {body p : Code} (hb : body.addShift) (hp : p.addShift) :
    (call body p).addShift := ⟨wipe_add 32,⟨trivial,hb⟩,hp⟩

variable {n t : ℕ} {x d : Tape} {m v y : Heap} {body p : Code}

theorem setup_run (hs : Setup n m body d x) (hd : Listing n d)
    (hz : ∀ b i, i < off n → v b i=0) (hv : Saved n m v) :
    ∃ u, Step n (.repeat 1 (.reg 0) body) (init n) v u (110*(n+1)) ∧
      Same (localSize n) (start (indices n x)) u ∧ Saved n m u := by
  have init0 : Filled n m d x 0 v :=
    ⟨hv,by simp,fun b i hi _ => hz b i (hi.trans_le (begins n))⟩
  obtain ⟨u,hu,su,eu,zu⟩ := Run.loopState (i:=1) (p:=body) (Filled n m d x) 100
    (en (show init n 0=n from rfl)) init0 (fun j hj w hw => by
      have lj := hd.range j hj
      refine ⟨_,hs j hj w hw.1,?_,?_,?_⟩
      · intro b i hi
        have eq := hw.1 b i hi
        have hp := (local_lt lj.le).trans_le (begins n)
        by_cases e : b=0
        · subst b; rw [wr_self,put_ne (by omega)]; exact eq
        rw [wr_other e]; exact eq
      · intro k hk
        rw [wr_self]
        by_cases h : k=j
        · subst k; exact put_eq
        rw [put_ne (show d k ≠ d j from fun e => h (hd.inj _ (by omega) _ hj e))]
        exact hw.2.1 _ (by omega)
      intro b i hi he
      have eq := hw.2.2 b i hi he
      by_cases e : b=0
      · subst b
        have hi' := he.resolve_left (not_not.mpr rfl)
        rw [wr_self,put_ne (by omega)]; exact eq
      rw [wr_other e]; exact eq)
    (t:=110*(n+1)) (by change 1+2+_+_ ≤ _; omega)
  refine ⟨u,hu,?_,su⟩
  intro b i hi
  by_cases h : b=0 ∧ i<n
  · obtain ⟨rfl,hl⟩ := h
    obtain ⟨j,hj,he⟩ := hd.surj i hl
    rw [show u 0 i = x i by simpa only [he] using eu j hj]
    simp [start,index_get hl]
  have he : b ≠ 0 ∨ n ≤ i := by
    by_cases e : b=0
    · exact .inr (Nat.le_of_not_gt (fun l => h ⟨e,l⟩))
    exact .inl e
  rw [zu b i hi he]
  by_cases hb : b=0
  · have hn : (indices n x).length ≤ i := by rw [indices_length]; exact he.resolve_left (not_not.mpr hb)
    simp [start,List.getElem?_eq_none hn]
  simp [start,hb]

theorem call_run (hs : Setup n m body d x) (hd : Listing n d)
    (hr : Run (width n) (localSize n) p (init n) (start (indices n x)) y t) :
    ∃ u, Step n (call body p) (init n) m u (33000*(n+1)+t) ∧
      Same (localSize n) y u ∧ Saved n m u := by
  obtain ⟨v,hv,zv,sv⟩ := clear_run n m
  obtain ⟨u,hu,eu,su⟩ := setup_run hs hd zv sv
  obtain ⟨w,hw,ew,sw⟩ := use_local (begins n) (off_le n) eu hr
  exact ⟨w,(hv.seq (hu.seq hw)).more (by omega),ew,su.then sw⟩

end Fast.Geo
