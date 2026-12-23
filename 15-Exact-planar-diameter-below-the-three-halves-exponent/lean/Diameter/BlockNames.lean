module

public import Diameter.Sheets

@[expose] public section

namespace Diameter.Cuts

variable {b m : Nat} (c : Cuts b m)

def len (i : Fin m) := c.stop i - (c.lo i).val

theorem pos_len (i : Fin m) : 0 < c.len i := Nat.sub_pos_of_lt (c.range i).1

def col (i : Fin m) (j : Nat) : Fin b :=
  if h : j < c.len i then
    ⟨(c.lo i).val+j,by have := c.range i; unfold len at h;omega⟩
  else c.lo i

theorem col_first (i : Fin m) : c.col i 0 = c.lo i := by
  rw [col,dite_eq_left (c.pos_len i)];rfl

theorem col_num (i : Fin m) {j : Nat} (l : j < c.len i) :
    (c.col i j).val = (c.lo i).val+j := by rw [col,dite_eq_left l]

theorem col_mem (i : Fin m) (j : Nat) : c.Has (c.col i j) i := by
  by_cases lt : j < c.len i
  · unfold Has;rw [c.col_num _ lt];unfold len at lt;omega
  rw [col,dite_eq_right lt];exact c.has_lo _

def offset (i : Fin m) (x : Fin b) := x.val - (c.lo i).val

theorem offset_lt {i : Fin m} {x : Fin b} (h : c.Has x i) : c.offset i x < c.len i := by
  unfold Has at h; unfold offset len;omega

theorem col_at {i : Fin m} {x : Fin b} (h : c.Has x i) : c.col i (c.offset i x) = x :=
  Fin.ext ((c.col_num _ (c.offset_lt h)).trans (Nat.add_sub_of_le h.1))

end Diameter.Cuts

namespace Diameter.Names

open Planar.QCircuit

variable {X : Type} {b m n k w r d e : Nat} {f : X → Fin b → Int}
  {I : Index X n} {c : Cuts b m} {a : Fin m → Input X}

def row (c : Cuts b m) (f : X → Fin b → Int) (i : Fin m) (x : X) (j : Nat) :=
  f x (c.col i j)

abbrev Sheets (X : Type) (m : Nat) := Fin m → Sheet X

structure Full (c : Cuts b m) (f : X → Fin b → Int) (r : Nat) (s : Sheets X m) : Prop where
  ok : ∀ i, (s i).Right (c.len i) (row c f i)
  bound : ∀ i, (s i).count ≤ r

variable {s : Sheets X m}

theorem Full.first (h : Full c f r s) (i : Fin m) (x : X) :
    ((s i).code x).initial = f x (c.lo i) := by rw [(h.ok i).first,row,c.col_first]

theorem Full.val (h : Full c f r s) (i : Fin m) (j : Fin b) (mem : c.Has j i) (x : X) :
    (s i).value ((s i).code x).tag (c.offset i j) = f x j - f x (c.lo i) := by
  rw [(h.ok i).eq _ _ (c.offset_lt mem),delta,row,row,c.col_at mem,c.col_first]

theorem Full.tag (h : Full c f r s) (i : Fin m) (x : X) : ((s i).code x).tag < r :=
  Nat.lt_of_lt_of_le ((h.ok i).mem x) (h.bound i)

def combine (I : Index X n) (c : Cuts b m) (a : Fin m → Input X) : Meter (Sheets X m) :=
  let q := Slots.store (Index.fin m) (fun i => pack I (a i) (c.len i))
  ⟨Slots.atKey (Index.fin m) q.out,q.work+1⟩

def totalFee (n m w d e r k : Nat) := 2+(fee n w d e r k+4)*m+1

theorem combine_spec (cap : n < 2^k) (width : ∀ i, c.len i ≤ w)
    (ok : ∀ i, Valid (a i) I (c.len i) (row c f i) d e)
    (lim : ∀ i, Counts (row c f i) (c.len i) r) :
    let z := combine I c a
    Full c f r z.out ∧ z.work ≤ totalFee n m w d e r k := by
  have y (i : Fin m) := spec (ok i) (c.pos_len i) cap (lim i)
  constructor
  · constructor
    · intro i
      rw [combine];dsimp only;rw [Slots.load]
      exact (y i).1
    intro i
    rw [combine];dsimp only;rw [Slots.load]
    exact (y i).2.1
  apply Nat.add_le_add_right
  apply Slots.cost
  intro i
  apply Nat.le_trans (y i).2.2
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (width i)) _) _) _) _)) _) _) _) _

theorem profileCount {V D F : Type} {A : Layout V D} {face : D → F} {G : Graph V}
    {δ : V → V → Int} {v H h R : Nat} (S : A.Sphere face v h H)
    (dist : Realizes G δ) (draw : Drawn G A) (center : X → V) (site : Fin b → V)
    (width : ∀ i, c.len i ≤ w)
    (matchAt : ∀ x y, f x y = δ (center x) (site y))
    (near : ∀ i x y, c.Has x i → c.Has y i → ∃ a, Walk G (site x) (site y) a ∧ a ≤ (R : Int))
    (i : Fin m) : Counts (row c f i) (c.len i) ((w*Profiles.length R+1)^3) := by
  have bound (x : X) (j : Nat) :
      delta (row c f i) x j = Profiles.relative δ center (site ∘ c.col i) x j := by
    simp only [delta,row,Profiles.relative,Function.comp_apply,matchAt]
  intro xs nd
  apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (width i)) _) 3)
  apply Profiles.count S dist draw center (site ∘ c.col i) R (c.len i)
  · intro x _
    apply Profiles.by_walks dist
    intro j _
    obtain ⟨a,p,u⟩ := near i _ _ (c.col_mem i 0) (c.col_mem i j)
    obtain ⟨b,q,v⟩ := near i _ _ (c.col_mem i j) (c.col_mem i 0)
    exact ⟨a,b,p,q,u,v⟩
  apply nd.imp
  rintro x y ⟨j,hj,ne⟩
  rw [bound,bound] at ne
  exact ⟨j,hj,ne⟩

end Diameter.Names
