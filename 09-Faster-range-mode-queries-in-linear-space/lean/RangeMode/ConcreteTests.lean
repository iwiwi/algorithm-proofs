module

public import RangeMode.ConcreteImage

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def address (q : Nat) (i : Exp) := W (K q * R 0 + i)

def forward (yes no : Cmd) :=
  cond (address 2 (address 1 (R 14))) (address 3 (R 14) + R 13) no
    (cond (address 4 (address 1 (R 14) + (address 3 (R 14) + R 13))) (R 16) yes no)

def backward (yes no : Cmd) :=
  cond (R 13) (address 3 (R 14))
    (cond (address 4 (address 1 (R 14) + (address 3 (R 14) - R 13))) (R 16) no yes)
    no

def OccTest (fwd : Bool) (a : Positions.Access) (q : Nat) :=
  if fwd then Positions.ahead a q else Positions.behind a q

def branch (fwd : Bool) (yes no : Cmd) :=
  if fwd then forward yes no else backward yes no

theorem use_fwd {A : List Nat} {r m : Tape} {i t q : Nat}
    (hm : Positions.Correct A (occ A.length m))
    (hn : r 0 = A.length) (hi : r 14 = i) (ht : r 13 = t) (hq : r 16 = q)
    (hb : i < A.length) (hc : t ≤ A.length)
    {yes no : Cmd} {u v k}
    (h : Exec (cap A.length) (if Positions.ahead (occ A.length m) q i t then yes else no)
      r m u v k) :
    Exec (cap A.length) (forward yes no) r m u v (2+k) := by
  have h1 := hm.start i hb
  have h2 := hm.size i hb
  have h3 := hm.idx i hb
  have h4 := Positions.ord_lt hb
  have h5 := Positions.fits A (Positions.key A i)
  dsimp only [occ] at h1 h2 h3
  simp only [Positions.ahead,occ,h1,h3] at h
  unfold cap at h ⊢
  unfold forward address
  split at h
  · rename_i hval
    rw [← show 1+(1+k) = 2+k by omega]
    apply takeNo (by msimp <;> omega)
    simp only [decide_eq_true_eq] at h
    split at h
    · exact takeYes (by msimp <;> omega) h
    · exact takeNo (by msimp <;> omega) h
  · simp only [Bool.false_eq_true,ite_false] at h
    exact (takeYes (by msimp <;> omega) h).le (by omega)

theorem use_bwd {A : List Nat} {r m : Tape} {i t q : Nat}
    (hm : Positions.Correct A (occ A.length m))
    (hn : r 0 = A.length) (hi : r 14 = i) (ht : r 13 = t) (hq : r 16 = q)
    (hb : i < A.length) (hc : t ≤ A.length)
    {yes no : Cmd} {u v k}
    (h : Exec (cap A.length) (if Positions.behind (occ A.length m) q i t then yes else no)
      r m u v k) :
    Exec (cap A.length) (backward yes no) r m u v (2+k) := by
  have h1 := hm.start i hb
  have h2 := hm.size i hb
  have h3 := hm.idx i hb
  have h4 := Positions.ord_lt hb
  have h5 := Positions.fits A (Positions.key A i)
  dsimp only [occ] at h1 h2 h3
  simp only [Positions.behind,occ,h1,h3] at h
  unfold cap at h ⊢
  unfold backward address
  split at h
  · rename_i hval
    rw [← show 1+(1+k) = 2+k by omega]
    apply takeYes (by msimp <;> omega)
    simp only [decide_eq_true_eq] at h
    split at h
    · exact takeNo (by msimp <;> omega) h
    · exact takeYes (by msimp <;> omega) h
  · simp only [Bool.false_eq_true,ite_false] at h
    exact (takeNo (by msimp <;> omega) h).le (by omega)

theorem use_branch (fwd : Bool) {A : List Nat} {r m : Tape} {i t q : Nat}
    (hm : Positions.Correct A (occ A.length m))
    (hn : r 0 = A.length) (hi : r 14 = i) (ht : r 13 = t) (hq : r 16 = q)
    (hb : i < A.length) (hc : t ≤ A.length)
    {yes no : Cmd} {u v k}
    (h : Exec (cap A.length) (if OccTest fwd (occ A.length m) q i t then yes else no)
      r m u v k) :
    Exec (cap A.length) (branch fwd yes no) r m u v (2+k) := by
  cases fwd
  · exact use_bwd hm hn hi ht hq hb hc h
  · exact use_fwd hm hn hi ht hq hb hc h

end RangeMode.Concrete
