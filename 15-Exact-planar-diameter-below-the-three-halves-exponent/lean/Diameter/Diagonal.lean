module

public import Diameter.Complex

@[expose] public section

namespace Diameter.Polygon

/-- The single geometric query needed by the polygon algorithm. -/
def Diagonal (n : Nat) (T : Faces) (q : Test) (fee : Nat) :=
  ∀ a b c d, a < b → b < c → c < d → d < n →
    ((q a b c d).out = true ↔ T (four a b c d) a b c) ∧ (q a b c d).work ≤ fee

namespace Complex

variable {n a b c d i j l r m fee : Nat} {s : Set} {E : Links} {T : Faces}
  {q : Test} (C : Complex n E T)

include C

theorem quad (ab : a < b) (bc : b < c) (cd : c < d) (dn : d < n) :
    T (four a b c d) a b c ∨ T (four a b c d) b c d := by
  let U := four a b c d
  have W : Within n U := by intro i e; unfold U four at e; omega
  have low : U a := .inl rfl
  have high : U d := .inr (.inr (.inr rfl))
  have bounds : ∀ i, U i → a ≤ i ∧ i ≤ d := by intro i e; unfold U four at e; omega
  have mid : U b := .inr (.inl rfl)
  obtain ⟨k,ak,kd,w⟩ := C.front W low high ⟨b,ab,by omega,mid⟩ (.inl bounds)
  obtain ⟨x,y,_⟩ := C.sides ak kd w
  have sk : U k := (C.ends x).2.2
  unfold U four at sk
  rcases (show k = b ∨ k = c by omega) with e|e
  · subst k
    obtain ⟨i,bi,id,t⟩ := C.front W mid high
      ⟨c,bc,cd,.inr (.inr (.inl rfl))⟩ (.inr (.inl ⟨a,ab,w⟩))
    have si : U i := (C.ends (C.sides bi id t).1).2.2
    unfold U four at si
    have e : i = c := by omega
    right
    rwa [e] at t
  subst k
  obtain ⟨i,ai,ic,t⟩ := C.front W low (C.ends x).2.2
      ⟨b,ab,bc,mid⟩ (.inr (.inr ⟨d,cd,w⟩))
  have si : U i := (C.ends (C.sides ai ic t).1).2.2
  unfold U four at si
  have e : i = b := by omega
  left
  rwa [e] at t

theorem yes (Q : Diagonal n T q fee) (ab : a < b) (bc : b < c) (cd : c < d)
    (dn : d < n) (ac : E (four a b c d) a c) : (q a b c d).out = true := by
  apply (Q a b c d ab bc cd dn).1.mpr
  rcases C.quad ab bc cd dn with h|h
  · exact h
  exact (C.separate ab bc cd ac (C.sides bc cd h).2.2).elim

theorem no (Q : Diagonal n T q fee) (ab : a < b) (bc : b < c) (cd : c < d)
    (dn : d < n) (bd : E (four a b c d) b d) : (q a b c d).out = false := by
  cases h : (q a b c d).out with
  | false => rfl
  | true =>
    have hit := (Q a b c d ab bc cd dn).1.mp h
    exact (C.separate ab bc cd (C.sides ab bc hit).2.2 bd).elim

theorem merge (Q : Diagonal n T q fee) (lm : l ≤ m) (mr : m < r) (hi : r < n) :
    Merge (E (segment l r)) (E (segment l m)) (E (segment (m+1) r)) l m r q fee where
  full := C.filled hi
  green := C.filled (by omega)
  red := C.filled hi
  left {a c} la cm e := by
    have := (C.ends e).2.1
    exact C.clip e (by intro i h; unfold segment at *; omega) ⟨la,by omega⟩ ⟨by omega,cm⟩
  right {d b} md br e := by
    have := (C.ends e).2.1
    exact C.clip e (by intro i h; unfold segment at *; omega) ⟨md,by omega⟩ ⟨by omega,br⟩
  cost _ ab bc cd dr := (Q _ _ _ _ ab bc cd (by omega)).2
  yes la ab bc cd dr e := C.yes Q ab bc cd (by omega) (C.clip e
    (by intro i h; unfold four at h; unfold segment; omega)
    (.inl rfl) (.inr (.inr (.inl rfl))))
  no la ab bc cd dr e := C.no Q ab bc cd (by omega) (C.clip e
    (by intro i h; unfold four at h; unfold segment; omega)
    (.inr (.inl rfl)) (.inr (.inr (.inr rfl))))
  stopLeft {a d c b i} la ad dc cm mb br u v w win ai im ib := by
    have g := C.segment_witness (by omega) u v w
    have t := (Q a d c b ad dc (by omega) (by omega)).1.mp win
    have ac := (C.sides ad dc (C.join ad dc g t)).2.2
    apply Nat.le_of_not_gt
    intro ic
    exact C.separate ai ic (by omega) ac (C.clip ib
      (by intro j hj; unfold union segment four at *; omega)
      (.inl ⟨by omega,im⟩) (.inr (.inr (.inr (.inr rfl)))))
  stopRight {a d c b i} la am md dc cb br u v w win mi ib ai := by
    have g := C.segment_witness hi u v w
    have ad : a < d := by omega
    rcases C.quad ad dc cb (by omega) with t|t
    · have := (Q a d c b ad dc cb (by omega)).1.mpr t
      simp [win] at this
    have db := (C.sides dc cb (C.join dc cb g t)).2.2
    apply Nat.le_of_not_gt
    intro di
    exact C.separate ad di ib (C.clip ai
      (by intro j hj; unfold union segment four at *; omega)
      (.inr (.inl rfl)) (.inl ⟨mi,by omega⟩)) db

theorem family (Q : Diagonal n T q fee) :
    Family (fun l r => E (segment l r)) n q fee where
  filled _ hi := C.filled hi
  rim {l r} lr hi := C.rim (by intro i e; unfold segment at e; omega)
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ lr (fun _ => id)
  join x y z := C.merge Q x y z

end Complex
end Diameter.Polygon
