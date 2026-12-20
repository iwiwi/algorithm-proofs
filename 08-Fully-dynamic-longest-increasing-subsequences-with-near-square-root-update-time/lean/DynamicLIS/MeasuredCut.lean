module

public import DynamicLIS.MeasuredJoin

@[expose] public section

set_option autoImplicit false
namespace DynamicLIS.Measured
open Machine
open Rope (Ratio levels)
variable {K T : Type} [LT K] [DecidableLT K] {M : Schema K T}
  {xs ys : List T} {p q e : Value K} {a b i j W t u v : Nat}
  {self f g c mix : Code}

def Cuts (M : Schema K T) (W : Nat) (self f : Code) (e : Value K)
    (xs ys : List T) (t : Nat) := ∃ l r,
  Runs W self f e (.pair l r) t ∧ Stores M xs l ∧ Stores M ys r

structure Cutter (M : Schema K T) (W : Nat) (cut : Code) (c : Nat) : Prop where
  run : ∀ {xs : List T} {p i caller}, M.atom xs p → M.valid xs → 3*xs.length ≤ W →
    0<i → i<xs.length → Cuts M W caller cut (.pair (box M 1 xs p) (.nat i))
      (xs.take i) (xs.drop i) c

theorem Cuts.weaken (h : Cuts M W self f e xs ys t) (ht : t≤u) :
    Cuts M W self f e xs ys u := by
  obtain ⟨_,_,hf,hx,hy⟩ := h
  exact ⟨_,_,hf.weaken ht,hx,hy⟩

theorem Cuts.yes {z : Value K} (hg : Cuts M W self g e xs ys v)
    (hf : Runs W self f e z t) (h : z.truth=true) :
    Cuts M W self (.branch f g c) e xs ys (t+v+2) := by
  obtain ⟨_,_,hp,hx,hy⟩ := hg
  exact ⟨_,_,hf.yes h hp,hx,hy⟩

theorem Cuts.no {z : Value K} (hg : Cuts M W self g e xs ys v)
    (hf : Runs W self f e z t) (h : z.truth=false) :
    Cuts M W self (.branch f c g) e xs ys (t+v+2) := by
  obtain ⟨_,_,hp,hx,hy⟩ := hg
  exact ⟨_,_,hf.no h hp,hx,hy⟩

def goLeft (mix : Code) :=
  Code.thenDo (.pair (.thenDo (.pair (lc lo) hi) .again) (rc lo))
    (.pair lo.getL (.thenDo (.pair lo.getR hi) (join mix)))

def goRight (mix : Code) :=
  Code.thenDo (.pair (lc lo) (.thenDo (.pair (rc lo) (.diff hi (len (lc lo)))) .again))
    (.pair (.thenDo (.pair lo hi.getL) (join mix)) hi.getR)

def cutStep (mix cut : Code) :=
  Code.branch hi
    (.branch (.lt hi (len lo))
      (.branch (.eq (wt lo) .one) cut
        (.branch (.le hi (len (lc lo))) (goLeft mix) (goRight mix)))
      (.pair lo empty))
    (.pair empty lo)

def splitAt (mix cut : Code) := Code.fix (cutStep mix cut)

theorem Mixer.goLeft (m : Mixer M W mix u) (hy : Node M b ys q)
    (hv : M.valid (xs++ys)) (hw : 3*(xs++ys).length ≤ W) (hi' : i≤xs.length)
    (ih : Cuts M W self self (.pair p (.nat i)) (xs.take i) (xs.drop i) t) :
    Cuts M W self (Measured.goLeft mix) (.pair (box M (a+b) (xs++ys) (.pair p q)) (.nat i))
      ((xs++ys).take i) ((xs++ys).drop i) (t+joinCost W u+60) := by
  obtain ⟨l,r,he,h₁,h₂⟩ := ih
  have hv' := Schema.drop hv i
  rw [List.take_append_of_le_length hi',List.drop_append_of_le_length hi']
  rw [List.drop_append_of_le_length hi'] at hv'
  have hw' : 3*(xs.drop i ++ ys).length ≤ W := by
    simp only [List.length_append,List.length_drop] at hw ⊢; omega
  obtain ⟨n,z,hz,hn⟩ := m.concat (self := self) h₂ ⟨_,hy⟩ hv' hw'
  have h : Runs W self lo (.pair (box M (a+b) (xs++ys) (.pair p q)) (.nat i)) _ 1 := .left
  have run := ((h.getR.getL.pair Runs.right).call he).pair h.getR.getR
  have h' : Runs W self lo (.pair (.pair l r) q) _ 1 := .left
  exact ⟨_,_,(run.seq (h'.getL.pair ((h'.getR.pair Runs.right).seq hz))).weaken
    (by omega),h₁,n,hn⟩

theorem Mixer.goRight (m : Mixer M W mix u) (hx : Node M a xs p)
    (hv : M.valid (xs++ys)) (hw : 3*(xs++ys).length ≤ W) (hi' : xs.length ≤ i)
    (hi'' : i≤(xs++ys).length)
    (ih : Cuts M W self self (.pair q (.nat (i-xs.length)))
      (ys.take (i-xs.length)) (ys.drop (i-xs.length)) t) :
    Cuts M W self (Measured.goRight mix) (.pair (box M (a+b) (xs++ys) (.pair p q)) (.nat i))
      ((xs++ys).take i) ((xs++ys).drop i) (t+joinCost W u+90) := by
  obtain ⟨l,r,he,h₁,h₂⟩ := ih
  have hv' := Schema.take hv i
  rw [List.take_append,List.take_of_length_le hi',List.drop_append,
    List.drop_eq_nil_of_le hi',List.nil_append]
  rw [List.take_append,List.take_of_length_le hi'] at hv'
  have hw' : 3*(xs++ys.take (i-xs.length)).length ≤ W := by
    simp only [List.length_append,List.length_take] at hw ⊢; omega
  obtain ⟨n,z,hz,hn⟩ := m.concat (self := self) ⟨_,hx⟩ h₁ hv' hw'
  have h : Runs W self lo (.pair (box M (a+b) (xs++ys) (.pair p q)) (.nat i)) _ 1 := .left
  have hr : Runs W self hi (.pair (box M (a+b) (xs++ys) (.pair p q)) (.nat i)) _ 1 := .right
  have sub := hr.diff (hx.size h.getR.getL) hi' (by omega)
  have run := h.getR.getL.pair ((h.getR.getR.pair sub).call he)
  have h' : Runs W self hi (.pair p (.pair l r)) _ 1 := .right
  exact ⟨_,_,(run.seq (((Runs.left.pair h'.getL).seq hz).pair h'.getR)).weaken
    (by omega),⟨n,hn⟩,h₂⟩

end DynamicLIS.Measured
