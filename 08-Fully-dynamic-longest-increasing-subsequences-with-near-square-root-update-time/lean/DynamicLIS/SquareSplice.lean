module

public import DynamicLIS.SquareCuts

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square
open Machine Measured

variable {K : Type} {x y z v p q e u l r a b : Value K}
  {i j k m n W t d h H : Nat} {self f g c cmp : Code}
  {xs ys zs ws vs : List K} {A B C : K}

variable [LT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [DecidableLT K] [DecidableLE K]

def revise (stop fill : Code) :=
  Code.thenDo (.pair (.pair lo (.pair ltCount stop)) fill) (Measured.splice hi .zero)
def item := Code.thenDo hi (Flat.wrap .copy)
def add := revise leCount item
def ex := revise leCount empty
def top := revise (.sum ltCount .one) item

def changeCost (W : Nat) := 2*rankCost W+spliceCost W 1 0+44

theorem revise_ok (hx : MapRep W xs x) (hs : Sorted xs) (hw : 3≤W)
    (ha : Runs W self f (.pair x (.key A)) (.nat i) (rankCost W+7))
    (hb : Runs W self g (.pair x (.key A)) y 16)
    (hy : Flat.Root (mapTable K) ys y) (hi' : rank xs (.lt A)≤i)
    (he : zs=edited xs (rank xs (.lt A)) i ys) (hw' : 3*zs.length≤W) :
    ∃ z,Runs W self (revise f g) (.pair x (.key A)) z (changeCost W) ∧ MapRep W zs z := by
  subst zs
  have eng := engine (K:=K) hw
  obtain ⟨z,hz,hn⟩ := eng.mixer.splice (self:=self) (Flat.cutter _ _) hx.root hy trivial hx.fits
    hi' trivial hw'
  have ix := rank_lt (self:=self) hx hs hw A
  exact ⟨_,(((Runs.left.pair (ix.pair ha)).pair hb).seq hz).weaken (by unfold changeCost;omega),hn,hw'⟩

theorem add_ok (hx : MapRep W xs x) (hs : Sorted xs) (A : K)
    (hw : 3*(xs.length+1)≤W) :
    ∃ z,Runs W self add (.pair x (.key A)) z (changeCost W) ∧ MapRep W (put xs A) z := by
  have h : 3≤W := by omega
  have hl := (rank_le (self:=self) hx hs h A).weaken (Nat.le_add_right _ 7)
  have v' := (engine (K:=K) h).wrap (self:=self) A
  refine revise_ok hx hs h hl (Runs.right.seq v') ⟨_,Flat.unit_node⟩ (rank_lt_le _ _) ?_
    (by have := put_bound xs A;omega)
  rw [edited,(cut_eq hs _).1,(cut_eq hs _).2,List.append_assoc,List.singleton_append]
  rfl

theorem ex_ok (hx : MapRep W xs x) (hs : Sorted xs) (A : K) (hw : 3≤W) :
    ∃ z,Runs W self ex (.pair x (.key A)) z (changeCost W) ∧ MapRep W (removeKey xs A) z := by
  have hl := (rank_le (self:=self) hx hs hw A).weaken (Nat.le_add_right _ 7)
  refine revise_ok hx hs hw hl (empty_ok.weaken (by omega)) ⟨_,Flat.vacant_node⟩
    (rank_lt_le _ _) ?_ ?_
  · rw [edited,(cut_eq hs _).1,(cut_eq hs _).2,List.append_nil]
    rfl
  · have := hx.fits
    have bound := put_bound xs A
    simp only [put,removeKey,List.length_append,List.length_cons] at bound ⊢
    omega

theorem top_ok (hx : MapRep W xs x) (hs : Sorted xs) (A : K) (hw : 3*(xs.length+1)≤W) :
    ∃ z,Runs W self top (.pair x (.key A)) z (changeCost W) ∧ MapRep W (push xs A) z := by
  have h : 3≤W := by omega
  have hi' := rank_le_length xs (.lt A)
  have hl := (rank_lt (self:=self) hx hs h A).sum (Runs.one (by omega)) (by omega)
  have v' := (engine (K:=K) h).wrap (self:=self) A
  refine revise_ok hx hs h hl (Runs.right.seq v') ⟨_,Flat.unit_node⟩ (Nat.le_succ _) ?_ ?_
  · rw [edited,push_eq hs,List.append_assoc,List.singleton_append]
  · rw [push_eq hs,List.length_append,List.length_take,List.length_cons,List.length_drop];omega

end DynamicLIS.Square
