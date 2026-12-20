module

public import DynamicLIS.FlatTable

@[expose] public section

set_option autoImplicit false
namespace DynamicLIS.Flat
open Machine Measured
variable {K T : Type} {xs ys : List T} {a b : T} {x y p q : Value K}
  {i j k n t u W : Nat} {self f g : Code}

variable {A : Table K T} [LT K] [DecidableLT K] {mix score : Code}

def put (mix score : Code) :=
  Code.thenDo (.pair (.pair lo.getL (.pair lo.getR lo.getR))
    (.thenDo hi (wrap score))) (Measured.splice mix .zero)

def erase (mix : Code) :=
  Code.thenDo (.pair (.pair lo (.pair hi (.sum hi .one))) empty)
    (Measured.splice mix .zero)

def replace (mix score : Code) :=
  Code.thenDo (.pair (.pair lo.getL (.pair lo.getR (.sum lo.getR .one)))
    (.thenDo hi (wrap score))) (Measured.splice mix .zero)

def editCost (W t : Nat) := spliceCost W t 0+t+64

theorem Engine.put (h : Engine A W mix score t) (hx : Ready A W xs x) (i : Nat) (a : T)
    (hw : 3*(xs.length+1)≤W) :
    ∃ y, Runs W self (Flat.put mix score) (.pair (.pair x (.nat i)) (A.enc a))
      y (editCost W t) ∧ Ready A W (xs.take i ++ a :: xs.drop i) y := by
  have hm : 3*(edited xs i i [a]).length≤W := by
    simp only [edited,List.length_append,List.length_take,List.length_drop,List.length_cons,
      List.length_nil];omega
  obtain ⟨z,hz,hn⟩ := h.mixer.splice (self:=self) (cutter A W) hx.root
    ⟨_,unit_node⟩ trivial hx.fits (Nat.le_refl i) trivial hm
  have f : Runs W self lo (.pair (.pair x (.nat i)) (A.enc a)) _ 1 := .left
  have g := ((f.getL.pair (f.getR.pair f.getR)).pair (Runs.right.seq (h.wrap a))).seq hz
  simp only [edited,List.append_assoc,List.singleton_append] at hn hm
  exact ⟨_,g.weaken (by unfold editCost; omega),hn,hm⟩

theorem Engine.erase (h : Engine A W mix score t) (hx : Ready A W xs x)
    (hi' : i<xs.length) :
    ∃ y, Runs W self (Flat.erase mix) (.pair x (.nat i)) y (editCost W t) ∧
      Ready A W (xs.take i ++ xs.drop (i+1)) y := by
  have hw := hx.fits
  have hm : 3*(edited xs i (i+1) []).length≤W := by
    simp only [edited,List.length_append,List.length_take,List.length_drop,List.length_nil]
    omega
  obtain ⟨z,hz,hn⟩ := h.mixer.splice (self:=self) (cutter A W) hx.root
    ⟨_,vacant_node⟩ trivial hw (i:=i) (j:=i+1) (by omega) trivial hm
  have f : Runs W self hi (.pair x (.nat i)) _ 1 := .right
  have g := ((Runs.left.pair (f.pair (f.sum (Runs.one (by omega)) (by omega)))).pair
    empty_ok).seq hz
  simp only [edited,List.append_nil] at hn hm
  exact ⟨_,g.weaken (by unfold editCost; omega),hn,hm⟩

theorem Engine.replace (h : Engine A W mix score t) (hx : Ready A W xs x)
    (hi' : i<xs.length) (a : T) :
    ∃ y, Runs W self (Flat.replace mix score) (.pair (.pair x (.nat i)) (A.enc a))
      y (editCost W t) ∧ Ready A W (xs.set i a) y := by
  have hw := hx.fits
  have hm : 3*(edited xs i (i+1) [a]).length≤W := by simpa [edited_one hi']
  obtain ⟨z,hz,hn⟩ := h.mixer.splice (self:=self) (cutter A W) hx.root
    ⟨_,unit_node⟩ trivial hw (i:=i) (j:=i+1) (by omega) trivial hm
  have f : Runs W self lo (.pair (.pair x (.nat i)) (A.enc a)) _ 1 := .left
  have g := ((f.getL.pair (f.getR.pair (f.getR.sum (Runs.one (by omega))
    (by omega)))).pair (Runs.right.seq (h.wrap a))).seq hz
  rw [edited_one hi'] at hn hm
  exact ⟨_,g.weaken (by unfold editCost; omega),hn,hm⟩

def plain (enc : T→Value K) : Table K T := ⟨enc,fun _ => .nat 0,rfl⟩

theorem plain_engine (hw : 3≤W) (enc : T→Value K) :
    Engine (plain enc) W .zero .zero 1 :=
  ⟨⟨hw,fun _ _ _ _ => Runs.zero⟩,Runs.zero⟩

end DynamicLIS.Flat
