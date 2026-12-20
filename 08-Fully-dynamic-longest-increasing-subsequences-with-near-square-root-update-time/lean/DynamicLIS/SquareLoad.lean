module

public import DynamicLIS.SquareScale

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {R S T U : Region K} {D E : Store K}

variable [LT K] [DecidableLT K] {s s' s'' : Phase K} {mode : Mode K}

variable [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [DecidableLE K]

theorem load_keys (hx : xs.length≤W) (hr : Rep W R (letters ys)) (hb : b≤W) :
    ∃ T,Journey W (.load b xs R) xs.length (.load b [] T) ∧
      Rep W T (letters (xs.reverse++ys)) ∧ T.heap.used=R.heap.used+xs.length := by
  induction xs generalizing ys R with
  | nil => exact ⟨R,Journey.zero _,hr,rfl⟩
  | cons A xs ih =>
    rw [List.length_cons] at hx
    obtain ⟨T,hj,ht,hu⟩ := ih (by omega) (hr.prepend A)
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    change T.heap.used=R.heap.used+1+xs.length at hu
    exact ⟨T,Journey.enter rfl ⟨hb,hx,hr.safe⟩ hj,ht,by omega⟩

theorem Scale.initialize (hs : Scale n b) (hw : ws.length≤n) :
    ∃ D t,t≤preparation b ∧ Journey (limit b) (.choose n 1 ws) t (finalize D) ∧ Real b ws D := by
  have h := Nat.le_trans hw hs.covers
  have hl := (limits b).1
  have hb : b≤limit b := by have := (limits b).2.1;omega
  have start := hs.select hw
  obtain ⟨T,hj,ht,hu⟩ := load_keys (xs:=ws) (ys:=[]) (by omega) Rep.fresh hb
  rw [List.append_nil] at ht
  change T.heap.used=0+ws.length at hu
  have ha : Journey (limit b) (.load b [] T) 1 (.run .boot ((T.cons (.num b)).launch bootstrap)) :=
    Journey.one rfl ⟨hb,Nat.zero_le _,ht.safe⟩
  obtain ⟨x,hx,hc⟩ := start_ok (self:=.zero) hs.pos h
  obtain ⟨R,u,htime,hcall,hrep,halloc⟩ :=
    (ht.code hb).execute (mode:=.boot) trivial program_ok.2.1 hx
  change R.heap.used≤T.heap.used+1+u at halloc
  have he := ((start.comp hj).comp ha).comp hcall
  refine ⟨⟨R,.fresh⟩,_,?_,he,0,_,_,hc,hrep,Rep.fresh,?_⟩
  · unfold preparation;omega
  constructor
  · change R.heap.used≤generation b+0*allowance b
    unfold generation preparation
    omega
  · exact Nat.zero_le _

end DynamicLIS.Square.Dual
