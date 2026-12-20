module

public import Coord.Script

/-! # Dispatch at two high promises -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

namespace Script
open Supply Moves

variable {R S : Nat}

theorem singles (v : Fin R) (a b : Stamp) (i j : Fin R) :
    Script v (.due false (.one a i)) (.due false (.one b j)) := by
  refine ⟨.done,.due false (.C i j),.null,.null,some (i,j),
    ⟨.inr ⟨.inl rfl,.inr ⟨rfl,.inl rfl⟩⟩,rfl,rfl⟩,?_,?_,?_⟩
  · simp [fuel,Tag.fuel]
  · intro w; simp only [stub,Tag.stub,incident]; omega
  · intro f o; by_cases he : f i = f j
    · simp only [color,Tag.color,he,↓reduceIte,base,gap,bne_self_eq_false]
      exact together (Supply.fair (f j) _) _ _ o a b
    · simp only [color,Tag.color,he,gap,↓reduceIte,show (f i != f j)=true from bne_iff_ne.mpr he]
      exact cut_one (stock v) (Supply.fair (f i) _) (Supply.fair (f j) _) _ o a b

theorem promote (v : Fin R) (a : Stamp) (i : Fin R) :
    Script v (.due false .A) (.due false (.one a i)) := by
  refine ⟨.done,.due false .W,.null,.null,none,
    ⟨.inr ⟨.inl rfl,.inr ⟨rfl,.inl rfl⟩⟩,rfl,rfl⟩,?_,?_,?_⟩
  · simp [fuel,Tag.fuel]
  · intro w; simp [stub,Tag.stub,incident]
  · exact fun f o => A_one (stock v) (Supply.fair (f i) _) o _ a

theorem joinC (v i j a b : Fin R) :
    Script v (.due false (.C i j)) (.due false (.C a b)) := by
  refine ⟨.done,.due false (.K i j a b),.null,.null,none,
    ⟨.inr ⟨.inl rfl,.inr ⟨rfl,.inl rfl⟩⟩,rfl,rfl⟩,?_,?_,?_⟩
  · simp [fuel,Tag.fuel]
  · intro w; simp [stub,Tag.stub,incident]
  · intro f o
    have h1 : (Job.C (base f i)).Fair (scope R v.val) := Supply.fair _ _
    have h2 : (Job.C (base f a)).Fair (scope R v.val) := Supply.fair _ _
    have h3 : (Job.marked false).Fair (scope R v.val) := trivial
    intro ql qu qd qf
    by_cases hi : f i=f j <;> by_cases ha : f a=f b <;>
      simp only [color,Tag.color,hi,ha,and_true,and_false,↓reduceIte,base] at *
    · exact cc (stock v) (Supply.fair (f j) _) (Supply.fair (f b) _) o _
    · exact Move.exchange (marked_C (stock v) h1 _ o)
    · exact marked_C (stock v) h2 _ o
    · exact marked_C (stock v) h3 _ o

def SimpleEnd (v : Fin R) (j k : Tag R) : Prop :=
  ∀ f : Paint R, ∀ o : Bool,
    Move (scope R v.val) o (mint (store v) (base f v) false)
      (.due false (j.color f)) (.due false (k.color f)) .done .done .null .null

theorem simple_end {v : Fin R} {j k : Tag R} (h : SimpleEnd v j k) :
    Script v (.due false j) (.due false k) := by
  refine ⟨.done,.done,.null,.null,none,⟨.inr ⟨.inl rfl,.inl rfl⟩,rfl,rfl⟩,?_,?_,h⟩
  · have := pos j; simp only [fuel]; omega
  · intro w; simp [stub,incident]

inductive Species where
  | A | W | one | C | K
  deriving DecidableEq

def kind : Tag R → Species
  | .A => .A
  | .W => .W
  | .one _ _ => .one
  | .C _ _ => .C
  | .K _ _ _ _ => .K

def job : Job S → Species
  | .A => .A
  | .W => .W
  | .one _ _ => .one
  | .C _ => .C
  | .K => .K
  | .marked k => if k then .K else .C

theorem job_eq (j : Tag R) (f : Paint R) : job (j.color f) = kind j := by
  cases j <;> simp only [Tag.color,kind] <;> first | rfl | split <;> rfl

def separate : Species → Species → Bool
  | .A, .one | .one, .A | .one, .one | .C, .C => false
  | _, _ => true

theorem normal_end {c : Scope S} {m : Stock S} {j k : Job S}
    (hm : m.Ready c) (h1 : j.Fair c) (h2 : k.Fair c)
    (hj : j.normal=true) (hk : k.normal=true) (hs : separate (job j) (job k) = true)
    (v : Fin S) (o : Bool) :
    Move c o (mint m v false) (.due false j) (.due false k) .done .done .null .null := by
  cases j <;> cases k <;> try contradiction
  case A.A => exact Moves.duo hm h1 h2 hj hk o v .AA rfl rfl
  case A.W => exact Move.exchange (Moves.duo hm h2 h1 hk hj o v .WA rfl rfl)
  case A.K => exact Moves.duo hm h1 h2 hj hk o v .AK rfl rfl
  case A.C => exact Moves.duo hm h1 h2 hj hk o v .AC rfl rfl
  case W.A => exact Moves.duo hm h1 h2 hj hk o v .WA rfl rfl
  case W.W => exact Moves.duo hm h1 h2 hj hk o v .WW rfl rfl
  case W.K => exact Moves.duo hm h1 h2 hj hk o v .WK rfl rfl
  case W.one a i => exact Moves.W_one hm h2 o v a
  case W.C i => exact Moves.W_C hm h2 o v
  case K.A => exact Move.exchange (Moves.duo hm h2 h1 hk hj o v .AK rfl rfl)
  case K.W => exact Move.exchange (Moves.duo hm h2 h1 hk hj o v .WK rfl rfl)
  case K.K => exact Moves.kk hm o v
  case K.one a i =>
    exact different hm h1 h2 o v .K (.one a i) (by cases a <;> decide +kernel)
  case K.C i => exact different hm h1 h2 o v .K (.C i) (by decide +kernel)
  case one.W a i => exact Move.exchange (Moves.W_one hm h1 o v a)
  case one.K a i =>
    exact Move.exchange (different hm h2 h1 o v .K (.one a i) (by cases a <;> decide +kernel))
  case one.C a i j =>
    exact Move.exchange (different hm h2 h1 o v (.C j) (.one a i) (by cases a <;> decide +kernel))
  case C.A => exact Move.exchange (Moves.duo hm h2 h1 hk hj o v .AC rfl rfl)
  case C.W i => exact Move.exchange (Moves.W_C hm h1 o v)
  case C.K i => exact Move.exchange (different hm h2 h1 o v .K (.C i) (by decide +kernel))
  case C.one i a x =>
    exact different hm h1 h2 o v (.C i) (.one a x) (by cases a <;> decide +kernel)

theorem generic_end (v : Fin R) (j k : Tag R) (h : separate (kind j) (kind k) = true) :
    Script v (.due false j) (.due false k) := by
  apply simple_end
  intro f o
  have h1 := j.fair f v.val; have h2 := k.fair f v.val
  intro ql qu qd qf
  rcases marked_or (j.color f) with hj|⟨b,hb⟩
  · rcases marked_or (k.color f) with hk|⟨d,hd⟩
    · exact normal_end (stock v) h1 h2 hj hk (by rw [job_eq,job_eq]; exact h) _ o
    · rw [hd]; exact Move.exchange (marked_due (stock v) h1 _ o d false)
  · rw [hb]; exact marked_due (stock v) h2 _ o b false

theorem both (v : Fin R) (j k : Tag R) : Script v (.due false j) (.due false k) := by
  by_cases he : separate (kind j) (kind k) = true
  · exact generic_end v j k he
  cases j <;> cases k <;> try contradiction
  · exact promote _ _ _
  · exact (promote _ _ _).swap
  · exact singles _ _ _ _ _
  · exact joinC _ _ _ _ _

end Script
end Coordinated
