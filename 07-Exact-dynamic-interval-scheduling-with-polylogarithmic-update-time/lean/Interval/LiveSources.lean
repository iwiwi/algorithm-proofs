module

public import Interval.LiveFuse

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope Retention
variable {τ : Domain}


structure Input (τ : Domain) where
  old : Table τ
  base : Rope τ

def Input.size (s : Input τ) := cells s.old + runs s.base
def Input.ht (s : Input τ) := Live.ht s.old + s.base.height

structure Source (X : Times τ) (p : Pool) (f : Fresh) (F M : Picture)
    (a b : Nat) (s : Input τ) : Prop where
  full : Page X F a b s.old.full
  mask : Page X M a b s.old.mask
  flat : Flat F M a b
  base : Page X (explicitMap (baseOf f p)) a b s.base

structure Piece (τ : Domain) where
  part : Input τ
  steps : Nat

def trim (clip : Point τ → Rope τ → Made τ) (k : Point τ) (s : Input τ) : Piece τ :=
  let u := clip k s.old.full
  let v := clip k s.old.mask
  let g := clip k s.base
  ⟨⟨⟨v.tree,u.tree⟩,g.tree⟩,1+u.steps+v.steps+g.steps⟩

def frontPart := @trim τ Rope.before
def backPart := @trim τ Rope.after

variable {X : Times τ} {a b n : Nat} {p : Pool} {f : Fresh} {A : List Nat}
  {F M : Picture} {s : Input τ} {k : Point τ} {act : Action τ}

theorem Source.left (h : Source X p f F M a b s) (key : k.Low X)
    (ak : a < k.val X) (kb : k.val X < b) :
    Source X p f F M a (k.val X) (frontPart k s).part ∧
    (frontPart k s).steps ≤ 4*(1+s.ht) := by
  refine ⟨⟨h.full.left key ak kb,h.mask.left key ak kb,
    h.flat.restrict (Nat.le_refl _) (Nat.le_of_lt kb),h.base.left key ak kb⟩,?_⟩
  obtain ⟨_,h₁,t₁⟩ := before_ok key h.full.valid ak kb
  obtain ⟨_,h₂,t₂⟩ := before_ok key h.mask.valid ak kb
  obtain ⟨_,h₃,t₃⟩ := before_ok key h.base.valid ak kb
  simp only [frontPart,trim,Input.ht,ht]
  omega

theorem Source.right (h : Source X p f F M a b s) (key : k.Low X)
    (ak : a < k.val X) (kb : k.val X < b) :
    Source X p f F M (k.val X) b (backPart k s).part ∧
    (backPart k s).steps ≤ 4*(1+s.ht) := by
  refine ⟨⟨h.full.right key ak kb,h.mask.right key ak kb,
    h.flat.restrict (Nat.le_of_lt ak) (Nat.le_refl _),h.base.right key ak kb⟩,?_⟩
  obtain ⟨_,h₁,t₁⟩ := after_ok key h.full.valid ak kb
  obtain ⟨_,h₂,t₂⟩ := after_ok key h.mask.valid ak kb
  obtain ⟨_,h₃,t₃⟩ := after_ok key h.base.valid ak kb
  simp only [backPart,trim,Input.ht,ht]
  omega

theorem split_size (s : Input τ) (k : Point τ) :
    (frontPart k s).part.size + (backPart k s).part.size ≤ s.size+3 := by
  have := trim_size k s.old.mask
  have := trim_size k s.old.full
  have := trim_size k s.base
  simp only [frontPart,backPart,trim,Input.size,cells]
  omega

def takePage (s : Input τ) : Action τ → Table τ
  | .keep => s.old
  | .clear => inheritBase s.base
  | .paint v => Direct.paint v

theorem take_size (s : Input τ) (cmd : Action τ) : cells (takePage s cmd) ≤ s.size := by
  have := runs_pos s.old.mask
  have := runs_pos s.old.full
  have := runs_pos s.base
  cases cmd <;> simp only [Input.size,takePage,cells,inheritBase,Direct.paint,runs] <;> omega

theorem Source.finish (h : Source X p f F M a b s) (ord : Sorted p) (ab : a < b)
    (permit : Permit X p f A F M a (b-1) act) :
    Sheet X p f A a b (takePage s act) := by
  cases act with
  | clear =>
    have lab : Labels p f A a b (fun _ => none) :=
      ⟨fun x ax xb => permit x ax (by omega),fun _ _ _ _ => rfl⟩
    refine ⟨h.base.congr ?_,⟨_,.run ab trivial (fun _ _ _ => rfl),lab⟩⟩
    intro x ax xb
    exact inherit_packed ord (lab.ok x ax xb)
  | paint z =>
    obtain ⟨safe,ok⟩ := permit
    have lab : Labels p f A a b (fun _ => some (z.val X)) :=
      ⟨fun x ax xb => ok x ax (by omega),fun _ _ _ _ => rfl⟩
    exact ⟨.run ab safe (fun x ax xb => (marked_iff.mp (lab.ok x ax xb)).1.symm),
      _,.run ab safe (fun _ _ _ => rfl),lab⟩
  | keep =>
    have eq (x) (ax : a ≤ x) (xb : x < b) := (permit x ax (by omega)).1
    refine ⟨h.full.congr eq,_,h.mask,fun x ax xb => (permit x ax (by omega)).2,?_⟩
    intro x ax xb same
    exact h.flat _ ax xb (by rw [eq _ ax (by omega),eq _ (by omega) xb,same])

end Interval.Live
