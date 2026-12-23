module

public import Diameter.Machine.Model

@[expose] public section

/-!
# An evaluator for the formal machine

Fuel bounds the call depth. The second output counts the instructions
actually executed, including environment traversal and arm selection.
The overhead of using a host interpreter is separate from this count.
-/

namespace Diameter.Machine

def evaluate : Nat → Code → Word → Option (Word × Nat)
  | 0, _, _ => none
  | f+1, p, s =>
    match p with
    | .env => some (s,1)
    | .slot i => some (s.atPos i,i+1)
    | .lit x => some (.int x,1)
    | .op o l r => do
      let (x,a) ← evaluate f l s
      let (y,b) ← evaluate f r s
      return (o.act x y,a+b+1)
    | .branch t l r => do
      let (z,a) ← evaluate f t s
      let (y,b) ← evaluate f (if z.num = 0 then r else l) s
      return (y,a+b+1)
    | .bind l r => do
      let (x,a) ← evaluate f l s
      let (y,b) ← evaluate f r (.pair x s)
      return (y,a+b+1)
    | .enter l r => do
      let (x,a) ← evaluate f l s
      let (y,b) ← evaluate f r x
      return (y,a+b+1)
    | .close body => some (.proc body s,1)
    | .apply l r => do
      let (.proc body e,a) ← evaluate f l s | none
      let (x,b) ← evaluate f r s
      let (y,c) ← evaluate f body (.pair x (.pair (.proc body e) e))
      return (y,a+b+c+1)
    | .cases k key arms => do
      let (z,a) ← evaluate f key s
      let (i,payload) := k.opening z
      let body ← arms[i]?
      let (y,b) ← evaluate f body (.pair payload s)
      return (y,a+b+arms.length+1)

variable {p : Code} {s x y : Word} {t u f : Nat}

theorem Runs.completes (h : Runs p s y t) (fit : t ≤ f) :
    ∃ a, evaluate f p s = some (y,a) ∧ a ≤ t := by
  induction h generalizing f with
  | env | slot | lit | close =>
    cases f
    · omega
    exact ⟨_,rfl,Nat.le_refl _⟩
  | op _ _ l r | bind _ _ l r | enter _ _ l r =>
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨a,i,p⟩ := l (f:=f) (by omega)
      obtain ⟨b,j,q⟩ := r (f:=f) (by omega)
      exact ⟨a+b+1,by simp [evaluate,i,j],by omega⟩
  | yes _ z _ l r | no _ z _ l r | cases _ z _ l r =>
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨a,i,p⟩ := l (f:=f) (by omega)
      obtain ⟨b,j,q⟩ := r (f:=f) (by omega)
      simp [evaluate,i,j,z]
      omega
  | apply _ _ _ l r g =>
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨a,i,p⟩ := l (f:=f) (by omega)
      obtain ⟨b,j,q⟩ := r (f:=f) (by omega)
      obtain ⟨c,k,w⟩ := g (f:=f) (by omega)
      exact ⟨a+b+c+1,by simp [evaluate,i,j,k],by omega⟩
  | more _ _ ih =>
    obtain ⟨a,i,p⟩ := ih (f:=f) (by omega)
    exact ⟨a,i,by omega⟩

theorem Runs.deterministic (l : Runs p s x t) (r : Runs p s y u) : x = y := by
  obtain ⟨_,p,_⟩ := l.completes (Nat.le_max_left t u)
  obtain ⟨_,q,_⟩ := r.completes (Nat.le_max_right t u)
  exact (Prod.mk.inj (Option.some.inj (p.symm.trans q))).1

theorem certified (h : evaluate f p s = some (y,t)) : Runs p s y t := by
  induction f generalizing p s y t with
  | zero => contradiction
  | succ f ih =>
    cases p with
    | env | slot | lit | close =>
      simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      constructor!
    | op o p q | enter p q | bind p q =>
      simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq] at h
      rcases h with ⟨⟨x,a⟩,l,⟨z,b⟩,r,rfl,rfl⟩
      constructor! <;> first | exact ih l | exact ih r
    | branch p q r =>
      simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq] at h
      rcases h with ⟨⟨x,a⟩,l,⟨z,b⟩,r,rfl,rfl⟩
      split at r
      · exact .no (ih l) (by assumption) (ih r)
      exact .yes (ih l) (by assumption) (ih r)
    | apply p q =>
      simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨x,a⟩,l,h⟩
      cases x <;> try contradiction
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨⟨x,b⟩,r,⟨z,c⟩,g,rfl,rfl⟩
      exact .apply (ih l) (ih r) (ih g)
    | cases k p arms =>
      simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq] at h
      rcases h with ⟨⟨x,a⟩,l,u,g,⟨z,b⟩,r,rfl,rfl⟩
      exact .cases (ih l) g (ih r)

end Diameter.Machine
