module
public import Reach.WordBlock

@[expose] public section

/-! Lowering to one finite list of machine instructions, including branch and loop costs. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}

theorem Exec.resume (e : Exec w s f M t N) (l : Located p i (f.assemble i))
    (r : Run p w s (i+f.count) N u Q) : Run p w s i M (t+u) Q := by
  induction e generalizing i u with
  | skip => simpa [Block.count] using r
  | lit a =>
    rw [Nat.add_comm]; exact .const l.here a r
  | load a b c =>
    rw [Nat.add_comm]; exact .read l.here a b c r
  | save a b c =>
    rw [Nat.add_comm]; exact .write l.here a b c r
  | «calc» a b c =>
    rw [Nat.add_comm]; exact .calc l.here a b c r
  | seq h g ih ig =>
    rw [Block.assemble] at l
    rw [Block.count,←Nat.add_assoc] at r
    rw [Nat.add_assoc]
    exact ih l.left (ig l.after r)
  | @yes M t N a b f g x y h _ ih =>
    rw [Block.assemble] at l
    have j := l.tail.after.here
    rw [Block.count] at r
    have s' : Run p w s (i+1+f.count+1+g.count) N u Q := by
      rwa [show i+1+f.count+1+g.count = i+(1+f.count+1+g.count) by omega]
    have k : Run p w s (i+1+f.count) N (u+1) Q :=
      .test j x x (by simpa using s')
    have z := ih l.tail.left k
    rw [show t+2+u=t+(u+1)+1 by omega]
    exact .test l.here x y (by rwa [ite_eq_left h])
  | @no M t N a b f g x y h _ ih =>
    rw [Block.assemble] at l
    rw [Block.count] at r
    have s' : Run p w s (i+1+f.count+1+g.count) N u Q := by
      rwa [show i+1+f.count+1+g.count = i+(1+f.count+1+g.count) by omega]
    have z := ih l.tail.after.tail s'
    rw [show t+1+u=t+u+1 by omega]
    exact .test l.here x y (by rwa [ite_eq_right h])
  | @stop M t N a b f _ x y h ih =>
    rw [Block.assemble] at l
    rw [Block.count,←Nat.add_assoc] at r
    have z : Run p w s (i+f.count) N (u+1) Q := .test l.after.here x y (by rwa [ite_eq_left h])
    rw [show t+1+u=t+(u+1) by omega]
    exact ih l.left z
  | @again M t N u' Q' a b f _ x y h _ ih ig =>
    have z := ig l r
    rw [Block.assemble] at l
    have k : Run p w s (i+f.count) N (u'+u+1) Q := .test l.after.here x y (by rwa [ite_eq_right h])
    rw [show t+1+u'+u=t+(u'+u+1) by omega]
    exact ih l.left k

theorem Exec.compile (e : Exec w s f M t N) : Run f.code w s 0 M (t+1) N := by
  have l : Located f.code 0 (f.assemble 0) := ⟨[],[.halt],rfl,rfl⟩
  have r : Located f.code (0+f.count) [.halt] :=
    ⟨f.assemble 0,[],by simp [Block.length],by simp [Block.code]⟩
  exact e.resume l (.done r.here)

end Reach.Word
