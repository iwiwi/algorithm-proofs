module
public import Reach.FlatWords

@[expose] public section

/-! Single-instruction rules for low registers, bulk moves and non-modular arithmetic within the checked range. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def Spent (w s : Nat) (f : Block) (M N : Mem) (t : Nat) :=
  ∃ k, Exec w s f M k N ∧ k ≤ t

theorem Exec.spent (h : Exec w s f M t N) : Spent w s f M N t := ⟨_,h,Nat.le_refl _⟩

theorem Spent.bump (v : Spent w s f M N t) (h : t ≤ u) : Spent w s f M N u :=
  ⟨_,v.choose_spec.1,Nat.le_trans v.choose_spec.2 h⟩

theorem Spent.join (v : Spent w s f M N t) (h : Spent w s g N Q u) :
    Spent w s (f ;; g) M Q (t+u) :=
  ⟨_,.seq v.choose_spec.1 h.choose_spec.1,Nat.add_le_add v.choose_spec.2 h.choose_spec.2⟩

theorem Spent.safe (v : Spent w s f M N t) (h : Safe w M) : Safe w N := v.choose_spec.1.safe h

theorem Spent.compile (v : Spent w s f M N t) :
    ∃ k, Run f.code w s 0 M k N ∧ k ≤ t+1 := by
  obtain ⟨k,e,l⟩ := v
  exact ⟨_,e.compile,by omega⟩

theorem Spent.yes (v : Spent w s f M N t) (k : i<s) (l : j<s) (p : M i ≤ M j) (g : Block) :
    Spent w s (.cond i j f g) M N (t+2) :=
  ⟨_,.yes k l p v.choose_spec.1,Nat.add_le_add_right v.choose_spec.2 _⟩

theorem Spent.no (v : Spent w s g M N t) (k : i<s) (l : j<s) (p : ¬M i ≤ M j) (f : Block) :
    Spent w s (.cond i j f g) M N (t+1) :=
  ⟨_,.no k l p v.choose_spec.1,Nat.add_le_add_right v.choose_spec.2 _⟩

theorem Spent.stop (v : Spent w s f M N t) (k : i<s) (l : j<s) (p : N i ≤ N j) :
    Spent w s (.loop i j f) M N (t+1) :=
  ⟨_,.stop v.choose_spec.1 k l p,Nat.add_le_add_right v.choose_spec.2 _⟩

theorem Spent.again (v : Spent w s f M N t) (k : i<s) (l : j<s) (p : ¬N i ≤ N j)
    (r : Spent w s (.loop i j f) N Q u) : Spent w s (.loop i j f) M Q (t+1+u) :=
  ⟨_,.again v.choose_spec.1 k l p r.choose_spec.1,
    Nat.add_le_add (Nat.add_le_add_right v.choose_spec.2 _) r.choose_spec.2⟩

theorem word_lit (w : Nat) (M : Mem) (i x : Nat) (l : i<s) (h : x < 2^w) :
    Exec w s (.lit i x) M 1 (put M i x) := by
  have e := Exec.lit (M:=M) (w:=w) (x:=x) l
  rwa [Nat.mod_eq_of_lt h] at e

theorem op_at (w : Nat) (M : Mem) (op : BOp) (a b c x : Nat) (i : a<s)
    (j : b<s) (k : c<s) (p : op = .minus → M c ≤ M b)
    (e : binary op (M b) (M c) = x) (h : x < 2^w) :
    Exec w s (.calc op a b c) M 1 (put M a x) := by
  subst x
  have t := Exec.calc (M:=M) (w:=w) (op:=op) i j k
  rwa [exact_binary p h] at t

theorem save_at (w : Nat) (M : Mem) (i j p x : Nat) (l : i<s) (r : j<s)
    (z : p < s) (v : M i = p) (u : M j = x) :
    Exec w s (.save i j) M 1 (put M p x) := by
  subst p x; exact .save l r z

theorem load_at (w : Nat) (M : Mem) (i j p x : Nat) (l : i<s) (r : j<s)
    (z : p < s) (v : M j = p) (u : M p = x) :
    Exec w s (.load i j) M 1 (put M i x) := by
  subst p x; exact .load l r z

theorem Spent.ofAct (v : Act w s lo a f M N t) : Spent w s f M N t := v.budget

end Reach.Word
