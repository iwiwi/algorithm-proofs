module
public import Reach.Split

@[expose] public section

/-! Same-hole extraction on summaries whose internal nodes need not
correspond to physical vertices. No gap property at internal nodes is used. -/
namespace Reach.Prune
open Gap

def offset (n p i : Nat) := if p ≤ i then i-p else n+i-p

variable {V W : Type} {H : Rel W} {G : Rel V}
    {n a b c p : Nat} {x : W} {pos : Nat → W} {P Q : Row}

/-- Cutting the cyclic order at p puts a missed p outside the linear
span. One of the four linearizations starts at a reached position. -/
theorem cut_alt (pn : p < n) (an : a < n) (bn : b < n) (cn : c < n)
    (ne : p ≠ a) (ac : p ≠ c) (ab : offset n p a ≤ offset n p b)
    (bc : offset n p b ≤ offset n p c) (f : a ≠ b) (g : b ≠ c) :
    Alt a b c p ∨ Alt a p c b ∨ Alt c b a p ∨ Alt c p a b := by
  by_cases pa : p ≤ a
  · by_cases pc : p ≤ c
    · right; left; right
      by_cases pb : p ≤ b <;> simp only [offset, pa, pb, pc, ite_true, ite_false] at ab bc <;> omega
    · right; right
      by_cases pb : p ≤ b
      · right; left
        simp only [offset,pa,pb,pc,ite_true,ite_false] at ab bc
        omega
      · left; right
        simp only [offset,pa,pb,pc,ite_true,ite_false] at ab bc
        omega
  · left; left
    by_cases pb : p ≤ b <;> by_cases pc : p ≤ c <;>
      simp only [offset,pa,pb,pc,ite_true,ite_false] at ab bc <;> omega

def Real (H : Rel W) (pos : Nat → W) (n : Nat) (i : Fin n) :=
  signature H pos n (pos i.val)

theorem true_family {orig : Nat → V} (face : Facial G orig n)
    (matchRows : ∀ i j, i < n → j < n → (Path G (orig i) (orig j) ↔ Path H (pos i) (pos j))) :
    Family (Real H pos n) := by
  have he (i : Fin n) : Real H pos n i = signature G orig n (orig i.val) := by
    funext j
    apply propext
    exact ⟨fun ⟨l,r⟩ => ⟨l,(matchRows _ _ i.isLt l).mpr r⟩,
           fun ⟨l,r⟩ => ⟨l,(matchRows _ _ i.isLt l).mp r⟩⟩
  intro i j
  rw [he,he]
  exact one_gap face _ _

def interval (n p : Nat) (A B : Row) (i : Nat) : Prop :=
  A i ∧ ∃ a c, A a ∧ A c ∧ B a ∧ B c ∧
    offset n p a ≤ offset n p i ∧ offset n p i ≤ offset n p c

theorem pivot_interval (pn : p < n)
    (h : Compatible (signature H pos n x) (signature H pos n (pos p))) (i : Nat) :
    interval n p (signature H pos n (pos p)) (signature H pos n x) i ↔
      signature H pos n (pos p) i ∧ signature H pos n x i := by
  let A := signature H pos n (pos p)
  let B := signature H pos n x
  constructor
  · rintro ⟨ai,a,c,aa,ac,ba,bc,ab,ic⟩
    refine ⟨ai,?_⟩
    by_cases yes : B i
    · exact yes
    have np : ¬B p := fun bp => yes ⟨ai.1,bp.2.trans ai.2⟩
    have na : p ≠ a := fun e => np (e.symm ▸ ba)
    have nc : p ≠ c := fun e => np (e.symm ▸ bc)
    have ni : a ≠ i := fun e => yes (e ▸ ba)
    have nj : i ≠ c := fun e => yes (e.symm ▸ bc)
    have ap : A p := ⟨pn,.nil⟩
    apply False.elim
    rcases cut_alt pn aa.1 ai.1 ac.1 na nc ab ic ni nj with h1|h2|h3|h4
    · exact h _ _ _ _ h1 ba ai yes bc ap np
    · exact h _ _ _ _ h2 ba ap np bc ai yes
    · exact h _ _ _ _ h3 bc ai yes ba ap np
    · exact h _ _ _ _ h4 bc ap np ba ai yes
  · exact fun ⟨a,b⟩ => ⟨a,i,i,a,a,b,b,Nat.le_refl _,Nat.le_refl _⟩

/-- If a pivot covers a source terminal, it covers all its targets too. -/
theorem closed (piv : Pivot (Real H pos n) P)
    {i j : Nat} (hp : P i) (l : j < n) (r : Path H (pos i) (pos j)) : P j := by
  rcases piv with no | ⟨t,rfl⟩
  · exact False.elim (no _ hp)
  · exact ⟨l,hp.2.trans r⟩

def live (H : Rel W) (S : PredV W) (v : W) :=
  ∃ s t, S s ∧ S t ∧ Path H s v ∧ Path H v t

def trim (H : Rel W) (S : PredV W) : Rel W :=
  fun u v => H u v ∧ live H S u ∧ live H S v

theorem trim_iff {S : PredV W} {s t : W} (hs : S s) (ht : S t) :
    Path (trim H S) s t ↔ Path H s t := by
  constructor
  · exact fun r => r.expand (fun _ _ e => .edge e.1)
  · exact fun r => path_in_region _ r (fun _ a b => ⟨s,t,hs,ht,a,b⟩)

def part (pos : Nat → W) (n : Nat) (P Q side : Row) (v : W) :=
  ∃ i, i < n ∧ ¬P i ∧ ¬Q i ∧ side i ∧ v = pos i

theorem disjoint {q : Nat} (s : Split (Real H pos n) n q a b P Q) (v : W) :
    live H (part pos n P Q (Outside a b)) v →
    live H (part pos n P Q (Inside a b)) v → False := by
  rintro ⟨u,_,⟨i,il,ip,iq,io,rfl⟩,_,l,_⟩ ⟨_,w,_,⟨j,jl,jp,jq,ji,rfl⟩,_,r⟩
  exact s.separate ⟨i,il⟩ i j il jl io ji ⟨⟨il,.nil⟩,ip,iq⟩ ⟨⟨jl,l.trans r⟩,jp,jq⟩

theorem stay {q : Nat} (s : Split (Real H pos n) n q a b P Q) (i j : Fin n)
    (jp : ¬P j.val) (jq : ¬Q j.val) (r : Path H (pos i.val) (pos j.val)) :
    let left := part pos n P Q (Outside a b)
    let right := part pos n P Q (Inside a b)
    (left (pos i) ∧ left (pos j) ∧ Path (trim H left) (pos i) (pos j)) ∨
    (right (pos i) ∧ right (pos j) ∧ Path (trim H right) (pos i) (pos j)) := by
  dsimp only
  have ip : ¬P i.val := fun z => jp (closed s.pivot₁ z j.isLt r)
  have iq : ¬Q i.val := fun z => jq (closed s.pivot₂ z j.isLt r)
  have both (D : Row)
      (all : ∀ y, y < n → Residue (Real H pos n i) P Q y → D y) :
      let t := part pos n P Q D
      t (pos i) ∧ t (pos j) ∧ Path (trim H t) (pos i) (pos j) := by
    have ii : part pos n P Q D (pos i) :=
      ⟨i,i.isLt,ip,iq,all _ i.isLt ⟨⟨i.isLt,.nil⟩,ip,iq⟩,rfl⟩
    have jj : part pos n P Q D (pos j) :=
      ⟨j,j.isLt,jp,jq,all _ j.isLt ⟨⟨j.isLt,r⟩,jp,jq⟩,rfl⟩
    exact ⟨ii,jj,(trim_iff ii jj).mpr r⟩
  rcases one_child s i with t | t
  · exact .inr (both _ t)
  · exact .inl (both _ t)

end Reach.Prune
