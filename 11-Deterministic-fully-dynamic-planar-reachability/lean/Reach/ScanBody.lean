module
public import Reach.ScanState

@[expose] public section

/-! A weighted scan counts the work on each item and one additional unit per visit. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}
variable {L : I → List X} {val : I → List X → Y} {w : I → X → Nat}

theorem Quick.listCases (v : Quick Γ L)
    (zero : ∀ {J : Type} (Δ : Env J) (π : J → I), Link Γ Δ π → (∀ j, L (π j) = []) →
      Makes Δ (fun j => g (π j)) (fun j => a (π j)))
    (cons : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X) (r : J → List X),
      Link Γ Δ π → (∀ j, L (π j) = x j :: r j) → Quick Δ x → Quick Δ r →
      Makes Δ (fun j => g (π j)) (fun j => a (π j))) :
    Makes Γ g a := by
  apply v.isEmpty.test
  · exact zero _ Subtype.val (Link.under _ _) (fun j => List.isEmpty_iff.mp j.property)
  let P := fun i => (L i).isEmpty = false
  have exists_pair : ∀ j : Subtype P, ∃ u : X × List X, L j.val = u.1 :: u.2 := by
    intro j
    have e : (L j.val).isEmpty = false := j.property
    cases h : L j.val with
    | nil => simp [h] at e
    | cons x r => exact ⟨(x,r),rfl⟩
  obtain ⟨u,t⟩ := Classical.axiomOfChoice exists_pair
  have o := (v.on P).uncons (f:=fun j => (u j).1) (g':=fun j => (u j).2) t
  exact cons _ Subtype.val _ _ (Link.under _ _) t o.first o.second

def ScanBody (Γ : Env I) (L : I → List X) (val : I → List X → Y) (w : I → X → Nat) :=
  ∀ {J : Type} (Δ : Env J) (π : J → I) (p : J → List X) (x : J → X) (r : J → List X),
    Link Γ Δ π → (∀ j, p j ++ (x j :: r j) = L (π j)) →
    Quick Δ (fun j => val (π j) (p j)) → Quick Δ x →
    Makes Δ (fun j => val (π j) (p j ++ [x j])) (fun j => w (π j) (x j))

theorem scan_step (h : ScanBody Γ L val w)
    {ρ : K → Split L} (q : Link Γ Ω (fun k => (ρ k).home))
    (r : Quick Ω (fun k => Split.out val (ρ k))) :
    Makes Ω (fun k => dispatch Γ Split.home (Split.out val) (Split.next val (ρ k)))
      (fun k => Split.charge w (ρ k)) := by
  apply r.second.listCases
  · intro J Δ π p e
    apply Quick.early (p.get r.first)
    intro j
    have t : (ρ (π j)).rest = [] := e j
    unfold Split.next; split
    · rfl
    · rename_i _ _ z; simp [t] at z
  intro J Δ π x l p e k u
  have er (j : J) : (ρ (π j)).rest = x j :: l j := e j
  have pre (j : J) : (ρ (π j)).pre ++ (x j :: l j) = L (ρ (π j)).home := by
    rw [←er,Split.whole]
  let ν (j : J) : Split L :=
    ⟨(ρ (π j)).home,(ρ (π j)).pre++[x j],l j,by simpa using pre j⟩
  have next (j : J) : Split.next val (ρ (π j)) = Sum.inr (ν j) := by
    unfold Split.next; split
    · rename_i z; simp [er j] at z
    · rename_i _ _ z; simp [er j] at z; obtain ⟨rfl,rfl⟩ := z; rfl
  have s := h Δ (fun j => (ρ (π j)).home) _ x l (q.compose p) pre (p.get r.first) k
  have z : Makes Δ (fun j => Split.out val (ν j))
      (fun j => Split.charge w (ρ (π j))) :=
    (s.pair (u.cost _)).relax (by intro j; simp [Split.charge,er j])
  exact (q.compose p).again (ν:=ν) z next (fun _ => rfl) (fun _ => rfl)

theorem scan (v : Quick Γ L) (k : AccSmall Γ.size L val)
    (init : Quick Γ (fun i => val i [])) (h : ScanBody Γ L val w) :
    Makes Γ (fun i => val i (L i)) (fun i => tally (w i) (L i)) := by
  apply iter_le (π:=Split.home) (start:=Split.beginAt L) (next:=Split.next val)
    (cost:=Split.charge w) (Split.small v.bound k) (fun _ => rfl) ((init.pair v).cost _)
  · exact fun _ _ => scan_step h
  exact fun i => ⟨_,(Split.beginAt L i).tour val w,Nat.le_refl _⟩

end Reach.Alg
