module
public import Reach.RailBankRead

@[expose] public section

/-! All phase-initial signed summaries, charged from the computed tags in the term language. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S C R : I → Foil.Sheet} {T : I → Foil.Tags} {t : I → Foil.Row} {b : I → Bool}
  {N M : I → Tree Nat} {x y i n k : I → Nat} {L : I → List Nat}
variable {a b c h R : I → Nat} {f : I → Flux.Signal Nat} {D : I → Tree Plan}
  {w : I → Plan} {t : I → Ref}

theorem Cache.make_bank (q : Cache Γ S T R a h) (l : Quick Γ h)
    (d : TinyCost Γ h) (w : Access Γ f) :
    Makes Γ (fun x => bank (S x) (T x) (f x) (h x+1)) (fun x => (S x).length) := by
  have t := d.sum (tinyConst Γ 1)
  apply rounds (val:=fun i => bank (S i) (T i) (f i)) l.succ t _ (leaf Γ)
  · intro J Δ π k p b m v
    apply ((q.get p).bank_row m (fun j => Nat.le_of_lt_succ (b j)) v (w.get p)).join
    intro K Ω ρ e g
    exact (((e.get v).set (e.get m) g.some).congr
      (fun _ => (bank_step ..).symm)).cost _
  let U := {z : I × Nat // z.2 ≤ h z.1 + 1}
  let π : U → I := fun z => z.val.1
  let g : Link Γ (Γ.atMap π) π := ⟨fun _ => rfl,identity _⟩
  let n : U → Nat := fun z => z.val.2
  exact (q.get g).bank_words (n:=n) ((g.small t.word).le (fun j => j.property))
    (fun j => j.property) (fun j => f (π j))

theorem build_initial (q : Quick Γ S) (t : Quick Γ T) (v : Quick Γ a) (l : Quick Γ h)
    (s : bounded Γ.size (fun i => (S i).length)) (u : TinyCost Γ h)
    (d : ∀ i, Ready (S i) (T i) (R i)) (w : Access Γ f) :
    Makes Γ (fun x => (deck (S x) (T x) (a x) (h x),
      bank (S x) (T x) (f x) (h x+1))) (fun x => (S x).length) := by
  apply (make_deck q t v l s u d).join
  intro J Δ π p y
  have b : Cache Δ (fun j => S (π j)) (fun j => T (π j))
      (fun j => R (π j)) (fun j => a (π j)) (fun j => h (π j)) :=
    ⟨fun _ => d _,y⟩
  exact (y.cost _).pair (b.make_bank (p.get l) (Soft.reindex p u) (w.get p))

end
end Reach.Rails
