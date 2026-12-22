module
public import Reach.RailRetained

@[expose] public section

/-! Converting the persistent-dictionary invariant to a single polynomial word bound for every intermediate root. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}

theorem Cache.retained (q : Cache Γ S T R a h) (d : bounded Γ.size h)
    (v : bounded Γ.size B) {Z : I → Overlay}
    (s : ∀ x, Retains (S x) (T x) (h x) (B x) (Z x)) :
    bounded Γ.size Z := by
  let U := (x : I) × Stored (S x) (T x) (h x) (B x)
  let π : U → I := Sigma.fst
  let k : U → Nat := fun u => u.2.k
  have z : bounded (Γ.size ∘ π) k :=
    bounded.le (Γ:=Γ.atMap π) (d.reindex π) (fun u => u.2.limit)
  let Δ := slot Γ π z
  have p : Link Γ Δ π := Link.slot z
  have t : Quick Δ k := atSlot z
  have l := (q.get p).ids_at t (fun u => u.2.limit)
  let i : U → Nat := fun u => u.2.i
  have r : bounded Δ.size i := l.bound.mem (fun u => u.2.valid)
  have w := q.get (p.push r)
  have m := w.station (t.keep r) (fun u => u.2.limit) (Ext.last r) (fun u => u.2.valid)
  have b : bounded Δ.size (fun u : U => u.2.C) :=
    (p.small v).subset (fun u => u.2.smaller)
  obtain ⟨c,g⟩ := m.memory (fun u => u.2.f) b
  refine ⟨c+1,fun x => s x _ (Nat.lt_of_lt_of_le (const_words _ 1) (words_mono _ (by omega))) ?_⟩
  intro k a i l f C e
  exact (g (⟨x,⟨k,a,i,l,f,C,e⟩⟩ : U)).up (words_mono _ (Nat.le_succ _))

variable {D : I → Bank} {Z : I → Overlay}

theorem quick_read (q : Quick Γ D) (t : Quick Γ Z) (u : Quick Γ k) (v : Quick Γ i) :
    Quick Γ (fun x => read (D x) (Z x) (k x) (i x)) :=
  t.lookup (u.code v) ((quick_bank q u v).pair (Promote.quick_blank _))

theorem read_full (q : Quick Γ D) (t : Quick Γ Z) (u : Quick Γ k) (v : Quick Γ i)
    (r : ∀ x, Correct (S x) (T x) (f x) (B x) (a x) (b x) (h x) (D x) (Z x))
    (l : ∀ x, k x < h x) (m : ∀ x, present (S x) (T x) (k x) (i x))
    (s : ∀ x, light (S x) (T x) (B x) (a x) (b x) (k x) (i x)) :
    Quick Γ (fun x => full (S x) (T x) (f x) (B x) (k x) (i x)) :=
  (quick_read q t u v).congr (fun x => r _ _ (l x) _ (m x) (s x))

end
end Reach.Rails
