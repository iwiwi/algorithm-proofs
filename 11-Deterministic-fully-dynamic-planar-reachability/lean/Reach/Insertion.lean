module
public import Reach.WedgeFlip

@[expose] public section

/-! Insertion and its inverse use exactly the same common clean
stars. An old component can be a proper part of the new one. -/
namespace Reach.Ports
open Flux Tape Thirds Naming
variable {V F E Y K J : Type} {f : Frame V F E} {q : Frame Y K J}
    {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : Dart E → Nat} {b : Dart J → Nat}
    {x : Dart E} {y : Dart J} {t : Bool}

variable {u : Dart E → Dart J} {S : PredV (Dart E)}
    {R D : PredV Nat} {k m : Nat}

structure Inserts (f : Frame V F E) (q : Frame Y K J) (M : Signal (Dart E))
    (N : Signal (Dart J)) (a : Dart E → Nat) (b : Dart J → Nat) (u : Dart E → Dart J)
    (S : PredV (Dart E)) : Prop where
  labels : ∀ x, a x = b (u x)
  mate : ∀ x, u (twin x) = twin (u x)
  flags : ∀ x, M x = N (u x)
  cuts : ∀ x, ¬S x → q.r (u x) = u (f.r x)

theorem Inserts.splice (h : Inserts f q M N a b u S) (j : Inject b) (R : PredV Nat) :
    Splice f q M N a b (affected f a S R) (fun _ => false) := by
  apply Splice.byCuts (fun _ _ _ => rfl)
  · intro x y e _
    have k := j (e.symm.trans (h.labels x))
    subst y
    rw [← h.mate]
    exact ⟨h.labels _,h.flags _,h.flags _⟩
  exact fun x m => ⟨rfl,fun _ => ⟨_,_,h.labels _,h.labels _,h.cuts x m⟩⟩

theorem SamePort.symm (h : SamePort f q M N a b x y t) : SamePort q f N M b a y x t := by
  refine ⟨h.tag.symm,h.far.symm,h.out.symm,h.back.symm,?_,?_⟩
  · cases t
    · exact h.next.symm
    exact h.prev.symm
  cases t
  · exact h.prev.symm
  exact h.next.symm

theorem Splice.inverse (h : Splice f q M N a b D (fun _ => false)) (i : Inject a) (j : Inject b) :
    Edit q.ends f.ends q.rot f.rot (q.dir N) (f.dir M) b a D (fun _ => false) := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro y x e m
  exact (h.same j e.symm (by rw [← e]; exact m)).symm.compare j i

theorem insert_delete (i : Inject a) (j : Inject b)
    (h : Inserts f q M N a b u S) (gaps : Budget S m) (endpoints : Budget R k) :
    ∃ D, Budget D (k+2*m) ∧ (∀ z, R z → D z) ∧
      Edit f.ends q.ends f.rot q.rot (f.dir M) (q.dir N) a b D (fun _ => false) ∧
      Edit q.ends f.ends q.rot f.rot (q.dir N) (f.dir M) b a D (fun _ => false) :=
  ⟨_,mark_cost _ _ gaps endpoints,fun _ t => .inl t,
    (h.splice j R).edit i j,(h.splice j R).inverse i j⟩

theorem single_support (i : Inject a) (j : Inject b)
    (h : Inserts f q M N a b u S) (gaps : Budget S 2) (e : J) :
    ∃ D, Budget D 6 ∧ (∀ z, z.1 = e → D (b z)) ∧
      Edit f.ends q.ends f.rot q.rot (f.dir M) (q.dir N) a b D (fun _ => false) ∧
      Edit q.ends f.ends q.rot f.rot (q.dir N) (f.dir M) b a D (fun _ => false) := by
  have k : Budget (fun v => ∃ c, b (e,c) = v) 2 := by
    refine ⟨[b (e,false),b (e,true)],Nat.le_refl _,?_⟩
    rintro _ ⟨t,rfl⟩; cases t <;> simp
  obtain ⟨_,l,m,w⟩ := insert_delete i j h gaps k
  refine ⟨_,l,?_,w⟩
  rintro ⟨a,c⟩ z
  change a = e at z; subst a; exact m _ ⟨c,rfl⟩

end Reach.Ports
