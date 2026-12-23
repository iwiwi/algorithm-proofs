module

public import Fast.Binary

@[expose] public section
namespace Fast.Tab

variable {F Ω : Type} [Field F] {n s g c : ℕ}

/-- A numeric naming of all signals, including zero at index 0. -/
structure Named (F Ω : Type) [Field F] (n g : ℕ) where
  v : ℕ → Wire F Ω
  l : Fin g → ℕ
  r : Fin g → ℕ
  a : Fin g → F
  b : Fin g → F
  hl : ∀ i, l i < n+i.val
  hr : ∀ i, r i < n+i.val
  eq : ∀ i : Fin g, ∀ x, v (n+i.val) x = a i * v (l i) x + b i * v (r i) x

theorem number {S : Set (Wire F Ω)} (v : ℕ → Wire F Ω) (hz : v 0 = 0) (hn : 0 < n)
    (h : ∀ a ∈ S, ∃ i < n, v i = a) (w : List (Wire F Ω)) (hw : Valid S w) :
    ∃ d : Named F Ω n w.length,
      (∀ i < n, d.v i = v i) ∧ (∀ a ∈ haveAll S w, ∃ i < n+w.length, d.v i = a) := by
  induction w generalizing v S n with
  | nil =>
    refine ⟨⟨v,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩,fun _ _ => rfl,?_⟩
    simpa [haveAll] using h
  | cons a w ih =>
    obtain ⟨⟨u,hu,t,ht,b,c,e⟩,hw⟩ := hw
    have hs : ∀ x ∈ insert 0 S, ∃ i < n, v i = x := by
      intro x hx
      rcases hx with rfl|hx
      · exact ⟨0,hn,hz⟩
      exact h x hx
    obtain ⟨l,hl,el⟩ := hs u hu
    obtain ⟨r,hr,er⟩ := hs t ht
    let v' := Inv.RAM.put v n a
    have hv : ∀ i < n, v' i = v i := fun i hi => Inv.RAM.put_ne (Nat.ne_of_lt hi)
    have h' : ∀ x ∈ insert a S, ∃ i < n+1, v' i = x := by
      intro x hx
      rcases hx with rfl | hx
      · exact ⟨n,by omega,Inv.RAM.put_eq⟩
      obtain ⟨i,hi,ei⟩ := h x hx
      exact ⟨i,by omega,(hv i hi).trans ei⟩
    obtain ⟨d,hv',hd⟩ := ih v' ((hv 0 hn).trans hz) (by omega) h' hw
    simp only [List.length_cons]
    refine ⟨⟨d.v,Fin.cons l d.l,Fin.cons r d.r,Fin.cons b d.a,Fin.cons c d.b,?_,?_,?_⟩,?_,?_⟩
    rotate_left 3
    · intro i hi
      exact (hv' i (by omega)).trans (hv _ hi)
    · intro x hx
      obtain ⟨i,hi,ei⟩ := hd x (by simpa [haveAll,or_assoc,or_left_comm] using hx)
      exact ⟨i,by omega,ei⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hl
      | succ i => simpa [add_assoc,add_comm 1] using d.hl i
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hr
      | succ i => simpa [add_assoc,add_comm 1] using d.hr i
    · intro i x
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero,add_zero,Fin.cons_zero,hv' n (by omega),
          hv' l (by omega),hv' r (by omega),hv l hl,hv r hr,el,er]
        rw [show v' n=a from Inv.RAM.put_eq,e]
      | succ i => simpa [add_assoc,add_comm 1] using d.eq i x

structure Network (M : Mat F (Fin s) (Fin s)) (g : ℕ)
    extends Named F (Fin s → F) (s+1) g where
  zero : v 0 = 0
  input : ∀ i : Fin s, v (i.val+1) = fun x => x i
  out : Fin s → ℕ
  bound : ∀ i, out i < s+1+g
  output : ∀ i, v (out i) = fun x => Mat.act M x i

theorem network {M : Mat F (Fin s) (Fin s)} (h : Mat.Costs M c) :
    ∃ g ≤ c, Nonempty (Network M g) := by
  let v : ℕ → Wire F (Fin s → F) :=
    fun j x => if hi : j-1 < s then if j=0 then 0 else x ⟨j-1,hi⟩ else 0
  have hz : v 0 = 0 := by funext x; simp [v]
  have he (i : Fin s) : v (i.val+1) = fun x => x i := by funext x; simp [v]
  obtain ⟨w,hw,hout,hc⟩ := h (fun x : Fin s → F => x)
  obtain ⟨d,hd,hv⟩ := number v hz (Nat.zero_lt_succ s)
    (by rintro _ ⟨i,rfl⟩; exact ⟨i.val+1,by omega,he i⟩) w hw
  choose out ho ho' using fun i => hv _ (hout (Set.mem_range_self i))
  exact ⟨w.length,hc,⟨⟨d,(hd 0 (by omega)).trans hz,fun i => (hd _ (by omega)).trans (he i),
    out,ho,ho'⟩⟩⟩

end Fast.Tab
