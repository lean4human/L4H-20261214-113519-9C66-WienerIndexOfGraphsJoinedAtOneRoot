import Target

open SimpleGraph
open scoped Sym2

-- Sum lemma from ElonSG, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
-- https://github.com/lean4human/L4H-20261214-113519-9C68-RootedCycleWienerIndexFirstSevenConstructions/blob/5f90052c708c020ee43fbac7eb63df5bf4539d8e/lean/proofs/proposition/Solution.lean
theorem soltes_bouquet_wiener_sum {I : Type*} [Fintype I]
    (B : I → Type*) [∀ i, Fintype (B i)]
    (D : Option (Sigma B) → Option (Sigma B) → ℕ)
    (hzero : D none none = 0)
    (hsymm : ∀ x y, D x y = D y x)
    (hsep : ∀ (i j : I) (_hi : i ≠ j) (a : B i) (b : B j),
      D (some ⟨i, a⟩) (some ⟨j, b⟩) =
        D (some ⟨i, a⟩) none + D (some ⟨j, b⟩) none) :
    (∑ x : Option (Sigma B), ∑ y : Option (Sigma B), D x y) =
      ∑ i : I,
        ((∑ a : B i, ∑ b : B i, D (some ⟨i, a⟩) (some ⟨i, b⟩)) +
          2 * (1 + (∑ j : I, Fintype.card (B j)) - Fintype.card (B i)) *
            (∑ a : B i, D (some ⟨i, a⟩) none)) := by
  classical
  let T (i : I) := ∑ a : B i, D (some ⟨i,a⟩) none
  let N (i : I) := Fintype.card (B i)
  let Q (i j : I) := ∑ a : B i, ∑ b : B j, D (some ⟨i,a⟩) (some ⟨j,b⟩)
  have hCross (i j : I) (h : i ≠ j) : Q i j = T i * N j + N i * T j := by
    simp only [Q, hsep i j h, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ]
    rw [← Finset.mul_sum]
    change N j * T i + N i * T j = _
    rw [mul_comm (N j)]
  have hroot : (∑ x : Sigma B, D none (some x)) = ∑ i : I, T i := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun _ _ => hsymm _ _))
  have hflat :
      (∑ x : Option (Sigma B), ∑ y : Option (Sigma B), D x y) =
        (∑ i : I, T i) + ∑ i : I, (T i + ∑ j : I, Q i j) := by
    rw [Fintype.sum_option]
    simp only [Fintype.sum_option, hzero, zero_add]
    rw [hroot, Fintype.sum_sigma]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.sum_add_distrib, Fintype.sum_sigma, T, Q]
    rw [Finset.sum_comm]
  have hErase (i : I) : (∑ j ∈ Finset.univ.erase i, N j) = (∑ j : I, N j) - N i := by
    have h := Finset.sum_erase_add (Finset.univ : Finset I) N (Finset.mem_univ i)
    omega
  have hRow (i : I) : (∑ j : I, Q i j) =
      Q i i + (∑ j ∈ Finset.univ.erase i, T i * N j) +
        ∑ j ∈ Finset.univ.erase i, N i * T j := by
    have h := Finset.sum_erase_add (Finset.univ : Finset I) (Q i) (Finset.mem_univ i)
    rw [← h, add_comm, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => hCross i j (Finset.ne_of_mem_erase hj).symm)
  have hFlip : (∑ i : I, ∑ j ∈ Finset.univ.erase i, N i * T j) =
      ∑ i : I, ∑ j ∈ Finset.univ.erase i, T i * N j := by
    simp only [← Finset.filter_ne', Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : i = j <;> simp [he, Ne.symm, mul_comm]
  have hsum (i : I) : (∑ j ∈ Finset.univ.erase i, T i * N j) =
      T i * ((∑ j : I, N j) - N i) := by
    rw [← Finset.mul_sum, hErase]
  have hle (i : I) : N i ≤ ∑ j : I, N j := by
    have := Finset.sum_erase_add (Finset.univ : Finset I) N (Finset.mem_univ i)
    omega
  rw [hflat]
  simp_rw [hRow, Finset.sum_add_distrib]
  rw [hFlip]
  simp_rw [hsum]
  change _ = (∑ i : I, Q i i) +
    ∑ i : I, (2 * (1 + (∑ j : I, N j) - N i) * T i)
  have term (i : I) : 2 * (1 + (∑ j : I, N j) - N i) * T i =
      (T i + T i) + (T i * ((∑ j : I, N j) - N i) +
        T i * ((∑ j : I, N j) - N i)) := by
    have hshift : 1 + (∑ j : I, N j) - N i = 1 + ((∑ j : I, N j) - N i) := by
      have := hle i
      omega
    rw [hshift]
    ring
  simp_rw [term, Finset.sum_add_distrib]
  ac_rfl

variable {p : ℕ} {size : Fin p → ℕ}
  (parts : ∀ i : Fin p, SimpleGraph (Option (Fin (size i))))

def Bouquet.inclusion (i : Fin p) : parts i →g joinedGraph parts where
  toFun := joinedAt i
  map_rel' := by
    intro x y h
    refine ⟨⟨i, x, y, h, rfl⟩, ?_⟩
    have inj : Function.Injective (joinedAt (size := size) i) := by
      intro a b hab
      cases a <;> cases b <;> simp [joinedAt] at hab ⊢
      exact hab
    exact fun e => h.ne (inj e)

theorem Bouquet.connected (hc : ∀ i, (parts i).Connected) :
    (joinedGraph parts).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨none, ?_⟩
  rintro (_ | ⟨i, a⟩)
  · exact Reachable.refl _
  · exact Reachable.map (Bouquet.inclusion parts i) (hc i none (some a))

-- Distances from x in part i, extended through the root to every other part.
noncomputable def Bouquet.potential (i : Fin p) (x : Option (Fin (size i))) :
    JoinedVertex size → ℕ
  | none => (parts i).dist x none
  | some ⟨j, b⟩ =>
    if h : j = i then (parts i).dist x (some (h ▸ b))
    else (parts i).dist x none + (parts j).dist none (some b)

theorem Bouquet.inside (i : Fin p) (x y : Option (Fin (size i))) :
    Bouquet.potential parts i x (joinedAt i y) = (parts i).dist x y := by
  cases y <;> simp [joinedAt, Bouquet.potential]

theorem Bouquet.outside (i j : Fin p) (hne : i ≠ j)
    (x : Option (Fin (size i))) (y : Option (Fin (size j))) :
    Bouquet.potential parts i x (joinedAt j y) =
      (parts i).dist x none + (parts j).dist none y := by
  cases y <;> simp [joinedAt, Bouquet.potential, Ne.symm hne]

theorem Bouquet.step (i : Fin p) (x : Option (Fin (size i)))
    {u v : JoinedVertex size} (e : (joinedGraph parts).Adj u v) :
    Bouquet.potential parts i x v ≤ Bouquet.potential parts i x u + 1 := by
  have localStep (j : Fin p) (a b : Option (Fin (size j))) (h : (parts j).Adj a b) :
      Bouquet.potential parts i x (joinedAt j b) ≤
        Bouquet.potential parts i x (joinedAt j a) + 1 := by
    have bound (z : Option (Fin (size j))) :
        (parts j).dist z b ≤ (parts j).dist z a + 1 := by
      simpa only [dist_eq_one_iff_adj.mpr h] using h.reachable.dist_triangle_right z
    by_cases he : i = j
    · subst j
      rw [Bouquet.inside, Bouquet.inside]
      exact bound x
    · rw [Bouquet.outside parts i j he, Bouquet.outside parts i j he, add_assoc]
      exact Nat.add_le_add_left (bound none) _
  unfold joinedGraph at e
  rw [fromEdgeSet_adj] at e
  rcases e.1 with ⟨j, a, b, h, he⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact localStep j a b h
  · exact localStep j b a h.symm

theorem Bouquet.walkBound (i : Fin p) (x : Option (Fin (size i)))
    {u v : JoinedVertex size} (w : (joinedGraph parts).Walk u v) :
    Bouquet.potential parts i x v ≤ Bouquet.potential parts i x u + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have hs := Bouquet.step parts i x h
    rw [Walk.length_cons]
    omega

theorem Bouquet.lower (hc : ∀ i, (parts i).Connected)
    (i : Fin p) (x : Option (Fin (size i))) (v : JoinedVertex size) :
    Bouquet.potential parts i x v ≤ (joinedGraph parts).dist (joinedAt i x) v := by
  obtain ⟨w, hw⟩ := (Bouquet.connected parts hc).exists_walk_length_eq_dist (joinedAt i x) v
  have h := Bouquet.walkBound parts i x w
  rwa [Bouquet.inside, dist_self, zero_add, hw] at h

theorem Bouquet.same (hc : ∀ i, (parts i).Connected)
    (i : Fin p) (x y : Option (Fin (size i))) :
    (joinedGraph parts).dist (joinedAt i x) (joinedAt i y) = (parts i).dist x y := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := (hc i).exists_walk_length_eq_dist x y
    have h := SimpleGraph.dist_le (w.map (Bouquet.inclusion parts i))
    rw [Walk.length_map, hw] at h
    exact h
  · have h := Bouquet.lower parts hc i x (joinedAt i y)
    rwa [Bouquet.inside] at h

theorem Bouquet.separate (hc : ∀ i, (parts i).Connected)
    (i j : Fin p) (hne : i ≠ j) (a : Fin (size i)) (b : Fin (size j)) :
    (joinedGraph parts).dist (some ⟨i,a⟩) (some ⟨j,b⟩) =
      (joinedGraph parts).dist (some ⟨i,a⟩) none +
      (joinedGraph parts).dist (some ⟨j,b⟩) none := by
  apply le_antisymm
  · rw [SimpleGraph.dist_comm (G := joinedGraph parts) (u := some ⟨j,b⟩) (v := none)]
    exact (Bouquet.connected parts hc).dist_triangle
  · have h := Bouquet.lower parts hc i (some a) (joinedAt j (some b))
    rw [Bouquet.outside parts i j hne, ← Bouquet.same parts hc i (some a) none,
      ← Bouquet.same parts hc j none (some b),
      SimpleGraph.dist_comm (u := joinedAt j none) (v := joinedAt j (some b))] at h
    exact h

theorem wishpool_solution : wishpool_target_prop := by
  intro n s graphs hc
  refine ⟨Bouquet.connected graphs hc, ?_⟩
  refine (soltes_bouquet_wiener_sum (fun i => Fin (s i)) (joinedGraph graphs).dist
    (by simp) (fun _ _ => SimpleGraph.dist_comm) (Bouquet.separate graphs hc)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have pair (a b : Fin (s i)) :
      (joinedGraph graphs).dist (some ⟨i,a⟩) (some ⟨i,b⟩) =
        (graphs i).dist (some a) (some b) :=
    Bouquet.same graphs hc i (some a) (some b)
  have root (a : Fin (s i)) :
      (joinedGraph graphs).dist (some ⟨i,a⟩) none = (graphs i).dist (some a) none :=
    Bouquet.same graphs hc i (some a) none
  have flip (a : Fin (s i)) :
      (graphs i).dist none (some a) = (graphs i).dist (some a) none :=
    SimpleGraph.dist_comm
  have shift : 1 + (∑ j, s j) - s i = 1 + ((∑ j, s j) - s i) := by
    have := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) s (Finset.mem_univ i)
    omega
  simp only [Fintype.card_fin, pair, root, shift, doubledWiener,
    Fintype.sum_option, dist_self, zero_add, flip, Finset.sum_add_distrib]
  ring
