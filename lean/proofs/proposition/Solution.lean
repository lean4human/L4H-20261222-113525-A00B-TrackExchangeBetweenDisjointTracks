import Target
import Mathlib

private def EdgeRun {V : Type} (G : V → V → ℤ → Prop) : V → List V → List ℤ → Prop
  | _, [], [] => True
  | a, b :: vertices, w :: weights => G a b w ∧ EdgeRun G b vertices weights
  | _, _, _ => False

private theorem edgeRun_iff {V : Type} (G : V → V → ℤ → Prop) (a : V)
    (vertices : List V) (weights : List ℤ) :
    EdgeRun G a vertices weights ↔ exchangeEdgeChain G (a :: vertices) weights := by
  induction vertices generalizing a weights with
  | nil => cases weights <;> simp [EdgeRun, exchangeEdgeChain]
  | cons b tail ih =>
    cases weights with
    | nil => simp [EdgeRun, exchangeEdgeChain]
    | cons w rest =>
      simp only [EdgeRun, ih, exchangeEdgeChain, List.length_cons, List.drop_succ_cons,
        List.drop_zero, List.zip_cons_cons, List.mem_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨hab, hlen, ht⟩
        refine ⟨hlen, ?_⟩
        rintro e (rfl | he)
        · exact hab
        · exact ht e he
      · rintro ⟨hlen, he⟩
        exact ⟨he _ (Or.inl rfl), hlen, fun e h => he e (Or.inr h)⟩

private theorem edgeRun_append {V : Type} {G : V → V → ℤ → Prop}
    (start finish : V) (inside tail : List V) (first second : List ℤ)
    (hfirst : EdgeRun G start (inside ++ [finish]) first)
    (hsecond : EdgeRun G finish tail second) :
    EdgeRun G start (inside ++ finish :: tail) (first ++ second) := by
  induction inside generalizing start first with
  | nil =>
    cases first with
    | nil => simp [EdgeRun] at hfirst
    | cons w rest =>
      cases rest with
      | nil => exact ⟨hfirst.1, hsecond⟩
      | cons v ws => exact hfirst.2.elim
  | cons mid rest ih =>
    cases first with
    | nil => simp [EdgeRun] at hfirst
    | cons w ws => exact ⟨hfirst.1, ih mid ws hfirst.2⟩

private theorem piece_weights_pos {V : Type} {G : V → V → ℤ → Prop}
    {a b : V} {p : ExchangePiece V} (hp : exchangePath G a b p) : 0 < p.weights.length := by
  have h := hp.2.1
  simp [exchangeVertices] at h
  omega

private theorem piece_dropLast_nodup {V : Type} {G : V → V → ℤ → Prop}
    {a b : V} {p : ExchangePiece V} (hp : exchangePath G a b p) : (a :: p.interior).Nodup := by
  have h := hp.1
  have he : exchangeVertices a b p = (a :: p.interior) ++ [b] := rfl
  rw [he, List.nodup_append'] at h
  exact h.1

private theorem piece_last_not_mem_dropLast {V : Type} {G : V → V → ℤ → Prop}
    {a b : V} {p : ExchangePiece V} (hp : exchangePath G a b p) : b ∉ a :: p.interior := by
  have h := hp.1
  have he : exchangeVertices a b p = (a :: p.interior) ++ [b] := rfl
  rw [he, List.nodup_append'] at h
  exact fun hb => h.2.2 hb (by simp)

private theorem piece_prefix_mem {V : Type} {a b : V} {p : ExchangePiece V} {u : V}
    (h : u ∈ a :: p.interior) : u ∈ exchangeVertices a b p := by
  simp only [exchangeVertices, List.mem_cons, List.mem_append] at h ⊢
  exact h.imp_right Or.inl

private theorem exchange_four_pieces {V : Type} {G : V → V → ℤ → Prop}
    (a b c d : V) (p q r s : ExchangePiece V)
    (hp : exchangePath G a b p) (hq : exchangePath G b c q)
    (hr : exchangePath G c d r) (hs : exchangePath G d a s)
    (hpq : exchangeMeetOnly (exchangeVertices a b p) (exchangeVertices b c q) b)
    (hqr : exchangeMeetOnly (exchangeVertices b c q) (exchangeVertices c d r) c)
    (hrs : exchangeMeetOnly (exchangeVertices c d r) (exchangeVertices d a s) d)
    (hps : exchangeMeetOnly (exchangeVertices a b p) (exchangeVertices d a s) a)
    (hpr : ∀ u, u ∈ exchangeVertices a b p → u ∉ exchangeVertices c d r)
    (hqs : ∀ u, u ∈ exchangeVertices b c q → u ∉ exchangeVertices d a s) :
    exchangeCycle G (a :: (p.interior ++ [b] ++ q.interior ++ [c] ++ r.interior ++ [d] ++ s.interior ++ [a]))
      (p.weights ++ q.weights ++ r.weights ++ s.weights) := by
  let first := (a :: p.interior)
  let second := (b :: q.interior)
  let third := (c :: r.interior)
  let fourth := (d :: s.interior)
  let pre := first ++ second ++ third ++ fourth
  have he : (a :: (p.interior ++ [b] ++ q.interior ++ [c] ++ r.interior ++ [d] ++ s.interior ++ [a])) =
      pre ++ [a] := by simp [pre, first, second, third, fourth, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := piece_weights_pos hp
    have h2 := piece_weights_pos hq
    have h3 := piece_weights_pos hr
    have h4 := piece_weights_pos hs
    simp only [List.length_append]
    omega
  · rw [he, List.getLast?_concat]
    simp [pre, first]
  · rw [he, List.dropLast_concat]
    simp only [pre, List.nodup_append']
    refine ⟨⟨⟨piece_dropLast_nodup hp, piece_dropLast_nodup hq, ?_⟩,
      piece_dropLast_nodup hr, ?_⟩, piece_dropLast_nodup hs, ?_⟩
    · intro u hu hv
      have h := hpq u (piece_prefix_mem (b := b) hu) (piece_prefix_mem (b := c) hv)
      exact piece_last_not_mem_dropLast hp (h ▸ hu)
    · intro u hu hv
      rw [List.mem_append] at hu
      rcases hu with hu | hu
      · exact hpr u (piece_prefix_mem (b := b) hu) (piece_prefix_mem (b := d) hv)
      · have h := hqr u (piece_prefix_mem (b := c) hu) (piece_prefix_mem (b := d) hv)
        exact piece_last_not_mem_dropLast hq (h ▸ hu)
    · intro u hu hv
      simp only [List.mem_append] at hu
      rcases hu with (hu | hu) | hu
      · have h := hps u (piece_prefix_mem (b := b) hu) (piece_prefix_mem (b := a) hv)
        exact piece_last_not_mem_dropLast hs (h ▸ hv)
      · exact hqs u (piece_prefix_mem (b := c) hu) (piece_prefix_mem (b := a) hv)
      · have h := hrs u (piece_prefix_mem (b := d) hu) (piece_prefix_mem (b := a) hv)
        exact piece_last_not_mem_dropLast hr (h ▸ hu)
  · apply (edgeRun_iff G a _ _).mp
    have ep := (edgeRun_iff G a _ _).mpr hp.2
    have eq := (edgeRun_iff G b _ _).mpr hq.2
    have er := (edgeRun_iff G c _ _).mpr hr.2
    have es := (edgeRun_iff G d _ _).mpr hs.2
    have ers := edgeRun_append c d r.interior (s.interior ++ [a]) r.weights s.weights er es
    have eqrs := edgeRun_append b c q.interior (r.interior ++ d :: (s.interior ++ [a]))
      q.weights (r.weights ++ s.weights) eq ers
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      edgeRun_append a b p.interior (q.interior ++ c :: (r.interior ++ d :: (s.interior ++ [a])))
        p.weights (q.weights ++ (r.weights ++ s.weights)) ep eqrs

theorem wishpool_solution : wishpool_target_prop := by
  intro V G x y a b T R U Q c hnodup hQ hpieces hTR hRU hTU hTQ hUQ hRQ hones htotal
  dsimp only
  have hsum : Q.weights.sum = (Q.weights.length : ℤ) := by
    have he : Q.weights = List.replicate Q.weights.length (1 : ℤ) :=
      (List.eq_replicate_iff).mpr ⟨rfl, hones⟩
    calc
      Q.weights.sum = (List.replicate Q.weights.length (1 : ℤ)).sum := congrArg List.sum he
      _ = _ := by simp
  have hpos := piece_weights_pos hQ
  have hposZ : (0 : ℤ) < (Q.weights.length : ℤ) := by exact_mod_cast hpos
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨hp,hq,hr⟩ := hpieces i
    exact exchange_four_pieces x (a i) (b i) y (T i) (R i) (U i) Q
      hp hq hr hQ (hTR i) (hRU i) (hUQ i) (hTQ i) (hTU i) (hRQ i)
  · simp only [List.sum_append]
    omega
  · by_contra! h
    have h0 := h 0
    have h1 := h 1
    simp only [List.sum_append] at h0 h1
    omega
