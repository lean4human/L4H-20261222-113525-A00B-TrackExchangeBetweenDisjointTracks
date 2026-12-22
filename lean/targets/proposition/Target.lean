import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Set.Basic

/-- A nonempty path is recorded by its interior vertices and edge weights.
The endpoints are supplied separately. -/
structure ExchangePiece (V : Type) where
  interior : List V
  weights : List ℤ

def exchangeVertices {V : Type} (a b : V) (p : ExchangePiece V) : List V :=
  a :: (p.interior ++ [b])

def exchangeEdgeChain {V : Type} (G : V → V → ℤ → Prop) (vs : List V)
    (weights : List ℤ) : Prop :=
  weights.length + 1 = vs.length ∧
    ∀ e ∈ (vs.zip (vs.drop 1)).zip weights, G e.1.1 e.1.2 e.2

def exchangePath {V : Type} (G : V → V → ℤ → Prop) (a b : V)
    (p : ExchangePiece V) : Prop :=
  (exchangeVertices a b p).Nodup ∧
    exchangeEdgeChain G (exchangeVertices a b p) p.weights

def exchangeCycle {V : Type} (G : V → V → ℤ → Prop) (vs : List V)
    (weights : List ℤ) : Prop :=
  3 ≤ weights.length ∧ vs.head? = vs.getLast? ∧
    vs.dropLast.Nodup ∧ exchangeEdgeChain G vs weights

def exchangeMeetOnly {V : Type} (p q : List V) (a : V) : Prop :=
  ∀ x, x ∈ p → x ∈ q → x = a

def wishpool_target_prop : Prop :=
  ∀ (V : Type) (G : V → V → ℤ → Prop) (x y : V)
    (a b : Fin 2 → V) (T R U : Fin 2 → ExchangePiece V) (Q : ExchangePiece V)
    (c : ℤ),
    ([x, y, a 0, a 1, b 0, b 1] : List V).Nodup →
    exchangePath G y x Q →
    (∀ i, exchangePath G x (a i) (T i) ∧
      exchangePath G (a i) (b i) (R i) ∧ exchangePath G (b i) y (U i)) →
    (∀ i, exchangeMeetOnly (exchangeVertices x (a i) (T i))
      (exchangeVertices (a i) (b i) (R i)) (a i)) →
    (∀ i, exchangeMeetOnly (exchangeVertices (a i) (b i) (R i))
      (exchangeVertices (b i) y (U i)) (b i)) →
    (∀ i v, v ∈ exchangeVertices x (a i) (T i) →
      v ∉ exchangeVertices (b i) y (U i)) →
    (∀ i, exchangeMeetOnly (exchangeVertices x (a i) (T i))
      (exchangeVertices y x Q) x) →
    (∀ i, exchangeMeetOnly (exchangeVertices (b i) y (U i))
      (exchangeVertices y x Q) y) →
    (∀ i v, v ∈ exchangeVertices (a i) (b i) (R i) →
      v ∉ exchangeVertices y x Q) →
    (∀ w ∈ Q.weights, w = 1) →
    (T 0).weights.sum + (T 1).weights.sum + (R 0).weights.sum + (R 1).weights.sum +
      (U 0).weights.sum + (U 1).weights.sum = 2 * c →
    let vertices := fun i =>
      x :: ((T i).interior ++ [a i] ++ (R i).interior ++ [b i] ++
        (U i).interior ++ [y] ++ Q.interior ++ [x])
    let weights := fun i => (T i).weights ++ (R i).weights ++ (U i).weights ++ Q.weights
    (∀ i, exchangeCycle G (vertices i) (weights i)) ∧
      (weights 0).sum + (weights 1).sum = 2 * c + 2 * (Q.weights.length : ℤ) ∧
      ∃ i, c < (weights i).sum
