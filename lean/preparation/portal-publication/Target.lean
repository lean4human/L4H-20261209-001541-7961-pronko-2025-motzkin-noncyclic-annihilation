import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fin.Rotate

open scoped BigOperators

abbrev MotzkinWord (N : ℕ) := Fin N → Fin 3

def MotzkinAnnihilation.height : Fin 3 → ℤ := ![1, 0, -1]

def MotzkinAnnihilation.totalHeight {N : ℕ} (a : MotzkinWord N) : ℤ :=
  ∑ i, height (a i)

def MotzkinAnnihilation.raising : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; 0, 0, 0]

def MotzkinAnnihilation.lowering : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; 1, 0, 0; 0, 1, 0]

def MotzkinAnnihilation.exponent (r : Fin 5) : ℤ := (r.val : ℤ) - 2

def MotzkinAnnihilation.localPower : Fin 5 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => lowering ^ 2
  | 1 => lowering
  | 2 => 1
  | 3 => raising
  | 4 => raising ^ 2

/-- The tensor-product matrix entries of Pronko's sum over local exponents. -/
def MotzkinAnnihilation.sigma (N : ℕ) (e : ℤ) :
    Matrix (MotzkinWord N) (MotzkinWord N) ℂ :=
  fun a b =>
    ∑ r ∈ (Finset.univ.filter fun r : Fin N → Fin 5 => (∑ i, exponent (r i)) = e),
      ∏ i, localPower (r i) (a i) (b i)

def MotzkinAnnihilation.pairKet (x y : Fin 3) : Fin 3 × Fin 3 → ℂ :=
  Pi.single (x, y) 1

noncomputable def MotzkinAnnihilation.halfProjector (v : Fin 3 × Fin 3 → ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (1 / 2 : ℂ) • Matrix.vecMulVec v v

/-- The three real difference vectors give the projectors U, D and F. -/
noncomputable def MotzkinAnnihilation.localProjector :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  halfProjector (pairKet 0 1 - pairKet 1 0) +
  halfProjector (pairKet 2 1 - pairKet 1 2) +
  halfProjector (pairKet 0 2 - pairKet 1 1)

def MotzkinAnnihilation.onPair {N : ℕ} (i j : Fin N)
    (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Matrix (MotzkinWord N) (MotzkinWord N) ℂ :=
  fun a b =>
    if ∀ k, k ≠ i → k ≠ j → a k = b k then
      P (a i, a j) (b i, b j)
    else 0

noncomputable def MotzkinAnnihilation.hamiltonian (N : ℕ) :
    Matrix (MotzkinWord N) (MotzkinWord N) ℂ :=
  ∑ i : Fin N, onPair i (finRotate N i) localProjector

/-- Right cyclic shift on basis words. -/
def MotzkinAnnihilation.rotateWord (N : ℕ) : Equiv.Perm (MotzkinWord N) where
  toFun a := a ∘ (finRotate N).symm
  invFun a := a ∘ finRotate N
  left_inv a := by
    funext i
    exact congrArg a ((finRotate N).symm_apply_apply i)
  right_inv a := by
    funext i
    exact congrArg a ((finRotate N).apply_symm_apply i)

/-- The coordinate of a translated vector comes from the inverse-shifted word. -/
def MotzkinAnnihilation.translate {N : ℕ} (ψ : MotzkinWord N → ℂ) :
    MotzkinWord N → ℂ :=
  fun a => ψ ((rotateWord N).symm a)

/-- Spin-1 counterpart of Conjecture 1 in Pronko's Fredkin paper, §5. -/
def wishpool_target_prop : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
    ∀ (ψ : MotzkinWord N → ℂ) (E c : ℂ),
      ψ ≠ 0 →
      (MotzkinAnnihilation.hamiltonian N).mulVec ψ = E • ψ →
      MotzkinAnnihilation.translate ψ = c • ψ →
      c ≠ 1 →
      (MotzkinAnnihilation.sigma N 1).mulVec ψ = 0 ∧
      (MotzkinAnnihilation.sigma N (-1)).mulVec ψ = 0
