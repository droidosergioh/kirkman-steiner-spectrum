import Frames.Design

/-! Digit-level operations for kernel evaluation of finite incidence tables.
The execution order is a bitonic network. The proofs use only the fact
that every nonzero output digit occurred in the input. -/

namespace Frames.Packed

def w : ℕ := 19
def base : ℕ := 524288
def half : ℕ := 262144
def place (n : ℕ) := 1 <<< (w*n)
def ones (n : ℕ) := (place n - 1) / (base-1)
def digit (x i : ℕ) := (x >>> (w*i)) % base
def choose (g u v : ℕ) := u ^^^ ((u ^^^ v) &&& (g * (base-1)))
def stripe (n d : ℕ) := if d = n then place n - 1 else (place n - 1) / (place d + 1)

def step (n t d x : ℕ) : ℕ :=
  let gd := ones n * half
  let a := x >>> (w*d)
  let cmp := ((x ||| gd) - a) ^^^ (stripe n t &&& gd)
  let g := ((cmp &&& stripe n d) >>> (w-1)) &&& ones n
  choose (g <<< (w*d)) (choose g x a) (x <<< (w*d))

def pass (n t : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | i+1, x => pass n t i (step n t (1 <<< i) x)

def run (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | i+1, x => pass n (1 <<< (i+1)) (i+1) (run n i x)

def sort (h x : ℕ) : ℕ := run (1 <<< h) h x
def descending (n : ℕ) := (ones n * base - n) / (base-1)

end Frames.Packed
