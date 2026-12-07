import Mathlib

def wishpool_target_prop : Prop := (
let word (n : ℕ) (π : Equiv.Perm (Fin n)) := List.ofFn (fun i => (π i).val + 1)
let inv : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x xs acc => acc + xs.countP (fun y => decide (y < x)))
let fiber (n k : ℕ) := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => inv (word n π) = k)
let M (n k : ℕ) := (fiber n k).card
∀ k n : ℕ, k < n →
  (∑ π ∈ fiber n k, ((word n π).headD 0 : ℚ)) / (M n k : ℚ) =
    (M (n + 1) k : ℚ) / (M n k : ℚ)
)
