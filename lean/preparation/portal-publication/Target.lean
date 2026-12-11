import Mathlib

abbrev ChomiczFactorization := Fin 4 → ℕ

def chomiczWeight (d z : ChomiczFactorization) : ℕ :=
  Finset.univ.sum (fun i : Fin 4 => z i * d i)

def chomiczMember (d : ChomiczFactorization) (x : ℤ) : Prop :=
  ∃ z : ChomiczFactorization, (chomiczWeight d z : ℤ) = x

def chomiczEmbeddingDimensionFour (d : ChomiczFactorization) : Prop :=
  (∀ i : Fin 4, 0 < d i) ∧
  Function.Injective d ∧
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ z : ChomiczFactorization, chomiczWeight d z = n) ∧
  (∀ i : Fin 4, ¬ ∃ z : ChomiczFactorization,
    z i = 0 ∧ chomiczWeight d z = d i)

def chomiczPseudoFrobenius (d : ChomiczFactorization) : Set ℤ :=
  {a | ¬ chomiczMember d a ∧
    ∀ s : ℤ, chomiczMember d s → s ≠ 0 → chomiczMember d (a + s)}

def chomiczAdditiveCongruence
    (R : ChomiczFactorization → ChomiczFactorization → Prop) : Prop :=
  (∀ a, R a a) ∧
  (∀ a b, R a b → R b a) ∧
  (∀ a b c, R a b → R b c → R a c) ∧
  (∀ a b c, R a b → R (a + c) (b + c))

def chomiczPresentation (d : ChomiczFactorization)
    (P : Finset (ChomiczFactorization × ChomiczFactorization)) : Prop :=
  (∀ p ∈ P, chomiczWeight d p.1 = chomiczWeight d p.2) ∧
  (∀ R : ChomiczFactorization → ChomiczFactorization → Prop,
    chomiczAdditiveCongruence R →
    (∀ p ∈ P, R p.1 p.2) →
    ∀ a b : ChomiczFactorization,
      chomiczWeight d a = chomiczWeight d b → R a b)

def chomiczMinimalPresentation (d : ChomiczFactorization)
    (P : Finset (ChomiczFactorization × ChomiczFactorization)) : Prop :=
  chomiczPresentation d P ∧
  ∀ Q : Finset (ChomiczFactorization × ChomiczFactorization),
    Q ⊆ P → Q ≠ P → ¬ chomiczPresentation d Q

def wishpool_target_prop : Prop :=
  ∀ d : ChomiczFactorization, chomiczEmbeddingDimensionFour d →
    ∀ P : Finset (ChomiczFactorization × ChomiczFactorization),
      chomiczMinimalPresentation d P →
      Set.ncard (chomiczPseudoFrobenius d) + 1 ≤ P.card
