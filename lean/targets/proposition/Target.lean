import Mathlib

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/- The two word helpers are adapted from TrureTuring (Apache-2.0),
D5/S3/Quantum/Analysis/RefinedBMVWords.lean at 1161e97e2525bf5f234321685d4420c8c52f30a4. -/

/-- List all ordered words with the requested counts of the first and second letters. -/
def bmv104Words : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]]
  | 0, b + 1 => (bmv104Words 0 b).map (false :: ·)
  | a + 1, 0 => (bmv104Words a 0).map (true :: ·)
  | a + 1, b + 1 =>
    (bmv104Words a (b + 1)).map (true :: ·) ++
      (bmv104Words (a + 1) b).map (false :: ·)

/-- Evaluate a word as an ordered product, using true for A and false for B. -/
noncomputable def bmv104Eval {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    List Bool → Matrix (Fin d) (Fin d) ℂ
  | [] => 1
  | true :: w => A * bmv104Eval A B w
  | false :: w => B * bmv104Eval A B w

/-- The mean real trace of the 1001 words with ten copies of A and four of B. -/
noncomputable def bmv104MeanTrace {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((bmv104Words 10 4).map fun w => (Matrix.trace (bmv104Eval A B w)).re).sum / 1001

/-- The product trace lower comparison at bidegree (10,4) in every finite size. -/
def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ),
    A.PosSemidef → B.PosSemidef →
      (Matrix.trace ((A ^ (10 / 4 : ℝ) * B) ^ (4 : ℕ))).re ≤ bmv104MeanTrace A B
