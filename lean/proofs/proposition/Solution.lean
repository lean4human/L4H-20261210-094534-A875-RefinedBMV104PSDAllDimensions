-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Quantum.Analysis.RefinedBMV.TenFour

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem bmv104Words_eq (a b : ℕ) :
    bmv104Words a b = RefinedBMV.balancedWords a b := by
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => simp only [bmv104Words, RefinedBMV.balancedWords]
    | succ b ih => simp only [bmv104Words, RefinedBMV.balancedWords, ih]
  | succ a ihA =>
    induction b with
    | zero => simp only [bmv104Words, RefinedBMV.balancedWords, ihA]
    | succ b ihB => simp only [bmv104Words, RefinedBMV.balancedWords, ihA, ihB]

private theorem bmv104Eval_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (w : List Bool) :
    bmv104Eval A B w = RefinedBMV.evalWord A B w := by
  induction w with
  | nil => simp only [bmv104Eval, RefinedBMV.evalWord]
  | cons letter w ih =>
    cases letter <;> simp only [bmv104Eval, RefinedBMV.evalWord, ih]

-- Keep the word counts symbolic while proving the trace-sum equality.
private theorem bmv104TraceSum_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (a b : ℕ) :
    ((bmv104Words a b).map fun w => (Matrix.trace (bmv104Eval A B w)).re).sum =
      ((RefinedBMV.balancedWords a b).map
        fun w => (Matrix.trace (RefinedBMV.evalWord A B w)).re).sum := by
  have trace_eq :
      (fun w => (Matrix.trace (bmv104Eval A B w)).re) =
        (fun w => (Matrix.trace (RefinedBMV.evalWord A B w)).re) :=
    funext fun w =>
      congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (Matrix.trace M).re) (bmv104Eval_eq A B w)
  rw [bmv104Words_eq a b, trace_eq]

theorem wishpool_solution : wishpool_target_prop := by
  intro d A B hA hB
  unfold bmv104MeanTrace
  refine (le_div_iff₀ (by norm_num : (0 : ℝ) < 1001)).2 ?_
  exact (mul_comm _ (1001 : ℝ)).le.trans
    ((RefinedBMV.product_bound104 A B hA hB).trans (bmv104TraceSum_eq A B 10 4).symm.le)
