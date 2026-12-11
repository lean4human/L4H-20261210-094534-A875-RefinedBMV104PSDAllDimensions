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

theorem wishpool_solution : wishpool_target_prop := by
  intro d A B hA hB
  unfold bmv104MeanTrace
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1001)).2
  rw [mul_comm _ (1001 : ℝ)]
  simpa only [bmv104Words_eq, bmv104Eval_eq] using
    RefinedBMV.product_bound104 A B hA hB
