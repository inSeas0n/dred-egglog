/-
  DredEgglogAll.lean — Root umbrella module re-exporting all Pure-Init Lean 4.37.0
  formalization libraries (`DecrementalEgglog`, `OptimisticRollback`, `Spec.EclearSpec`,
  and `EclearProofs`) so `leanexport` exports all 41 zero-axiom flagship theorems in a
  single pass across all 5 independent Palomar kernels.
-/
import DecrementalEgglog
import OptimisticRollback
import Spec.EclearSpec
import EclearProofs
