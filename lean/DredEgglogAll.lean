/-
  DredEgglogAll.lean — Root umbrella module re-exporting all Pure-Init Lean 4.37.0
  formalization libraries (`DecrementalEgglog`, `OptimisticRollback`, `Spec.EclearSpec`,
  `EclearProofs`, `Spec.SlottedDRedSpec`, `SlottedDRed`, `Spec.IncrementalEclearSpec`,
  and `IncrementalEclearProofs`) so `leanexport` exports all 63 zero-axiom flagship
  theorems in a single pass across all 5 independent Palomar kernels.
-/
import DecrementalEgglog
import OptimisticRollback
import Spec.EclearSpec
import EclearProofs
import Spec.SlottedDRedSpec
import SlottedDRed
import Spec.IncrementalEclearSpec
import IncrementalEclearProofs
