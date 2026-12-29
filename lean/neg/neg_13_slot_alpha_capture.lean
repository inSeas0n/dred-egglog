/-
  neg_13_slot_alpha_capture.lean — Failing Negative Control #13
  (Slotted DRed M03 Bound-Slot Alpha-Capture Violation).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: models BugInjection Mutant M03 (`renameSlotMutantM03`), which
  omits binder freshness checking when renaming free slot `0 ↦ 1` inside
  `witnessCaptureTerm = λ 1. app(7, slot 0, slot 1)`, and attempts to certify
  `effSupport (renameSlotMutantM03 witnessCaptureTerm 0 1) = replaceSlot (effSupport witnessCaptureTerm) 0 1`.
  Fails closed in the Lean 4.37.0 kernel because binder `1` captures the renamed
  slot, collapsing `effSupport` to `[]` instead of `[1]`.
-/
import Spec.SlottedDRedSpec
import SlottedDRed

open Spec.SlottedDRedSpec

namespace Neg13SlotAlphaCapture

theorem mutant_m03_alpha_capture_no_capture_must_fail :
    effSupport (renameSlotMutantM03 witnessCaptureTerm 0 1) =
      replaceSlot (effSupport witnessCaptureTerm) 0 1 := by
  decide

end Neg13SlotAlphaCapture
