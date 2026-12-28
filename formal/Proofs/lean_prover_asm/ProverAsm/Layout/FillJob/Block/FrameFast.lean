module

public import ProverAsm.Layout.FillJob.Block.Shape
public import Elf.X64.Sym.Mem

/-!
# A leaf's writes in the frame: `Shape.frameOk`'s form for the kernel

`Shape.frameOk` searches a leaf's writes once for each byte of the live slots and of the buffer. `Shape.frameOkF` compares
each write's range with each of those ranges once. `Shape.frameOk_of_F` gives `frameOk` back.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Bus.X64.LayoutTables (untouched)

@[expose] public section

/-- No write of `ws` meets region `r`'s `[o, o + n)`. -/
def offWs (ws : List Write) (r o n : Nat) : Bool :=
  ws.all fun w => !Nat.beq w.r r || Nat.ble (w.off + w.n) o || Nat.ble (o + n) w.off

theorem untouched_of_offWs {S : SState} {r o n : Nat} (h : offWs S.mem r o n = true) : untouched S r o n = true := by
  have key : ∀ {ws : List Write}, offWs ws r o n = true → ∀ t < n, findWrite r (o + t) ws = none := by
    intro ws
    induction ws with
    | nil => exact fun _ _ _ => rfl
    | cons w ws ih =>
      intro h t ht
      simp only [offWs, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
      rw [findWrite_cons, ite_eq_right_iff.mpr fun hw => ?_]
      · exact ih h.2 t ht
      · exfalso
        rcases h.1 with (h1 | h1) | h1
        · rw [hw.1, Nat.beq_refl] at h1
          cases h1
        · omega
        · omega
  refine List.all_eq_true.mpr fun t ht => ?_
  rw [key h t (List.mem_range.mp ht)]
  rfl

/-- `Shape.frameOk`, each write's range compared with the live slots' and the buffer's. -/
def Shape.frameOkF (sh : Shape) (buf : Bool) (S : SState) : Bool :=
  writesWithin S [(0, 0, sh.fs)] && sh.keepR.all (fun q => offWs S.mem 0 q.1 q.2) &&
    (!buf || offWs S.mem 0 (sh.bufOff + 8) sh.bufSize)

theorem Shape.frameOk_of_F {sh : Shape} {buf : Bool} {S : SState} (h : sh.frameOkF buf S = true) :
    sh.frameOk buf S = true := by
  simp only [Shape.frameOkF, Shape.frameOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨h.1.1, fun q hq => untouched_of_offWs (h.1.2 q hq)⟩, h.2.imp_right untouched_of_offWs⟩

end

end ProverAsm.Layout.FillJob.Block
