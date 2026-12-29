module

public import ProverX64V3Clmul.Trace.Append.Body.XOpen
public import ProverX64V3Clmul.Trace.Append.Body.XRecd
public import ProverX64V3Clmul.Trace.Append.Body.XOwn
public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Heavy

/-!
# The `XOR` table's window: its certificate and its check (x86-64)

The window is from the opening store `movq $0, 256(%r13)` (block 54 directive 8, `AtXOpen`) to `drain`'s call (block 56 directive
4):

| block | code |
|---|---|
| 54 from 8, 55 | the opening; `lock incq (%r13)` (the generation); `movq 584(%r13), %rax` (`T`); `je .LBB507_89` (block 106: never, `T ≠ 0`); RBX `24 T`; `jne .LBB507_75` (always: `24 (T - 1) ≠ 0`) |
| 84, 85 | `.LBB507_75`: R14 the array (`576(%r13)`), RBX `24 (T - 1)`, R15 `syscall` (its GOT slot), R12 `0` |
| 86 | `.LBB507_76`: R12 `+ 24`; `je .LBB507_50` at the last worker |
| 87 to 91 | `.LBB507_77`: the flag (block 87 directive 1, the loop's cut), the `Once` word, the handle, `xchgl` of the parker word, the futex wake through R15 |
| 56 | `.LBB507_50`: RDI the pool, RBX the frame's word at `F + 8` (`movq 8(%rsp), %rbx`), `drain`'s call |

The site holds the pool in R13. It reads one word of its frame, `F + 8` (`rd = [8]`), and writes none (`wr = []`). The loop's register
R12 goes up by 24 in each round (`inc = [.r12]`).

`xcert`: the certificate; `xcert_check`: `Open.check` accepts it (`decide +kernel`); `xcert_bound`: its slots are in the frame
(`o + 8 ≤ 168`, for `XOwn.ownMap`). `xcert_fin`: the callee-saved registers at `drain`'s call, over the opening's values: R13 the
pool (`var 1`), RBX the frame's word at `F + 8` (`var 108`, own slot 8 at the opening).

`AtXOpen.slot8`: that word at the opening is `IN_TASK`'s address `C.it` (`TFrame.wtls` at the lock, `XHead.frame`; the lock, the
guard and the window do not write it, `XOpenSt.same`). `xopenCtx` (`XCert`) has `sl := fun _ ↦ 0`, so the check's value of the slot
(`var 108`, `Ctx.sl 8`) must be `C.it` there, not `0`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The `XOR` window's certificate**: `drain`'s call (block 56 directive 4), the read of a worker's flag (block 87 directive 1), R12 up by 24 each round, the frame's
word at `F + 8` read, none written, the labels. -/
def xcert : Open.Cert := ⟨b56Offset + 4, b87Offset + 1, [.r12], [8], [], [(".LRowSetAppend_89", b106Offset),
  (".LRowSetAppend_75", b84Offset), (".LRowSetAppend_76", b86Offset), (".LRowSetAppend_77", b87Offset),
  (".LRowSetAppend_50", b56Offset)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def xhead : Open.St := Open.cutOf xcert code 60 (b54Offset + 8) (Open.openSt .r13 [] xcert)

/-- The callee-saved registers at `drain`'s call. -/
def xfin : Open.Vals := Open.finalsOf xcert code 60 [] xhead

end

public section

/-- **The check accepts the `XOR` window.** -/
theorem xcert_check : Open.check xcert xfin code xhead 60 (b54Offset + 8) (Open.openSt .r13 [] xcert) = true := by decide +kernel

theorem xcert_fixed : xfin.fixed xcert = true := by decide +kernel

/-- At `drain`'s call: R13 the pool, RBX the frame's word at `F + 8`. -/
theorem xcert_fin : xfin.regs.lookup .r13 = some (.var 1) ∧ xfin.regs.lookup .rbx = some (.var 108) := by decide +kernel

/-- Its slots are in the frame. -/
theorem xcert_bound : ∀ off ∈ xcert.rd ++ xcert.wr, off + 8 ≤ 168 := by decide

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The frame's word at `F + 8` at the opening is `IN_TASK`'s address.** -/
theorem AtXOpen.slot8 {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtXOpen K0 rt S C m o) :
    WordAt o.data.dmem (slot C.F 8) 8 C.it.toNat := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, -, -, hT, r, x⟩ := ho
  have hF : FrameFit S C.F := h.toAppendCallPre.frameFit
  have E := h.entry hT .xor
  have PP := h.pool hT
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (h.toAppendCallPre.low_scr hl)
  refine r.frame.wtls.of_agree fun i hi ↦ x.same _ fun hw ↦ ?_
  have hl : low C.F S (slot C.F 8 + BitVec.ofNat 64 i) := slot_range_low hF (o := 8) (n := 8) (by omega) (inRange_off0 hi (by decide))
  rcases hw with hw | hw | hw
  · refine poolLow _ ⟨hT, .inl ?_⟩ hl
    unfold InRange poolDispatchLock ProverAsm.Runtime.poolBytes at *
    have := (PoolAt.bytes PP.pool).2
    unfold NoWrap ProverAsm.Runtime.poolBytes at this
    bv_omega
  · have := hF.lo
    have := hF.hi
    unfold slot InRange at hw
    bv_omega
  · exact poolLow _ ⟨hT, .inl hw.win.pool.1⟩ hl

/-- **`Open.Mem.map` at the opening, all six zones**, for the `XOR` site's context on this certificate: `AtXOpen.cert` (`pool`,
`arr`, `stk`, `got`), `AtXOpen.recdMap` (`recd`) and `AtXOpen.ownMap` (`own`, with `xcert_bound`). The four equalities of the
context hold by `rfl` in `XCert`, which does not expose `xopenCtx`. -/
theorem AtXOpen.mapAll {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    (hT : (xopenCtx C Sd xcert C.σ.thr o.data).T = C.T) (hthr : (xopenCtx C Sd xcert C.σ.thr o.data).thr = C.σ.thr)
    (hF : (xopenCtx C Sd xcert C.σ.thr o.data).F = C.F) (hC : (xopenCtx C Sd xcert C.σ.thr o.data).C = xcert) :
    ∀ z q, (xopenCtx C Sd xcert C.σ.thr o.data).In z q → (o.data.dmem.get? q).isSome := by
  have hc := (AtXOpen.cert h xcert ho).2.2.2.2.2.2.2.1
  intro z q hq
  by_cases hr : z = .recd
  · subst hr
    exact AtXOpen.recdMap h ho hT hthr q hq
  by_cases hw : z = .own
  · subst hw
    exact AtXOpen.ownMap h ho hF (by rw [hC]; exact xcert_bound) q hq
  exact hc z q hr hw hq

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xcert_check
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXOpen.slot8
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXOpen.mapAll
