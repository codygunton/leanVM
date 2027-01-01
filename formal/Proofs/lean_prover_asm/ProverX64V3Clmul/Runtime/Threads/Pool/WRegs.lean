import ProverX64V3Clmul.Runtime.Threads.Pool.Off

/-!
# The loop's fixed registers and frame words (threads, step 2)

Between the spin's head (55) and the join's failure branch (210) a worker's loop writes no RBX, no RBP and no frame
word at `16(%rsp)` or `56(%rsp)`, and sets no DF; it writes `64(%rsp)` only at 55 (`movq %r13, 64(%rsp)`), and R13
only before 55 (`movq %r12, %r13`). So those values are the loop's entry values at every place of it, and from 56 to
69 the word at `64(%rsp)` is R13. `ParkAt` (PoolOff's parking, `Pool/Off.lean`) asks exactly these at 69, beside
`WReg`'s RSP and R14.

- `WRegs`: RBX and RBP the addresses of `syscall` and `__errno_location`, DF clear, the words at `sp + 16` and
  `sp + 56` the loop's `cura` and `q56` on the view;
- `parkAt_of`: at 69 (`WReg`), `WRegs` and the word at `sp + 64` being R13 give `ParkAt`;
- `wregs_back`: where the parking path comes back (PoolOff's `ParkBackAt`, at 66 or 195), `WRegs` holds again with
  the parking's `cura`, `q56`, and the word at `sp + 64` is R13 as at the parking.

What stays (HANDOFF): carry `WRegs` in `WPos`'s places (the walks' leaves keep RBX, RBP, DF and the two words;
`drain` keeps RBX and RBP, callee-saved, DF by `EndsAt`, the two words off its footprint; the paths not walked by
`wregs_back`), from the start (`StartOff`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool

/-- **The loop's fixed registers and frame words** at `st` on the view `d`, the loop's RSP `sp`: RBX and RBP the
addresses of `syscall` and `__errno_location`, DF clear, the words at `sp + 16` and `sp + 56` `cura` and `q56`. -/
def WRegs [Kraken.Labels] (sp cura q56 : BitVec 64) (st : MachineState) (d : DataMem) : Prop :=
  reg st.data .rbx = (Kraken.label! "syscall").toBitVec ∧
    reg st.data .rbp = (Kraken.label! "__errno_location").toBitVec ∧ st.data.df = false ∧
    WordAt d (sp + 16#64) 8 cura.toNat ∧ WordAt d (sp + 56#64) 8 q56.toNat

/-- **At the parking (69), `WRegs` and the word at `sp + 64` being R13 are `ParkAt`.** -/
theorem parkAt_of [Host] {k : Nat} {sp p cura q56 : BitVec 64} {st : MachineState} {d : DataMem}
    (hw : WReg k sp p 69 st) (hr : WRegs sp cura q56 st d)
    (h64 : WordAt d (sp + 64#64) 8 (reg st.data .r13).toNat) : ParkAt k sp p cura q56 st d :=
  ⟨hw.1, hw.2.1, hw.2.2, hr.1, hr.2.1, h64, hr.2.2.2.1, hr.2.2.2.2, hr.2.2.1⟩

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **Back from the parking path, `WRegs` holds again**: where `ParkBackAt` comes back at `m + 1` (66 or 195), the
worker runs with the loop's RSP and the pool in R14, `WRegs` of the parking's `cura` and `q56` on its view, and the word
at `sp + 64` R13 as at the parking (`t₀`). -/
theorem wregs_back {k : Nat} {r : Run (arch lib Call Spawn)} {f : PF} {i n₀ m : Nat} {t₀ : Thr MachineState}
    (h : ParkBackAt k r f i n₀ t₀ m) (hb : Back k r i (m + 1)) :
    ∃ t, (r.s (m + 1)).thr i = some t ∧ t.mode = .run ∧ rspOf t.st.data = f.sp ∧ reg t.st.data .r14 = f.p ∧
      WRegs f.sp f.cura f.q56 t.st ((r.s (m + 1)).view (arch lib Call Spawn) i) ∧
      reg t.st.data .r13 = reg t₀.st.data .r13 ∧
      WordAt ((r.s (m + 1)).view (arch lib Call Spawn) i) (f.sp + 64#64) 8 (reg t.st.data .r13).toNat := by
  obtain ⟨t, ht, hr, hsp, h14, hbx, hbp, hdf, h13, h16, h56, h64, -⟩ := h.2 hb
  exact ⟨t, ht, hr, hsp, h14, ⟨hbx, hbp, hdf, h16, h56⟩, h13, h13 ▸ h64⟩

end

end ProverAsm.Threads.Pool
