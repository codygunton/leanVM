import ProverX64V3Clmul.Runtime.Threads.Pool.Off

/-!
# The loop's fixed registers and frame words (threads, step 2)

Between the spin's head (55) and the join's failure branch (210) a worker's loop writes no RBX, no RBP and no frame
word at `16(%rsp)` or `56(%rsp)`, and sets no DF; it writes `64(%rsp)` only at 55 (`movq %r13, 64(%rsp)`), and R13
only before 55 (`movq %r12, %r13`). So those values are the loop's entry values at every place of it, and from 56 to
69 the word at `64(%rsp)` is R13. `ParkAt` (PoolOff's parking, `Pool/Off.lean`) asks exactly these at 69, beside
`WReg`'s RSP and R14.

- `WRegs` (`Pool/SegsR.lean`): RBX and RBP the addresses of `syscall` and `__errno_location`, DF clear, the words at
  `sp + 16` and `sp + 56` the loop's `cura` and `q56` on the view;
- `parkAt_of`: at 69 (`WReg`), `WRegs` and the word at `sp + 64` being R13 give `ParkAt`; `offFrom_parkAt`: every
  parking a path not walked starts from (`OffFrom`) is there;
- `wregs_drain`: `drain` keeps RBX and RBP (callee-saved) and clears DF (`EndsAt`), the two words given;
- `wregs_back`: where the parking path comes back (PoolOff's `ParkBackAt`, at 66 or 195), `WRegs` holds again with
  the parking's `cura`, `q56`, and the word at `sp + 64` is R13 as at the parking.

`WPos` (`Pool/Position.lean`) carries `WRegs` through the loop's places; `WorkerHyp.off` gives it back where a path
not walked comes back (from a parking: `wregs_back`; from the start: `StartOff`, PoolOff's).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool

/-- **At the parking (69), `WRegs` and the word at `sp + 64` being R13 are `ParkAt`.** -/
theorem parkAt_of [Host] {k : Nat} {sp p cura q56 : BitVec 64} {st : MachineState} {d : DataMem}
    (hw : WReg k sp p 69 st) (hr : WRegs sp cura q56 st d)
    (h64 : WordAt d (sp + 64#64) 8 (reg st.data .r13).toNat) : ParkAt k sp p cura q56 st d :=
  ⟨hw.1, hw.2.1, hw.2.2, hr.1, hr.2.1, h64, hr.2.2.2.1, hr.2.2.2.2, hr.2.2.1⟩

/-- **Every parking a path not walked starts from is where `ParkAt` holds** (`OffFrom`, not the run's start). -/
theorem offFrom_parkAt [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {k : Nat}
    {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {Bo : BitVec 64 → Prop} {i n₀ : Nat}
    (h : OffFrom k r p sp cura q56 cv Bo i n₀)
    (hn : n₀ ≠ 0) :
    ∃ t, (r.s n₀).thr i = some t ∧ ParkAt k sp p cura q56 t.st ((r.s n₀).view (arch lib Call Spawn) i) := by
  rcases h with h | ⟨t, ht, hw, hr, h64, -, -⟩
  · exact absurd h.1 hn
  · exact ⟨t, ht, parkAt_of hw hr h64⟩

/-- **`drain` keeps the fixed registers**: entered in a state whose registers are `x`'s, with `WRegs`, at its return
(`EndsAt`, not at a stop) RBX and RBP are as at the entry (callee-saved) and DF is clear; the two frame words are
what the view holds there (`h16`, `h56`: `drain` writes below the loop's frame, the others not in it). -/
theorem wregs_drain [Host] {sp cura q56 : BitVec 64} {st₀ : MachineState} {d₀ : DataMem} {x : MachineData}
    (hw : WRegs sp cura q56 st₀ d₀) (hx : st₀.data.regs = x.regs) {J : DataMem → Prop} {t : Thr MachineState}
    {d : DataMem} (hend : DrainWalk.EndsAt x J AtStop t d) (hns : ¬ AtStop t.st)
    (h16 : WordAt d (sp + 16#64) 8 cura.toNat) (h56 : WordAt d (sp + 56#64) 8 q56.toNat) :
    WRegs sp cura q56 t.st d := by
  rcases hend with ⟨-, -, h3, h4, -⟩ | hs
  · refine ⟨?_, ?_, h4, h16, h56⟩
    · rw [h3 .rbx (by decide), ← hw.1]; exact congrArg (·.get64 .rbx) hx.symm
    · rw [h3 .rbp (by decide), ← hw.2.1]; exact congrArg (·.get64 .rbp) hx.symm
  · exact absurd hs hns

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

/-- **PoolJoins' `ParkBack` from PoolOff's `park_back`**: at each parking (69) where `ParkAt` holds (`OffFrom`'s
second case: `WReg`, `WRegs`, `W64`), the worker runs and the parking path's premises hold (`ParkHyp` with bytes `Fp`
holding the generation, the parking's data the loop's RSP, the pool, `cura`, `q56` and R13 there): `OffHyp.park`'s
shape, so one premise serves `WorkerHyp.off` and this (`parkBack_of_off`). -/
theorem parkBack_of {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {T i N : Nat}
    (hH : ∀ n₀ t₀, n₀ < N → (r.s n₀).thr i = some t₀ →
      ParkAt k sp p cura q56 t₀.st ((r.s n₀).view (arch lib Call Spawn) i) → XAt r i cura cv n₀ → t₀.mode = .run ∧
      ∃ rt cur wp off Fp, ParkHyp Call k r i ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩ rt cur wp t₀.tb off Fp n₀ T N ∧
        ∀ q, InRange p 8 q → Fp q) :
    ParkBack k r p sp cura q56 cv T i N := by
  intro n₀ t₀ ht hw hR h64 hX m hm _ hst hbk hN hmN
  obtain ⟨hr, rt, cur, wp, off, Fp, H, hG⟩ := hH n₀ t₀ (by omega) ht (parkAt_of hw hR h64) hX
  have hb := park_back H hG ht hr rfl (parkAt_of hw hR h64) rfl m hm hst hbk hN hmN
  refine ⟨hb.1, fun hB ↦ ?_⟩
  obtain ⟨t, ht', -, -, -, -, -, -, h13, -, -, -, h195⟩ := hb.2 hB
  exact ⟨t, ht', h13, h195⟩

end

end ProverAsm.Threads.Pool
