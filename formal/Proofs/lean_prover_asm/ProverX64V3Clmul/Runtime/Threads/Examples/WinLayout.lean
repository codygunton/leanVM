import ProverX64V3Clmul.Runtime.Threads.Examples.ParkedRun
import ProverX64V3Clmul.Runtime.Threads.Examples.WindowEx

/-!
# The window example's layout, two threads (threads, the examples)

The pool at `0x40000000`, its workers' array at `0x41000000`, two threads: thread 1 (the worker) with its stack at
`0x60100000`, its block of thread-local storage at `0x70010000`, its `Thread` at `0x50000100`; every other thread
number the same places of thread 0 (`0x60000000`, `0x70000000`, `0x50000000`), so the layout's clauses over all
thread numbers are about two places each. Blocks of `0x10000` bytes, `errno` `0x20000` past a block. The worker
enters its start with RSP `wsp0 1`, its loop's RSP 16-aligned; its number `1` (`q56 = 3`).

- `wCyc`: the futex cycle's data at this layout (`Examples/FutexCycle.lean`), the remembered generation `0`;
- `wLay0`: `ParkLay0` of it;
- `wPoolApart`, `wxF`, `wbog`: `WinSetup`'s layout fields (`hPA`, `xF`, `bog`).

Only `CURRENT`'s `@DTPOFF` is the host's: each fact that needs it takes `CurIn (addrOf currentDtpoffLabel)`, its 8
bytes in the first 4096 of a block that starts at the thread's `tb` (`ThreadsAt`'s `tb = (L.tls i).1`). At the
recorded host every `@DTPOFF` is negative (the block ends at `tb`), so `CurIn` is false there; when `ThreadsAt`
takes the block's end, `CurIn` becomes `8 ≤ -co ≤ size` and the facts below follow it.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool

/-- **The example's layout**: two threads; every thread number but 1 at thread 0's places. -/
def wL : PoolLayout where
  p := 0x40000000#64
  wp := 0x41000000#64
  T := 2
  tls i := if i = 1 then (0x70010000#64, 0x10000) else (0x70000000#64, 0x10000)
  stack i := if i = 1 then (0x60100000#64, 0x100000) else (0x60000000#64, 0x100000)
  record i := if i = 1 then 0x50000100#64 else 0x50000000#64
  tp i := if i = 1 then 0x72010000#64 else 0x72000000#64
  errnoOff := 0x20000#64
  statics _ := False

/-- The RSP each thread enters its start with: its loop's RSP (`- 376`) is 16-aligned. -/
def wsp0 (i : Nat) : BitVec 64 := (wL.stack i).1 + 0x80178#64

/-- The workers' numbers. -/
def wnum (i : Nat) : Nat := i

/-- The starts' boxes (no start in the window). -/
def wbox (_ : Nat) : BitVec 64 := 0x73000000#64

/-- **`CURRENT`'s 8 bytes in a thread's block** at the `@DTPOFF` `co`, the block starting at `tb` with at least
4096 bytes. -/
abbrev CurIn (co : BitVec 64) : Prop := co.toNat + 8 ≤ 4096

section
variable [Host]

/-- `CURRENT` in thread `i`'s block. -/
abbrev wcura (i : Nat) : BitVec 64 := Start.blockOf (wL.tls i).1 (addrOf currentDtpoffLabel)

/-- Thread `i`'s parking data, the remembered generation `w64`. -/
def wpf (i : Nat) (w64 : BitVec 64) : PF := ⟨wsp0 i - 376#64, wL.p, wcura i, BitVec.ofNat 64 (3 * wnum i), w64⟩

/-- Worker `j`'s `Bo`: its parking path's writes beyond its frame (no start in the window). -/
def wBo (rt : Runtime) (j : Nat) (q : BitVec 64) : Prop :=
  ParkWr (wpf j 0#64) rt (wL.record j) wL.wp (wL.tls j).1 wL.errnoOff q

/-- **The futex cycle's data** at the layout: the loop at `k`, worker 1, the runtime `rt`, the library's state
`g0`. -/
def wCyc {G : Type} (k : Nat) (rt : Runtime) (g0 : G) : Cyc G :=
  ⟨k, wpf 1 0#64, wL.record 1, (wL.tls 1).1, wL.errnoOff, rt, 1, g0⟩

omit [Host] in
theorem wT : wL.T = 2 := rfl

omit [Host] in
theorem worker_one {j : Nat} (h1 : 1 ≤ j) (h2 : j < wL.T) : j = 1 := by rw [wT] at h2; omega

/-- **`WinSetup.xF`**: `CURRENT` and the count off the worker's loop frame and the pool's two words. -/
theorem wxF (hco : CurIn (addrOf currentDtpoffLabel)) :
    ∀ j, 1 ≤ j → j < wL.T →
      ∀ q, XB (Start.blockOf (wL.tls j).1 (addrOf currentDtpoffLabel)) (wL.record j + 16#64) q →
        ¬ InRange (wframe (wsp0 j - 376#64)) 80 q ∧ ¬ WordByte wL.p q := by
  unfold CurIn at hco
  intro j h1 h2 q hq
  obtain rfl := worker_one h1 h2
  simp only [XB, Start.blockOf, wL, wsp0, ite_true, WordByte, entryAt, exitedAt, InRange, wframe] at hq ⊢
  generalize addrOf currentDtpoffLabel = co at hco hq
  rcases hq with hq | hq <;> refine ⟨?_, ?_⟩ <;> try (rintro (h | h))
  all_goals bv_omega

/-- **`WinSetup.bog`**: the worker's parking writes are off the generation. -/
theorem wbog (rt : Runtime) (hb0 : rt.budget = 0) :
    ∀ j q, 1 ≤ j → j < wL.T → wBo rt j q → ¬ GenByte wL.p q := by
  intro j q h1 h2 hq
  obtain rfl := worker_one h1 h2
  simp only [wBo, ParkWr, wpf, wnum, wL, wsp0, ite_true, GenByte, InRange, hb0, wframe] at hq ⊢
  rcases hq with h | h | h | h | h <;> bv_omega

/-- **`WinSetup.hPA`**: the worker's own bytes apart from every other thread's places. -/
theorem wPoolApart (rt : Runtime) (hb0 : rt.budget = 0) (hco : CurIn (addrOf currentDtpoffLabel)) :
    PoolApart wL wL.p (fun j ↦ wsp0 j - 376#64) (wBo rt) (fun _ _ ↦ False) (fun j ↦ wL.record j) wbox := by
  unfold CurIn at hco
  have key : ∀ i j, j ≠ i → 1 ≤ j → j < wL.T → ∀ (a : BitVec 64) (n : Nat),
      ((0x40000240 ≤ a.toNat ∧ a.toNat + n ≤ 0x40000248) ∨ (0x50000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x50000008) ∨
        (0x60000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x60100000) ∨
        (0x70000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x70010000) ∨ (0x72000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x73000018)) →
      ∀ q, InRange a n q → ¬ WorkerOwn wL.p (wsp0 j - 376#64) (wBo rt j) q := by
    intro i j _ h1 h2 a n ha q hq hw
    obtain rfl := worker_one h1 h2
    simp only [WorkerOwn, wBo, ParkWr, wpf, wnum, wL, wsp0, ite_true, InRange, hb0, wframe, entryAt, exitedAt] at hq hw
    rcases hw with h | (h | h | h | h | h) | h | h <;> bv_omega
  refine ⟨fun i j hji h1 h2 q hq ↦ ?_, fun i j hji h1 h2 q hq ↦ ?_, fun j h1 h2 q hq ↦ ?_,
    fun i j hji h1 h2 q hq ↦ ?_, fun i j hji h1 h2 q hq ↦ ?_⟩
  · obtain rfl := worker_one h1 h2
    have hi : i ≠ 1 := fun h ↦ hji h.symm
    rcases hq with (hq | hq) | hq
    · exact hq.elim
    · refine key i 1 hji h1 h2 (wL.record i) 8 ?_ q hq
      simp only [wL, hi, ite_false]; decide
    · exact key i 1 hji h1 h2 (wbox i) 24 (by simp only [wbox]; decide) q hq
  · obtain rfl := worker_one h1 h2
    have hi : i ≠ 1 := fun h ↦ hji h.symm
    refine key i 1 hji h1 h2 _ _ ?_ q hq
    simp only [wL, hi, ite_false]; decide
  · obtain rfl := worker_one h1 h2
    exact key 0 1 (by decide) h1 h2 _ 8 (by simp only [wL]; decide) q hq
  · obtain rfl := worker_one h1 h2
    have hi : i ≠ 1 := fun h ↦ hji h.symm
    refine key i 1 hji h1 h2 _ 8 ?_ q hq
    simp only [wL, hi, ite_false]; decide
  · obtain rfl := worker_one h1 h2
    have hi : i ≠ 1 := fun h ↦ hji h.symm
    refine key i 1 hji h1 h2 _ 8 ?_ q hq
    simp only [Start.blockOf, wL, hi, ite_false]
    generalize addrOf currentDtpoffLabel = co at hco
    right; right; right; left
    constructor <;> bv_omega

theorem wLay0 {G : Type} (k : Nat) (rt : Runtime) (g0 : G) : ParkLay0 (wCyc k rt g0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Cyc.pk, wCyc, wpf, wsp0, wL, wframe, ite_true] <;> decide

end

end ProverAsm.Threads.Examples
