import ProverX64V3Clmul.Runtime.Threads.Examples.FutexCycle
import ProverX64V3Clmul.Runtime.Threads.Examples.MemOf

/-!
# A run with a worker parked for ever (threads, the examples)

The futex cycle's start (`Examples/FutexCycle.lean`) at a state we write down: worker `c.i` asleep at the futex call
on its parker's word, its registers `wRegs`, its loop frame `frameB` (the call's return address, the seventh
argument's `PARKED`, `CURRENT`'s address, `q56`, the remembered generation) and its parker's word `PARKED` laid over
any memory `d` (`wMem`), thread 0 any thread `t0`, no other thread, every buffer empty (`parkS`). `parked_run`: a run
from it in which only the worker moves, each state in the cycle's invariant.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool

section
variable [Host] {G : Type}

/-- Byte `j` of the parked worker's frame, the 80 bytes at `wframe sp`. -/
def frameB (c : Cyc G) (j : Nat) : UInt8 :=
  if j < 8 then byteOf (Host.addrOf (c.k + 174)).toBitVec.toNat j
  else if j < 12 then 0xff
  else if 24 ≤ j ∧ j < 32 then byteOf c.f.cura.toNat (j - 24)
  else if 64 ≤ j ∧ j < 72 then byteOf c.f.q56.toNat (j - 64)
  else if 72 ≤ j then byteOf c.f.w64.toNat (j - 72)
  else 0

/-- The parked worker's memory over `d`: its frame, its parker's word `PARKED`. -/
def wMem (c : Cyc G) (d : DataMem) : DataMem :=
  fillW (wframe c.f.sp) (frameB c) 80 (fillW c.pk (byteOf 4294967295) 4 d)

/-- The parked worker's registers at the futex call. -/
def wRegs (c : Cyc G) : Reg64s :=
  ((((((((((({} : Reg64s).set64 .rsp (c.f.sp - 8#64)).set64 .r14 c.f.p).set64 .rbx
    (Kraken.label! "syscall").toBitVec).set64 .rbp (Kraken.label! "__errno_location").toBitVec).set64 .r12
    c.cur).set64 .r13 c.pk).set64 .rdi 202#64).set64 .rdx 137#64).set64 .rsi c.pk).set64 .r8 0#64).set64 .rcx
    4294967295#64

/-- The parked worker's state at the futex call. -/
def wSt (c : Cyc G) : MachineState := ⟨{ regs := wRegs c }, Kraken.label! "syscall"⟩

/-- **The start**: thread 0 `t0`, the worker `c.i` asleep at the futex call on its parker's word, no other thread,
every buffer empty, memory `wMem c d`, the library's state `c.g0`. -/
def parkS (c : Cyc G) (t0 : Thr MachineState) (d : DataMem) : Sys MachineState DataMem Ent G :=
  ⟨wMem c d, fun j ↦ if j = 0 then some t0 else if j = c.i then some ⟨wSt c, c.tb, .asleep c.pk⟩ else none,
    fun _ ↦ [], c.g0⟩

/-- The layout the start asks: the frame not wrapping, apart from the parker's word, which does not wrap. -/
structure ParkLay0 (c : Cyc G) : Prop where
  nwF : (wframe c.f.sp).toNat + 80 ≤ 2 ^ 64
  nwPk : c.pk.toNat + 4 ≤ 2 ^ 64
  apPk : (wframe c.f.sp).toNat + 80 ≤ c.pk.toNat ∨ c.pk.toNat + 4 ≤ (wframe c.f.sp).toNat
  alPk : c.pk.toNat % 4 = 0

theorem frame_at (c : Cyc G) (d : DataMem) {j : Nat} (hj : j < 80) :
    (wMem c d).get? (wframe c.f.sp + BitVec.ofNat 64 j) = some (frameB c j) :=
  fillW_at _ (by decide) hj

theorem pk_at (c : Cyc G) (d : DataMem) (Y : ParkLay0 c) {j : Nat} (hj : j < 4) :
    (wMem c d).get? (c.pk + BitVec.ofNat 64 j) = some (byteOf 4294967295 j) := by
  have h : ¬ (c.pk + BitVec.ofNat 64 j - wframe c.f.sp).toNat < 80 := by
    have := Y.apPk; have := Y.nwPk; have := Y.nwF
    simp only [wframe] at *
    bv_omega
  unfold wMem
  rw [fillW_get _ _ _ 80 (by decide)]
  simp only [h, ite_false]
  exact fillW_at _ (by decide) hj

/-- A word of the frame at offset `o`, from its bytes. -/
theorem frame_word (c : Cyc G) (d : DataMem) {o v : Nat} (ho : o + 8 ≤ 80) (hv : v < 2 ^ 64)
    (hb : ∀ i < 8, frameB c (o + i) = byteOf v i) : WordAt (wMem c d) (wframe c.f.sp + BitVec.ofNat 64 o) 8 v := by
  have := wordAt_of_bytes (d := wMem c d) (a := wframe c.f.sp + BitVec.ofNat 64 o) (v := v) (n := 8) fun i hi ↦ by
    rw [show wframe c.f.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i = wframe c.f.sp + BitVec.ofNat 64 (o + i) by
      rw [BitVec.add_assoc, BitVec.ofNat_add], frame_at c d (by omega), hb i hi]
  rwa [Nat.mod_eq_of_lt (by simpa using hv)] at this

/-- **The parked worker is at the futex call, waiting for `PARKED`** (`FutV`). -/
theorem wSt_futV (c : Cyc G) (d : DataMem) (Y : ParkLay0 c) : c.FutV (view (wSt c) (wMem c d)) := by
  have hnf := Y.nwF
  have hfr : Mapped (wMem c d) (wframe c.f.sp) 80 := fun j hj ↦ by rw [frame_at c d hj]; rfl
  have hrsp : rspOf (view (wSt c) (wMem c d)).data = wframe c.f.sp := rfl
  have hret : retOf (view (wSt c) (wMem c d)).data = Host.addrOf (c.k + 174) := by
    have hw := frame_word c d (o := 0) (by decide) (Host.addrOf (c.k + 174)).toBitVec.isLt
      fun i hi ↦ by simp [frameB, hi]
    rw [show wframe c.f.sp + BitVec.ofNat 64 0 = wframe c.f.sp by simp] at hw
    rw [LibcWitness.retOf_word (x := (Host.addrOf (c.k + 174)).toBitVec) (by rw [hrsp]; exact hw)]
    rfl
  have hfw : FW c.f (wMem c d) := by
    refine ⟨?_, ?_, ?_⟩
    · have := frame_word c d (o := 24) (by decide) c.f.cura.isLt fun i hi ↦ by
        simp only [frameB]; split_ifs <;> first | (exfalso; omega) | (congr 1; omega)
      rwa [show wframe c.f.sp + BitVec.ofNat 64 24 = c.f.sp + 16#64 by simp only [wframe]; bv_omega] at this
    · have := frame_word c d (o := 64) (by decide) c.f.q56.isLt fun i hi ↦ by
        simp only [frameB]; split_ifs <;> first | (exfalso; omega) | (congr 1; omega)
      rwa [show wframe c.f.sp + BitVec.ofNat 64 64 = c.f.sp + 56#64 by simp only [wframe]; bv_omega] at this
    · have := frame_word c d (o := 72) (by decide) c.f.w64.isLt fun i hi ↦ by
        simp only [frameB]; split_ifs <;> first | (exfalso; omega) | (congr 1; omega)
      rwa [show wframe c.f.sp + BitVec.ofNat 64 72 = c.f.sp + 64#64 by simp only [wframe]; bv_omega] at this
  have hpk : PK c.f (view (wSt c) (wMem c d)) := ⟨rfl, rfl, rfl, rfl, hfr, hfw⟩
  refine ⟨⟨⟨rfl, hret, rfl, hfr⟩, hpk, rfl, rfl, ⟨rfl, rfl, Y.alPk, rfl, fun j hj ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩, rfl, rfl⟩
  · rw [hrsp, show wframe c.f.sp + 8#64 + BitVec.ofNat 64 j = wframe c.f.sp + BitVec.ofNat 64 (8 + j) by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add]]
    exact hfr _ (by omega)
  · show (wMem c d).get? (wframe c.f.sp + 8#64 + BitVec.ofNat 64 j) = _
    rw [show wframe c.f.sp + 8#64 + BitVec.ofNat 64 j = wframe c.f.sp + BitVec.ofNat 64 (8 + j) by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add],
      frame_at c d (by omega)]
    simp [frameB, show ¬ 8 + j < 8 by omega, show 8 + j < 12 by omega]
  · show (wMem c d).get? (wframe c.f.sp + 32#64) = some 0
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, frame_at c d (by decide)]
    rfl

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The cycle's premises at the start's memory**, from the library's, the loop's placement and the layout, the
runtime with no stack budget (the futex call is one step of the library and the pinned code gives it none). -/
theorem cycHyp_of (c : Cyc G) (d : DataMem) (Y : ParkLay0 c) (hT : TextOk lib)
    (hp : Placed Closure0Closure1Closure12.code c.k) (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (FC : FutexCalls c.rt Call c.off)
    (hok : Call.ok c.g0) (hown : ∀ q, ¬ Call.own c.g0 q) (hal : c.f.sp.toNat % 16 = 0) (hb0 : c.rt.budget = 0) :
    CycHyp lib Call Spawn c (wMem c d) where
  hT := hT
  hp := hp
  hsys := hsys
  hsp := hsp
  FC := FC
  ok := hok
  own := hown
  nwF := Y.nwF
  al := hal
  nb := by rw [hb0]; exact Nat.zero_le _
  stk := by rw [hb0]; exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  mapPk := fun j hj ↦ by rw [pk_at c d Y hj]; rfl
  wordPk := by
    have := wordAt_of_bytes (d := wMem c d) (a := c.pk) (v := 4294967295) (n := 4) fun i hi ↦ pk_at c d Y hi
    exact this.2
  nwPk := Y.nwPk
  apPk := Y.apPk
  alPk := Y.alPk

/-- **A run with the worker parked for ever**: from `parkS`, only the worker moves (its futex cycle), each state in
the cycle's invariant; thread 0 stays `t0`, with an empty buffer. -/
theorem parked_run (c : Cyc G) (hi : c.i ≠ 0) (t0 : Thr MachineState) (d : DataMem) (Y : ParkLay0 c)
    (H : CycHyp lib Call Spawn c (wMem c d)) :
    ∃ r : Run (arch lib Call Spawn), r.s 0 = parkS c t0 d ∧ (∀ n, r.who n = c.i) ∧
      ∀ n, CycInv lib Call Spawn c (wMem c d) (parkS c t0 d) (r.s n) := by
  refine cyc_run H ⟨fun j _ ↦ ⟨rfl, rfl⟩, rfl, fun e he ↦ by simp [parkS] at he, fun q _ ↦ ?_,
    .sleep ⟨wSt c, c.tb, .asleep c.pk⟩ (by simp [parkS, hi]) rfl rfl rfl (wSt_futV c d Y)⟩
  simp [Sys.view, Arch.view, parkS]

end

end ProverAsm.Threads.Examples
