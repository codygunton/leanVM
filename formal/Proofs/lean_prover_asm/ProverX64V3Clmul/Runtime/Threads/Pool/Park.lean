module

public import ProverX64V3Clmul.Runtime.Threads.Pool.Segs
public import ProverX64V3Clmul.Runtime.Threads.Start.Frame
public import ProverX64V3Clmul.Runtime.Threads.Pool.Loads
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public meta import ProverX64V3Clmul.Runtime.Threads.Pool.Walks
public meta import ProverX64V3Clmul.Runtime.Threads.Pool.Loads

/-!
# The walks of a worker's parking path (threads, step 2, the parking 69-188)

When its spin gives up (69), a worker parks: it sets its parked flag in the pool's array of workers (`xchgb` at 75),
reads the generation again (76), takes a reference to its current `Thread` (`lock incq` at 83), decrements its
parker's state (`lock decl` at 86) and, the state then `PARKED` (`-1`), waits on it by the futex (`syscall` through
RBX at 173, `__errno_location` through RBP at 176 on an error), until a `lock cmpxchgl` (154) takes the `NOTIFIED`
state back to `EMPTY`; then it drops the reference (`lock decq` at 89), restores R13 from `64(%rsp)` (90), clears the
flag (`xchgb` at 102), reads the generation (103) and goes back to the spin's count check (66, the generation as
remembered) or to the entry word's load (195, the generation moved). Directive = asm line − 233752.

The walks here run the code between those accesses on the worker's loop frame alone (`tW`, the 80 bytes at `sp − 8`,
as `Pool/Walks.lean`): `w70` .. `w178`, cut at `pCuts`. The accesses of other bytes are one directive each, their
bytes the only region: the parked flag (`s75`, `s102`, at RAX/RCX plus 8 times RDX/RSI plus 16), `CURRENT`'s word
(`s80`), the `Thread`'s strong count (`s83`, `s89`), the parker's state (`s86`, `s154`, `s160`), `errno` (`s177`);
the pool's words (69, 72, 76, 95, 98, 103) are `Pool/Loads.lean`'s `word_load` at offsets 584, 576 and 0.

The leaves (`sym_walk`'s report): `w70`, `w96` to the next load or to `panic_bounds_check` (a stop entry); `w77` to
80 or, the generation moved, to 95; `w81` to 83 or, `CURRENT` not set (at most 2), to 107 (`Thread::new`'s path);
`w84` to 86 or, the count overflowed, the `ud2` at 283; `w87` to 160 (parked) or 89; `w90` to 95 or `drop_slow` (the
count was 1); `w104` to 66 (R12 = R13) or 195 (R12 ≠ R13): `run104`; `w155` to 89 (the state taken) or 160; `w161` to
154 (the state not `PARKED`) or the futex call through RBX, back at 174; `w174` to 154 or `__errno_location` through
RBP, back at 177; `w178` to 160 (`EINTR`) or 154.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime

@[expose] public section

/-- The parking path's cuts: the accesses of bytes other than the loop frame, the way back (66, 195), and `Thread::new`'s
path (107); and the spin's head (55) and the first instructions at 55 and 66 (56, 67), which share those places'
addresses: no walk of the path starts a step there (`PAcc`). -/
def pCuts : List Nat := [55, 56, 66, 67, 72, 75, 76, 80, 83, 86, 89, 95, 98, 102, 103, 107, 154, 160, 195]

/-- **A step of a parking walk**: on the loop's frame alone, from a directive of the loop at `k` that is no cut. -/
abbrev PAcc [Host] (k : Nat) (sp : BitVec 64) : MachineState → (MachineState → Prop) → Prop :=
  Start.step1AccPc (InRange (wframe sp) 80) (InRange (wframe sp) 80) Closure0Closure1Closure12.code k pCuts

/-- At `xchgb` of the parked flag, `16(%b, %i, 8)`: the flag alone, the address's base and index an alias of it. -/
def tFlag (b i : Reg64) : SState :=
  init [1] [] [] [] [(mkAdd64 (mkAdd64 (.reg b) (mkBin .mul .W64 (.reg i) (.lit 8))) (.lit 16), 0, 0)]

/-- At an access of the `n` bytes at `r + o`: those bytes alone. -/
def tAt (r : Reg64) (n : Nat) (o : Int) : SState := init [n] [(r, .ptr 0 (-o))]

/-- `tAt` with the bytes read-only: a walk from it checks that the access writes nothing. -/
def tAtRo (r : Reg64) (n : Nat) (o : Int) : SState := initRo [0] [n] [(r, .ptr 0 (-o))]

end

set_option Elab.async false

sym_walk w70 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 70 tW
sym_walk w73 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 73 tW
sym_walk w77 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 77 tW
sym_walk w81 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 81 tW
sym_walk w84 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 84 tW
sym_walk w87 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 87 tW
sym_walk w90 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 90 tW
sym_walk w96 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 96 tW
sym_walk w99 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 99 tW
sym_walk w104 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 104 tW
sym_walk w155 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 155 tW
sym_walk w161 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 161 tW
sym_walk w174 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 174 tW
sym_walk w178 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 178 tW

/-! The accesses at the cuts, each one instruction. -/

sym_walk s75 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [76] 75 (tFlag .rax .rdx)
sym_walk s102 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [103] 102 (tFlag .rcx .rsi)
sym_walk s80 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [81] 80 (tAt .rax 8 0)
sym_walk s80R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [81] 80 (tAtRo .rax 8 0)
sym_walk s83 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [84] 83 (tAt .r12 8 (-16))
sym_walk s86 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [87] 86 (tAt .r12 4 40)
sym_walk s89 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [90] 89 (tAt .r12 8 0)
sym_walk s154 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [155] 154 (tAt .r13 4 0)
sym_walk s160 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [161] 160 (tAt .r13 4 0)
sym_walk s177 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [178] 177 (tAt .rax 4 0)
sym_walk gen69 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [70] 69 (tWord 584)
sym_walk gen72 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [73] 72 (tWord 576)
sym_walk gen76 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [77] 76 (tWord 0)
sym_walk gen95 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [96] 95 (tWord 584)
sym_walk gen98 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [99] 98 (tWord 576)
sym_walk gen103 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [104] 103 (tWord 0)
sym_walk gen69R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [70] 69 (tWordRo 584)
sym_walk gen72R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [73] 72 (tWordRo 576)
sym_walk gen95R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [96] 95 (tWordRo 584)
sym_walk gen98R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [99] 98 (tWordRo 576)
sym_walk gen76R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [77] 76 (tWordRo 0)
sym_walk gen103R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [104] 103 (tWordRo 0)
sym_walk gen51 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [52] 51 (tWord 0)
sym_walk gen51R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [52] 51 (tWordRo 0)
sym_walk w52 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts 52 tW

public section

/-! Each access is one step of the symbolic executor (`oneStep`), so `oneStep_sound` gives it from any memory in which
its bytes are data. -/

theorem ok75 : DrainWalk.oneStep Closure0Closure1Closure12.code 75 (tFlag .rax .rdx) s75.S0 = true := by
  decide +kernel
theorem ok102 : DrainWalk.oneStep Closure0Closure1Closure12.code 102 (tFlag .rcx .rsi) s102.S0 = true := by
  decide +kernel
theorem ok80 : DrainWalk.oneStep Closure0Closure1Closure12.code 80 (tAt .rax 8 0) s80.S0 = true := by decide +kernel
theorem ok80R : DrainWalk.oneStep Closure0Closure1Closure12.code 80 (tAtRo .rax 8 0) s80R.S0 = true := by
  decide +kernel
theorem ok83 : DrainWalk.oneStep Closure0Closure1Closure12.code 83 (tAt .r12 8 (-16)) s83.S0 = true := by
  decide +kernel
theorem ok86 : DrainWalk.oneStep Closure0Closure1Closure12.code 86 (tAt .r12 4 40) s86.S0 = true := by
  decide +kernel
theorem ok89 : DrainWalk.oneStep Closure0Closure1Closure12.code 89 (tAt .r12 8 0) s89.S0 = true := by decide +kernel
theorem ok160 : DrainWalk.oneStep Closure0Closure1Closure12.code 160 (tAt .r13 4 0) s160.S0 = true := by
  decide +kernel
theorem ok177 : DrainWalk.oneStep Closure0Closure1Closure12.code 177 (tAt .rax 4 0) s177.S0 = true := by
  decide +kernel

/-! The pool's loads on the path, for `word_load`: its length (584), the workers' array (576), the generation (0). -/

theorem ok69 : DrainWalk.oneStep Closure0Closure1Closure12.code 69 (tWord 584) gen69.S0 = true := by decide +kernel
theorem ok72 : DrainWalk.oneStep Closure0Closure1Closure12.code 72 (tWord 576) gen72.S0 = true := by decide +kernel
theorem ok76 : DrainWalk.oneStep Closure0Closure1Closure12.code 76 (tWord 0) gen76.S0 = true := by decide +kernel
theorem ok95 : DrainWalk.oneStep Closure0Closure1Closure12.code 95 (tWord 584) gen95.S0 = true := by decide +kernel
theorem ok98 : DrainWalk.oneStep Closure0Closure1Closure12.code 98 (tWord 576) gen98.S0 = true := by decide +kernel
theorem ok103 : DrainWalk.oneStep Closure0Closure1Closure12.code 103 (tWord 0) gen103.S0 = true := by
  decide +kernel
theorem ok69R : DrainWalk.oneStep Closure0Closure1Closure12.code 69 (tWordRo 584) gen69R.S0 = true := by
  decide +kernel
theorem ok72R : DrainWalk.oneStep Closure0Closure1Closure12.code 72 (tWordRo 576) gen72R.S0 = true := by
  decide +kernel
theorem ok95R : DrainWalk.oneStep Closure0Closure1Closure12.code 95 (tWordRo 584) gen95R.S0 = true := by
  decide +kernel
theorem ok98R : DrainWalk.oneStep Closure0Closure1Closure12.code 98 (tWordRo 576) gen98R.S0 = true := by
  decide +kernel
theorem ok76R : DrainWalk.oneStep Closure0Closure1Closure12.code 76 (tWordRo 0) gen76R.S0 = true := by
  decide +kernel

/-- The start's first generation load (51). -/
theorem ok51 : DrainWalk.oneStep Closure0Closure1Closure12.code 51 (tWord 0) gen51.S0 = true := by decide +kernel
theorem ok51R : DrainWalk.oneStep Closure0Closure1Closure12.code 51 (tWordRo 0) gen51R.S0 = true := by
  decide +kernel
theorem ok103R : DrainWalk.oneStep Closure0Closure1Closure12.code 103 (tWordRo 0) gen103R.S0 = true := by
  decide +kernel

end

/-! ## The places of the parking path -/

@[expose] public section

/-- **The data one parking keeps**: the loop's RSP `sp`, the pool `p`, and three words of the loop's frame: the
address `cura` of `CURRENT` at `16(%rsp)`, three times the worker's number `q56` at `56(%rsp)`, the generation `w64`
remembered at `64(%rsp)`. -/
structure PF where
  sp : BitVec 64
  p : BitVec 64
  cura : BitVec 64
  q56 : BitVec 64
  w64 : BitVec 64

/-- The three frame words of `f` in `d`. -/
def FW (f : PF) (d : DataMem) : Prop :=
  WordAt d (f.sp + 16#64) 8 f.cura.toNat ∧ WordAt d (f.sp + 56#64) 8 f.q56.toNat ∧
    WordAt d (f.sp + 64#64) 8 f.w64.toNat

/-- **What the parking path keeps** at a state: R14 the pool, RBX and RBP the addresses of `syscall` and
`__errno_location`, the direction flag clear, the frame mapped, its three words. -/
structure PK [Host] (f : PF) (st : MachineState) : Prop where
  r14 : reg st.data .r14 = f.p
  rbx : reg st.data .rbx = (Kraken.label! "syscall").toBitVec
  rbp : reg st.data .rbp = (Kraken.label! "__errno_location").toBitVec
  df : st.data.df = false
  mapped : Mapped st.data.dmem (wframe f.sp) 80
  fw : FW f st.data.dmem

/-- **The worker at place `j` of its parking path**: there, RSP the loop's, and what the path keeps. -/
structure PAt [Host] (k : Nat) (f : PF) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = f.sp
  pk : PK f st

/-- `24(%rsp)`'s low byte is `0` (what R8 is built from for the futex call: no time limit). -/
def Z24 (f : PF) (d : DataMem) : Prop := d.get? (wframe f.sp + 32#64) = some 0

/-- **The pinned futex wait's arguments** at the call (`FutexWaitPre`'s body): RDI `202`, RDX `137`, RSI a multiple
of 4, R8 `0`, the seventh argument's low 32 bits all ones. -/
def WaitArgs (m : MachineData) : Prop :=
  (reg m .rdi).toNat = 202 ∧ (reg m .rdx).toNat = 137 ∧ (reg m .rsi).toNat % 4 = 0 ∧ reg m .r8 = 0#64 ∧
    Mapped m.dmem (rspOf m + 8#64) 8 ∧ ∀ j < 4, m.dmem.get? (rspOf m + 8#64 + BitVec.ofNat 64 j) = some 0xff

/-- No write of `S` to the frame (region 0) covers the offsets `lo` to `hi`. -/
def freeOn (S : SState) (lo hi : Nat) : Bool :=
  S.mem.all fun w ↦ w.r != 0 || decide (w.off + w.n ≤ lo) || decide (hi ≤ w.off)

/-- A leaf keeps R14, RBX and RBP, and writes no frame word of `FW` (offsets 16-32 and 40-80 of the frame). -/
def keepOk (S : SState) : Bool :=
  decide (S.reg .r14 = some (.reg .r14)) && decide (S.reg .rbx = some (.reg .rbx)) &&
    decide (S.reg .rbp = some (.reg .rbp)) && freeOn S 16 32 && freeOn S 40 80

end

public section

theorem wordAt_congr {d d' : DataMem} {a : BitVec 64} {n v : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) (hw : WordAt d a n v) :
    WordAt d' a n v := by
  refine ⟨fun i hi ↦ by rw [h i hi]; exact hw.1 i hi, ?_⟩
  rw [← hw.2]
  unfold wordOf
  exact congrArg List.sum (List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.1 hi)])

theorem low64 (x : BitVec 64) : low .W64 x = x := BitVec.setWidth_eq x

theorem ext64 (x : BitVec 64) : ext .W64 x = x := BitVec.setWidth_eq x

theorem memByte_lit [Kraken.Labels] {env : Env} {ws : List Write} {r i : Nat} {b : BitVec 64} {v t : Nat}
    (h : findWrite r i ws = some (.lit v, t)) : memByte env ws r b i = some (byteOf (BitVec.ofNat 64 v) t) := by
  unfold memByte; rw [h]; rfl

theorem allOf_imp2 {α : Type} {P Q R : α → Prop} (h : ∀ a, P a → Q a → R a) :
    ∀ {l : List α}, AllOf P l → AllOf Q l → AllOf R l
  | [], _, _ => trivial
  | _ :: _, ⟨hp, hps⟩, ⟨hq, hqs⟩ => ⟨h _ hp hq, allOf_imp2 h hps hqs⟩

section
variable [Host] {k : Nat} {f : PF}

/-- **A frame byte no write covers is as it was.** -/
theorem frame_free {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hnw : (wframe f.sp).toNat + 80 ≤ 2 ^ 64) (hf : Mapped u.dmem (wframe f.sp) 80)
    (hs : Match (envW f.sp u ret) S st) {lo hi : Nat} (hh : hi ≤ 80) (hfr : freeOn S lo hi = true) {j : Nat}
    (h1 : lo ≤ j) (h2 : j < hi) :
    st.dmem.get? (wframe f.sp + BitVec.ofNat 64 j) = u.dmem.get? (wframe f.sp + BitVec.ofNat 64 j) := by
  refine hs.sameOutside_ro (envW_wf hf hnw ret).toWFRo _ ?_
  rintro ⟨⟨r, o, n, v⟩, hw, b, sz, hb, hlo, hhi⟩
  have hw' := List.all_eq_true.1 hfr _ hw
  match r, hb with
  | 0, hb =>
    cases hb
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hw'
    have ht : (wframe f.sp + BitVec.ofNat 64 j).toNat = (wframe f.sp).toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only at hlo hhi
    omega
  | _ + 1, hb => simp at hb

omit [Host] in
theorem fw_of_frame {d d' : DataMem}
    (h : ∀ j, (16 ≤ j ∧ j < 32) ∨ (40 ≤ j ∧ j < 80) →
      d'.get? (wframe f.sp + BitVec.ofNat 64 j) = d.get? (wframe f.sp + BitVec.ofNat 64 j))
    (hw : FW f d) : FW f d' := by
  refine ⟨wordAt_congr (fun i hi ↦ ?_) hw.1, wordAt_congr (fun i hi ↦ ?_) hw.2.1, wordAt_congr (fun i hi ↦ ?_) hw.2.2⟩
  · rw [show f.sp + 16#64 + BitVec.ofNat 64 i = wframe f.sp + BitVec.ofNat 64 (24 + i) by simp only [wframe]; bv_omega]
    exact h _ (.inl ⟨by omega, by omega⟩)
  · rw [show f.sp + 56#64 + BitVec.ofNat 64 i = wframe f.sp + BitVec.ofNat 64 (64 + i) by simp only [wframe]; bv_omega]
    exact h _ (.inr ⟨by omega, by omega⟩)
  · rw [show f.sp + 64#64 + BitVec.ofNat 64 i = wframe f.sp + BitVec.ofNat 64 (72 + i) by simp only [wframe]; bv_omega]
    exact h _ (.inr ⟨by omega, by omega⟩)

/-- **A leaf that keeps (`keepOk`) keeps what the parking path keeps.** -/
theorem leaf_pk (hnw : (wframe f.sp).toNat + 80 ≤ 2 ^ 64) {u : MachineState} (hu : PK f u) {ret : BitVec 64}
    {S : SState} {st : MachineState} (hs : Match (envW f.sp u.data ret) S st.data) (hk : keepOk S = true) :
    PK f st := by
  simp only [keepOk, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨h14, hbx⟩, hbp⟩, hf1⟩, hf2⟩ := hk
  exact ⟨(hs.regs .r14 _ h14).trans hu.r14, (hs.regs .rbx _ hbx).trans hu.rbx, (hs.regs .rbp _ hbp).trans hu.rbp,
    hs.df.trans hu.df, fun n hn ↦ hs.kept_ro (envW_wf hu.mapped hnw ret).toWFRo _ (hu.mapped n hn),
    fw_of_frame (fun j hj ↦ hj.elim (fun ⟨a, b⟩ ↦ frame_free hnw hu.mapped hs (by decide) hf1 a b)
      fun ⟨a, b⟩ ↦ frame_free hnw hu.mapped hs (by decide) hf2 a b) hu.fw⟩

/-- `Z24` survives a leaf that writes nothing at offsets 32-40. -/
theorem leaf_z24 (hnw : (wframe f.sp).toNat + 80 ≤ 2 ^ 64) {u : MachineData} (hf : Mapped u.dmem (wframe f.sp) 80)
    (hz : Z24 f u.dmem) {ret : BitVec 64} {S : SState} {st : MachineData} (hs : Match (envW f.sp u ret) S st)
    (hk : freeOn S 32 40 = true) : Z24 f st.dmem :=
  (frame_free (j := 32) hnw hf hs (by decide) hk (Nat.le_refl _) (by decide)).trans hz

/-- `Z24` after a leaf that wrote the 8 bytes at offset 32 with `0`. -/
theorem leaf_z24w {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hs : Match (envW f.sp u ret) S st) (hw : findWrite 0 32 S.mem = some (.lit 0, 0)) : Z24 f st.dmem := by
  have h := hs.mem 0 (wframe f.sp) 80 rfl 32 (by decide)
  rw [memByte_lit hw] at h
  exact h.trans rfl

variable (hp : Placed Closure0Closure1Closure12.code k) (hnw : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

/-- **A parking walk on the frame alone**, from its place `i`, each leaf keeping what the path keeps. -/
theorem wwalkP {i : Nat} {lv : List Leaf}
    (hw : run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts i tW = some lv)
    {u : MachineState} (hu : PAt k f i u) {ret : BitVec 64}
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (envW f.sp u.data ret) k) lv)
    (hk : AllOf (fun lf ↦ keepOk lf.S = true) lv) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds (envW f.sp u.data ret) k st → PK f st →
      Eventually (PAcc k f.sp) Q st) lv) (hi : i ∉ pCuts := by decide) :
    Eventually (PAcc k f.sp) Q u :=
  Start.walk_thenPc hp hi hw (envW_wf hu.pk.mapped hnw ret).toWFRo hret envW_in (fun r b n h _ ↦ envW_in r b n h) hu.pc
    (envW_match hu.rsp ret) (allOf_imp2 (fun _ hk hc st hh ↦ hc st hh (leaf_pk hnw hu.pk hh.1 hk)) hk cont)

omit hp hnw in
theorem PAt.wat {j : Nat} {st : MachineState} (h : PAt k f j st) : WAt k f.sp f.p j st :=
  ⟨h.pc, h.rsp, h.pk.r14, h.pk.mapped⟩

omit hp hnw in
/-- A leaf at a place, RSP as at the start. -/
theorem leaf_pat {u : MachineData} {j : Nat} {ret : BitVec 64} {S : SState}
    {st : MachineState} (hs : Match (envW f.sp u ret) S st.data) (hsp : S.reg .rsp = some (.ptr 0 8))
    (hpk : PK f st) (hpc : st.pc = Host.addrOf (k + j)) : PAt k f j st :=
  ⟨hpc, (hs.regs .rsp _ hsp).trans (by
    show f.sp - 8#64 + BitVec.ofInt 64 8 = f.sp
    rw [show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.sub_add_cancel]), hpk⟩

omit hp hnw in
/-- The frame's word at offset `o` (`o - 8` above RSP) is its `FW` value. -/
theorem load_fw {u : MachineData} (hu : Mapped u.dmem (wframe f.sp) 80) (hw : FW f u.dmem) (ret : BitVec 64) :
    (Sym.load 0 24 8).eval (envW f.sp u ret) = f.cura ∧ (Sym.load 0 64 8).eval (envW f.sp u ret) = f.q56 ∧
      (Sym.load 0 72 8).eval (envW f.sp u ret) = f.w64 := by
  have e : ∀ o : Nat, 8 ≤ o → o < 80 → wframe f.sp + BitVec.ofNat 64 o = f.sp + BitVec.ofNat 64 (o - 8) :=
    fun o h1 h2 ↦ by simp only [wframe]; bv_omega
  refine ⟨?_, ?_, ?_⟩ <;> rw [Start.load_frame hu (by decide)]
  · rw [e 24 (by decide) (by decide), show BitVec.ofNat 64 (24 - 8) = 16#64 from rfl, hw.1.2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · rw [e 64 (by decide) (by decide), show BitVec.ofNat 64 (64 - 8) = 56#64 from rfl, hw.2.1.2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · rw [e 72 (by decide) (by decide), show BitVec.ofNat 64 (72 - 8) = 64#64 from rfl, hw.2.2.2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]

end
end

public section

variable [Host] {k : Nat} {sp p : BitVec 64} (hp : Placed Closure0Closure1Closure12.code k)
  (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

/-- **At a call from the parking path**: at `pc`, its return address the place `i`, RSP 8 below `sp`, the frame
mapped. -/
def PCall (k : Nat) (sp : BitVec 64) (pc : Int64) (i : Nat) (st : MachineState) : Prop :=
  st.pc = pc ∧ retOf st.data = Host.addrOf (k + i) ∧ rspOf st.data = sp - 8#64 ∧ Mapped st.data.dmem (wframe sp) 80

omit hp in
/-- A call leaf of a parking walk is a `PCall`. -/
theorem leaf_call {u : MachineState} {i : Nat} (hu : WAt k sp p i u) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hs : Match (envW sp u.data ret) S st.data) (hsp : S.reg .rsp = some (.ptr 0 0))
    {pc : Int64} {j : Nat} (hpc : st.pc = pc) (hr : retOf st.data = Host.addrOf (k + j)) :
    PCall k sp pc j st :=
  ⟨hpc, hr, (Start.leaf_ptr (o := 0) hs hsp).trans (BitVec.add_zero _),
    fun n hn ↦ hs.kept_ro (envW_wf hu.mapped hnw ret).toWFRo _ (hu.mapped n hn)⟩

end

/-! ## The runs of the parking path between its cuts, with the registers they keep -/

public section

variable [Host] {k : Nat} {f : PF} (hp : Placed Closure0Closure1Closure12.code k)
  (hnw : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

/-- The bounds' panic. -/
abbrev panicL : Int64 := Kraken.label! "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check"

/-- **After the pool's length** (70): to the array's load (72), or the bounds' panic. -/
theorem prun70 {u : MachineState} (hu : PAt k f 70 u) :
    Eventually (PAcc k f.sp) (fun st ↦ (PAt k f 72 st ∧ reg st.data .r13 = reg u.data .r13) ∨
      PCall k f.sp panicL 218 st) u :=
  wwalkP (ret := (Host.addrOf (k + 218)).toBitVec) hp hnw w70 hu ⟨rfl, trivial, trivial⟩
    ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ _ ↦ .done _ (.inr (leaf_call hnw hu.wat hs rfl hq.1 hq.2)),
      fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inl ⟨leaf_pat hs rfl hk hq, hs.regs .r13 _ rfl⟩), trivial⟩

/-- **After the array's load** (73): to the flag's `xchgb` (75), RDX three times the worker's number. -/
theorem prun73 {u : MachineState} (hu : PAt k f 73 u) :
    Eventually (PAcc k f.sp) (fun st ↦ PAt k f 75 st ∧ reg st.data .r13 = reg u.data .r13 ∧
      reg st.data .rax = reg u.data .rax ∧ reg st.data .rdx = f.q56) u :=
  wwalkP (ret := 0) hp hnw w73 hu ⟨trivial, trivial⟩ ⟨by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hk ↦ .done _ ⟨leaf_pat hs rfl hk hq, hs.regs .r13 _ rfl, hs.regs .rax _ rfl,
      (hs.regs .rdx _ rfl).trans (load_fw hu.pk.mapped hu.pk.fw 0).2.1⟩, trivial⟩

/-- **After the generation's load** (77): to `CURRENT`'s load (80), RAX its address, or, the generation moved, to
95. -/
theorem prun77 {u : MachineState} (hu : PAt k f 77 u) :
    Eventually (PAcc k f.sp) (fun st ↦ (PAt k f 95 st ∧ reg st.data .r13 = reg u.data .r13) ∨
      (PAt k f 80 st ∧ reg st.data .r13 = reg u.data .r13 ∧ reg st.data .rax = f.cura)) u :=
  wwalkP (ret := 0) hp hnw w77 hu ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inl ⟨leaf_pat hs rfl hk hq, hs.regs .r13 _ rfl⟩),
      fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inr ⟨leaf_pat hs rfl hk hq, hs.regs .r13 _ rfl,
        (hs.regs .rax _ rfl).trans (load_fw hu.pk.mapped hu.pk.fw 0).1⟩), trivial⟩

/-- **After `CURRENT`'s load** (81), `CURRENT` above 2: to the count's `lock incq` (83). -/
theorem prun81 {u : MachineState} (hu : PAt k f 81 u) (h12 : 2 < (reg u.data .r12).toNat) :
    Eventually (PAcc k f.sp) (fun st ↦ PAt k f 83 st ∧ reg st.data .r12 = reg u.data .r12 ∧
      reg st.data .r13 = reg u.data .r13) u :=
  wwalkP (ret := 0) hp hnw w81 hu ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ _ ↦ absurd hc.1 (by
        show ¬ ((((reg u.data .r12).setWidth 64).ult ((2#64 : BitVec 64).setWidth 64) ||
          ((reg u.data .r12).setWidth 64 == (2#64 : BitVec 64).setWidth 64)) = true)
        rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
        simp only [Bool.or_eq_true, beq_iff_eq, BitVec.ult_iff_lt, not_or]
        constructor <;> bv_omega),
      fun _ ⟨hs, _, hq⟩ hk ↦ .done _ ⟨leaf_pat hs rfl hk hq, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl⟩, trivial⟩

/-- **After the count's `lock incq`** (84): to the parker's `lock decl` (86), R12 the `Thread`, or, the count
overflowed, the `ud2` (283). -/
theorem prun84 {u : MachineState} (hu : PAt k f 84 u) {c : BitVec 64} (h12 : reg u.data .r12 = c + 16#64) :
    Eventually (PAcc k f.sp) (fun st ↦ PAt k f 283 st ∨
      (PAt k f 86 st ∧ reg st.data .r12 = c ∧ reg st.data .r13 = reg u.data .r13)) u :=
  wwalkP (ret := 0) hp hnw w84 hu ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inl (leaf_pat hs rfl hk hq)),
      fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inr ⟨leaf_pat hs rfl hk hq, by
        refine (hs.regs .r12 _ rfl).trans ?_
        show (((BitVec.ofNat 64 18446744073709551600).setWidth 64 + (reg u.data .r12).setWidth 64).setWidth 64 :
          BitVec 64) = c
        rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq, h12]
        bv_omega, hs.regs .r13 _ rfl⟩), trivial⟩

/-- **After the parker's `lock decl`** (87): to its state's load (160, parked), R13 the parker's state, `24(%rsp)`
zero, or the count's `lock decq` (89). -/
theorem prun87 {u : MachineState} (hu : PAt k f 87 u) :
    Eventually (PAcc k f.sp) (fun st ↦
      (PAt k f 160 st ∧ reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r12 + 40#64 ∧
        Z24 f st.data.dmem) ∨
      (PAt k f 89 st ∧ reg st.data .r12 = reg u.data .r12)) u :=
  wwalkP (ret := 0) hp hnw w87 hu ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inl ⟨leaf_pat hs rfl hk hq, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl,
        leaf_z24w hs rfl⟩),
      fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inr ⟨leaf_pat hs rfl hk hq, hs.regs .r12 _ rfl⟩), trivial⟩

/-- `drop_slow`. -/
abbrev dropSlowL : Int64 := Kraken.label!
  "_RNvMsn_NtCsgFX3jaOk65H_5alloc4syncINtB5_3ArcNtNtNtCs8ZKwes1zzDd_3std6thread6thread5InnerNtNtBM_5alloc6SystemE9drop_slowBM_"

/-- **After the count's `lock decq`** (90, R13 restored from `64(%rsp)`): to the length's load (95), or, ZF set (the
count was 1), `drop_slow`. -/
theorem prun90 {u : MachineState} (hu : PAt k f 90 u) :
    Eventually (PAcc k f.sp) (fun st ↦ (PAt k f 95 st ∧ reg st.data .r13 = f.w64) ∨ u.data.status.zf = true) u :=
  wwalkP (ret := (Host.addrOf (k + 94)).toBitVec) hp hnw w90 hu ⟨trivial, rfl, trivial⟩
    ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inl ⟨leaf_pat hs rfl hk hq,
        (hs.regs .r13 _ rfl).trans (load_fw hu.pk.mapped hu.pk.fw 0).2.2⟩),
      fun _ ⟨_, hc, _⟩ _ ↦ .done _ (.inr (show (envW f.sp u.data _).flags.zf = true by simpa [SBool.eval] using hc.1)),
      trivial⟩

/-- **After the length's load** (96): to the array's load (98), or the bounds' panic. -/
theorem prun96 {u : MachineState} (hu : PAt k f 96 u) :
    Eventually (PAcc k f.sp) (fun st ↦ (PAt k f 98 st ∧ reg st.data .r13 = reg u.data .r13) ∨
      PCall k f.sp panicL 222 st) u :=
  wwalkP (ret := (Host.addrOf (k + 222)).toBitVec) hp hnw w96 hu ⟨rfl, trivial, trivial⟩
    ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ _ ↦ .done _ (.inr (leaf_call hnw hu.wat hs rfl hq.1 hq.2)),
      fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inl ⟨leaf_pat hs rfl hk hq, hs.regs .r13 _ rfl⟩), trivial⟩

/-- **After the array's load** (99): to the flag's `xchgb` (102), RSI three times the worker's number. -/
theorem prun99 {u : MachineState} (hu : PAt k f 99 u) :
    Eventually (PAcc k f.sp) (fun st ↦ PAt k f 102 st ∧ reg st.data .r13 = reg u.data .r13 ∧
      reg st.data .rcx = reg u.data .rcx ∧ reg st.data .rsi = f.q56) u :=
  wwalkP (ret := 0) hp hnw w99 hu ⟨trivial, trivial⟩ ⟨by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hk ↦ .done _ ⟨leaf_pat hs rfl hk hq, hs.regs .r13 _ rfl, hs.regs .rcx _ rfl,
      (hs.regs .rsi _ rfl).trans (load_fw hu.pk.mapped hu.pk.fw 0).2.1⟩, trivial⟩

/-- **The way back from the parking** (104, after the generation's load into R12): to the spin's count check (66)
when R12 equals R13, else to the entry word's load (195); R12 and R13 as they were. -/
theorem prun104 {u : MachineState} (hu : PAt k f 104 u) :
    Eventually (PAcc k f.sp) (fun st ↦ reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
      ((PAt k f 66 st ∧ reg u.data .r12 = reg u.data .r13) ∨
        (PAt k f 195 st ∧ reg u.data .r12 ≠ reg u.data .r13))) u :=
  wwalkP (ret := 0) hp hnw w104 hu ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ hk ↦ .done _ ⟨hs.regs .r12 _ rfl, hs.regs .r13 _ rfl, .inl ⟨leaf_pat hs rfl hk hq,
        by simpa [Start.eq64_eval] using hc.1⟩⟩,
      fun _ ⟨hs, hc, hq⟩ hk ↦ .done _ ⟨hs.regs .r12 _ rfl, hs.regs .r13 _ rfl, .inr ⟨leaf_pat hs rfl hk hq,
        by simpa [Start.eq64_eval] using hc.1⟩⟩, trivial⟩

/-- **After the parker's `lock cmpxchgl`** (155): to the count's `lock decq` (89, the state taken) or its load
(160), `24(%rsp)` zero. -/
theorem prun155 {u : MachineState} (hu : PAt k f 155 u) :
    Eventually (PAcc k f.sp) (fun st ↦ (PAt k f 89 st ∧ reg st.data .r12 = reg u.data .r12) ∨
      (PAt k f 160 st ∧ reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
        Z24 f st.data.dmem)) u :=
  wwalkP (ret := 0) hp hnw w155 hu ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inl ⟨leaf_pat hs rfl hk hq, hs.regs .r12 _ rfl⟩),
      fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inr ⟨leaf_pat hs rfl hk hq, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl,
        leaf_z24w hs rfl⟩), trivial⟩

/-- **After the parker's load** (161), `24(%rsp)` zero and R13 a multiple of 4: to the `lock cmpxchgl` (154, not
parked) or the futex call through RBX, with the pinned wait's arguments. -/
theorem prun161 {u : MachineState} (hu : PAt k f 161 u) (hz : Z24 f u.data.dmem)
    (h13 : (reg u.data .r13).toNat % 4 = 0) :
    Eventually (PAcc k f.sp) (fun st ↦
      (PAt k f 154 st ∧ reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13) ∨
      (PCall k f.sp (Kraken.label! "syscall") 174 st ∧ PK f st ∧ reg st.data .r12 = reg u.data .r12 ∧
        reg st.data .r13 = reg u.data .r13 ∧ WaitArgs st.data ∧ Z24 f st.data.dmem)) u :=
  wwalkP (ret := (Host.addrOf (k + 174)).toBitVec) hp hnw w161 hu ⟨trivial, rfl, trivial⟩
    ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inl ⟨leaf_pat hs rfl hk hq, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl⟩),
      fun st ⟨hs, _, hq⟩ hk ↦ (by
        have hc := leaf_call hnw hu.wat hs rfl hq.1 hq.2
        refine .done _ (.inr ⟨⟨hc.1.trans ?_, hc.2⟩, hk, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl, ?_,
          leaf_z24 hnw hu.pk.mapped hz hs (by decide +kernel)⟩)
        · show Int64.ofBitVec (reg u.data .rbx) = _
          rw [hu.pk.rbx]; rfl
        · have hl : (envW f.sp u.data (Host.addrOf (k + 174)).toBitVec).load 0 32 1 = 0#64 := by
            show (Sym.load 0 32 1).eval _ = _
            have hz' : u.data.dmem[wframe f.sp + 32#64]? = some 0 := by
              rw [← Std.ExtHashMap.get?_eq_getElem?]; exact hz
            rw [Start.load_frame hu.pk.mapped (by decide)]
            simp [wordOf, hz']
          have ha : ∀ j, j < 8 → rspOf st.data + 8#64 + BitVec.ofNat 64 j = wframe f.sp + BitVec.ofNat 64 (8 + j) :=
            fun j hj ↦ by rw [hc.2.2.1]; simp only [wframe]; bv_omega
          refine ⟨(congrArg BitVec.toNat (hs.regs .rdi _ rfl)).trans rfl,
            (congrArg BitVec.toNat (hs.regs .rdx _ rfl)).trans rfl, ?_, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · rw [show reg st.data .rsi = reg u.data .r13 from hs.regs .rsi _ rfl]; exact h13
          · refine (hs.regs .r8 _ rfl).trans ?_
            simp [Sym.eval, SBool.eval, CmpOp.apply, hl, low]
          · rw [ha j (by omega)]; exact hk.mapped _ (by omega)
          · have hfw : findWrite 0 (8 + j) w161.S1.mem = some (.lit 4294967295, j) := by
              interval_cases j <;> decide +kernel
            rw [ha j (by omega), hs.mem 0 (wframe f.sp) 80 rfl (8 + j) (by omega), memByte_lit hfw]
            interval_cases j <;> decide +kernel), trivial⟩

/-- **After the futex returns** (174): to the `lock cmpxchgl` (154) or, RAX negative, `__errno_location` through
RBP. -/
theorem prun174 {u : MachineState} (hu : PAt k f 174 u) (hz : Z24 f u.data.dmem) :
    Eventually (PAcc k f.sp) (fun st ↦
      (PAt k f 154 st ∧ reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13) ∨
      (PCall k f.sp (Kraken.label! "__errno_location") 177 st ∧ PK f st ∧ reg st.data .r12 = reg u.data .r12 ∧
        reg st.data .r13 = reg u.data .r13 ∧ Z24 f st.data.dmem)) u :=
  wwalkP (ret := (Host.addrOf (k + 177)).toBitVec) hp hnw w174 hu ⟨trivial, rfl, trivial⟩
    ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inl ⟨leaf_pat hs rfl hk hq, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl⟩),
      fun st ⟨hs, _, hq⟩ hk ↦ by
        have hc := leaf_call hnw hu.wat hs rfl hq.1 hq.2
        refine .done _ (.inr ⟨⟨hc.1.trans ?_, hc.2⟩, hk, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl,
          leaf_z24 hnw hu.pk.mapped hz hs (by decide +kernel)⟩)
        show Int64.ofBitVec (reg u.data .rbp) = _
        rw [hu.pk.rbp]; rfl, trivial⟩

/-- **After `errno`'s comparison** (178): to the parker's load (160, `EINTR`) or the `lock cmpxchgl` (154). -/
theorem prun178 {u : MachineState} (hu : PAt k f 178 u) (hz : Z24 f u.data.dmem) :
    Eventually (PAcc k f.sp) (fun st ↦
      (PAt k f 160 st ∧ reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
        Z24 f st.data.dmem) ∨
      (PAt k f 154 st ∧ reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13)) u :=
  wwalkP (ret := 0) hp hnw w178 hu ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inl ⟨leaf_pat hs rfl hk hq, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl,
        leaf_z24 hnw hu.pk.mapped hz hs (by decide +kernel)⟩),
      fun _ ⟨hs, _, hq⟩ hk ↦ .done _ (.inr ⟨leaf_pat hs rfl hk hq, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl⟩),
      trivial⟩

end

/-! ## The accesses of other bytes, one directive each -/

@[expose] public section

/-- The environment of an access of the `n` bytes at `a`: those bytes alone. -/
abbrev envA (m : MachineData) (a : BitVec 64) (n : Nat) : Env := Env.ofMachine m [(a, n)]

/-- An access keeps RSP, R14, RBX, RBP and writes within its `n` bytes. -/
def accOk (S : SState) (n : Nat) : Bool :=
  decide (S.reg .rsp = some (.reg .rsp)) && decide (S.reg .r14 = some (.reg .r14)) &&
    decide (S.reg .rbx = some (.reg .rbx)) && decide (S.reg .rbp = some (.reg .rbp)) &&
    S.mem.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ n)

end

public section

section
variable [Host] {k : Nat} {f : PF}

omit [Host] in
theorem envA_in {m : MachineData} {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) {q : BitVec 64}
    (h : (envA m a n).Rd q) : InRange a n q := by
  obtain ⟨r, b, n', hr, i, hi, rfl⟩ := h
  match r, hr with
  | 0, hr =>
    cases hr
    show (a + BitVec.ofNat 64 i - a).toNat < n
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  | _ + 1, hr => simp at hr

omit [Host] in
theorem envA_wf {m : MachineData} {a : BitVec 64} {n : Nat} (hmap : Mapped m.dmem a n) (hnw : a.toNat + n ≤ 2 ^ 64) :
    (envA m a n).WF :=
  Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)

/-- **An access of the `n` bytes at `a` through `r + o`** (`tAt r n o`), one directive: from any memory in which the
bytes are data, it reads and writes them alone, to the walk's state after it. -/
theorem acc_at (hp : Placed Closure0Closure1Closure12.code k) {j : Nat} {r : Reg64} {n : Nat} {o : Int}
    {S' : SState} (hj : DrainWalk.oneStep Closure0Closure1Closure12.code j (tAt r n o) S' = true) {m : MachineData}
    {a : BitVec 64} (ha : reg m r = a + BitVec.ofInt 64 (-o)) (hmap : Mapped m.dmem a n)
    (hnw : a.toNat + n ≤ 2 ^ 64) (hn : n < 2 ^ 64) :
    step1Acc (InRange a n) (InRange a n) Host.exe ⟨m, Host.addrOf (k + j)⟩
      (fun st ↦ Match (envA m a n) S' st.data ∧ st.pc = Host.addrOf (k + j + 1)) :=
  Kraken.Effects.AllAcc.mono (fun _ h ↦ envA_in hn h) (fun _ ⟨r, b, n', hr, _, i, hi, hq, _⟩ ↦ envA_in hn ⟨r, b, n', hr, i, hi, hq⟩)
    (DrainWalk.oneStep_sound hp hj (envA_wf hmap hnw).toWFRo
      (match_ofMachine ⟨rfl, trivial⟩ ⟨ha, trivial⟩ trivial trivial trivial))

/-- **An access that writes nothing** (`tAtRo r n o`, the bytes read-only), one directive: from any memory in which
the bytes are data, the walk accepts it, so it asks write access to no byte. -/
theorem acc_nowr (hp : Placed Closure0Closure1Closure12.code k) {j : Nat} {r : Reg64} {n : Nat} {o : Int}
    {S' : SState} (hj : DrainWalk.oneStep Closure0Closure1Closure12.code j (tAtRo r n o) S' = true)
    {m : MachineData} {a : BitVec 64} (ha : reg m r = a + BitVec.ofInt 64 (-o)) (hmap : Mapped m.dmem a n)
    (hnw : a.toNat + n ≤ 2 ^ 64) :
    step1Acc (fun _ ↦ True) (fun _ ↦ False) Host.exe ⟨m, Host.addrOf (k + j)⟩ fun _ ↦ True := by
  have hwr : ({ envA m a n with roRegions := [0] } : Env).WFRo :=
    Env.wf_of_ro ⟨⟨hmap, hnw⟩, trivial⟩ fun r' _ _ _ _ _ hr _ hb _ ↦ by
      match r', hb with
      | 0, _ => exact absurd (List.mem_singleton_self 0) hr
      | _ + 1, hb => simp at hb
  have hm : Match { envA m a n with roRegions := [0] } (tAtRo r n o) m :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨ha, trivial⟩ trivial trivial trivial
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun q hq ↦ ?_)
    ((DrainWalk.oneStep_sound hp hj hwr hm).post fun _ _ ↦ trivial)
  obtain ⟨r', b, n', hr, hro, -⟩ := hq
  match r', hr with
  | 0, _ => exact hro (List.mem_singleton_self 0)
  | _ + 1, hr => simp at hr

/-- **The parked flag's `xchgb`** (`16(b, i, 8)`, `tFlag b i`), one directive: from any memory in which the byte at
`a` is data, it reads and writes it alone. -/
theorem acc_flag (hp : Placed Closure0Closure1Closure12.code k) {j : Nat} {b i : Reg64} {S' : SState}
    (hj : DrainWalk.oneStep Closure0Closure1Closure12.code j (tFlag b i) S' = true)
    (hsym : mkAdd64 (mkAdd64 (.reg b) (mkBin .mul .W64 (.reg i) (.lit 8))) (.lit 16) =
      .bin .add .W64 (.bin .add .W64 (.reg b) (.bin .mul .W64 (.reg i) (.lit 8))) (.lit 16)) {m : MachineData}
    {a : BitVec 64} (ha : reg m b + reg m i * 8#64 + 16#64 = a) (hmap : Mapped m.dmem a 1)
    (hnw : a.toNat + 1 ≤ 2 ^ 64) :
    step1Acc (InRange a 1) (InRange a 1) Host.exe ⟨m, Host.addrOf (k + j)⟩
      (fun st ↦ Match (envA m a 1) S' st.data ∧ st.pc = Host.addrOf (k + j + 1)) :=
  Kraken.Effects.AllAcc.mono (fun _ h ↦ envA_in (by decide) h)
    (fun _ ⟨r, b, n', hr, _, i, hi, hq, _⟩ ↦ envA_in (by decide) ⟨r, b, n', hr, i, hi, hq⟩)
    (DrainWalk.oneStep_sound hp hj (envA_wf hmap hnw).toWFRo
      (match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
        rw [hsym]
        show ((((reg m b).setWidth 64 + (((reg m i).setWidth 64 * (8#64 : BitVec 64).setWidth 64).setWidth 64 :
          BitVec 64).setWidth 64).setWidth 64 : BitVec 64).setWidth 64 + (16#64 : BitVec 64).setWidth 64).setWidth 64 =
          a + BitVec.ofInt 64 0
        simp only [BitVec.setWidth_eq, ha, BitVec.ofInt_ofNat, BitVec.add_zero], trivial⟩))

/-- **What a parking path keeps, across a change of memory that keeps the frame** and RSP's neighbours. -/
theorem pk_of_same {u st : MachineState} (hu : PK f u) (h14 : reg st.data .r14 = reg u.data .r14)
    (hbx : reg st.data .rbx = reg u.data .rbx) (hbp : reg st.data .rbp = reg u.data .rbp) (hdf : st.data.df = u.data.df)
    (hfr : ∀ j < 80, st.data.dmem.get? (wframe f.sp + BitVec.ofNat 64 j) =
      u.data.dmem.get? (wframe f.sp + BitVec.ofNat 64 j)) : PK f st :=
  ⟨h14.trans hu.r14, hbx.trans hu.rbx, hbp.trans hu.rbp, hdf.trans hu.df,
    fun j hj ↦ by rw [hfr j hj]; exact hu.mapped j hj, fw_of_frame (fun j hj ↦ hfr j (by omega)) hu.fw⟩

/-- **After an access** (`accOk`) of bytes apart from the frame, the worker is at the next place with what it keeps. -/
theorem acc_pat {m : MachineData} {pc : Int64} {a : BitVec 64} {n : Nat} {S' : SState} {st : MachineState} {j : Nat}
    (hu : PK f ⟨m, pc⟩) (hrsp : rspOf m = f.sp) (hs : Match (envA m a n) S' st.data) (hk : accOk S' n = true)
    (hmap : Mapped m.dmem a n) (hnw : a.toNat + n ≤ 2 ^ 64)
    (hfa : (wframe f.sp).toNat + 80 ≤ a.toNat ∨ a.toNat + n ≤ (wframe f.sp).toNat)
    (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64) (hpc : st.pc = Host.addrOf (k + j)) : PAt k f j st := by
  simp only [accOk, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨hsp, h14⟩, hbx⟩, hbp⟩, hw⟩ := hk
  refine ⟨hpc, (hs.regs .rsp _ hsp).trans hrsp, pk_of_same hu (hs.regs .r14 _ h14) (hs.regs .rbx _ hbx)
    (hs.regs .rbp _ hbp) hs.df fun j hj ↦ ?_⟩
  refine hs.sameOutside_ro (envA_wf hmap hnw).toWFRo _ ?_
  · rintro ⟨⟨r, o, n', v⟩, hwm, b, sz, hb, hlo, hhi⟩
    have hw' := List.all_eq_true.1 hw _ hwm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
    obtain ⟨rfl, hle⟩ := hw'
    cases hb
    have ht : (wframe f.sp + BitVec.ofNat 64 j).toNat = (wframe f.sp).toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only at hlo hhi
    omega

end
end

/-! ## The generation's loads on the parking path -/

public section

variable [Host] {k : Nat} {m : MachineData} {p : BitVec 64}

/-- **The generation's load after the flag is set** (76), into RAX. -/
theorem load76 (hp : Placed Closure0Closure1Closure12.code k) (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 0) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 76)⟩ fun st ↦
      st.pc = Host.addrOf (k + 76 + 1) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      reg st.data .rax = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 0) 8) ∧
      ∀ r, r ≠ .rax → reg st.data r = reg m r :=
  word_load hp (by decide) (by decide) ok76 rfl rfl
    (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmap

/-- **The generation's load on the way back** (103), into R12. -/
theorem load103 (hp : Placed Closure0Closure1Closure12.code k) (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 0) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 103)⟩ fun st ↦
      st.pc = Host.addrOf (k + 103 + 1) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      reg st.data .r12 = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 0) 8) ∧
      ∀ r, r ≠ .r12 → reg st.data r = reg m r :=
  word_load hp (by decide) (by decide) ok103 rfl rfl
    (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmap

end

/-! ## The parker's `lock cmpxchgl` (154) -/

@[expose] public section

/-- The parker's state's address, `(%r13)`. -/
def casPAddr : AddrExpr := { base := some (.reg .r13), idx := none, disp := .int64 0 }

/-- `lock cmpxchgl %ecx, (%r13)`, the parker's state taken from `NOTIFIED` (directive 154). -/
def casPD : Directive := .instr (.regular .W64 .W32 (.lock (.cmpxchg (.low .rcx .W32)) casPAddr))

/-- The states after it, if it succeeds and if not, and the condition. -/
def casPR : SState × SState × SBool := (stepCmpxchg casPD (tAt .r13 4 0)).getD (init [], init [], .lit false)

end

public section

theorem casPD_at : Closure0Closure1Closure12.code[154]? = some casPD := by decide +kernel

theorem casPR_eq : stepCmpxchg casPD (tAt .r13 4 0) = some (casPR.1, casPR.2.1, casPR.2.2) := by decide +kernel

theorem casPR_ok : accOk casPR.1 4 = true ∧ accOk casPR.2.1 4 = true ∧
    casPR.1.reg .r12 = some (.reg .r12) ∧ casPR.2.1.reg .r12 = some (.reg .r12) ∧
    casPR.1.reg .r13 = some (.ptr 0 0) ∧ casPR.2.1.reg .r13 = some (.ptr 0 0) := by decide +kernel

variable [Host] {k : Nat}

/-- **The parker's `lock cmpxchgl`** (154), from any memory in which the 4 bytes at `a` (R13) are data: it reads and
writes them alone, to 155, one of the two forks describing the end. -/
theorem cas154 (hp : Placed Closure0Closure1Closure12.code k) {m : MachineData} {a : BitVec 64}
    (ha : reg m .r13 = a) (hmap : Mapped m.dmem a 4) (hnw : a.toNat + 4 ≤ 2 ^ 64) :
    step1Acc (InRange a 4) (InRange a 4) Host.exe ⟨m, Host.addrOf (k + 154)⟩ fun st ↦
      (Match (envA m a 4) casPR.1 st.data ∨ Match (envA m a 4) casPR.2.1 st.data) ∧
        st.pc = Host.addrOf (k + 154 + 1) := by
  have hwf := envA_wf hmap hnw
  have hm : Match (envA m a 4) (tAt .r13 4 0) m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show reg m .r13 = a + BitVec.ofInt 64 (-((0 : Int))); rw [ha]; simp, trivial⟩ trivial trivial trivial
  have hk := Sym.Cfg.placed_infix hp casPD_at
  have hz : 0 < Host.layout.size (k + 154) := by
    unfold Kraken.Layout.size
    rw [hk.cons.1]
    exact Host.layout.instrSize_pos _
  refine Kraken.Effects.AllAcc.mono (fun _ h ↦ envA_in (by decide) h)
    (fun _ ⟨r, b, n', hr, _, i, hi, hq, _⟩ ↦ envA_in (by decide) ⟨r, b, n', hr, i, hi, hq⟩)
    ((DrainWalk.step1Acc_of_interp hk hz (ok_lockCmpxchgFork ⟨Host.addrOf (k + 154), Host.addrOf (k + 154 + 1)⟩
      hwf.toWFRo hm casPR_eq)).post ?_)
  rintro st ⟨⟨hs, -⟩ | ⟨hs, -⟩, hpc⟩
  · exact ⟨.inl hs, hpc⟩
  · exact ⟨.inr hs, hpc⟩

end

end ProverAsm.Threads.Pool
