module

public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Runtime.X64.Fmt.Kit
public import ProverAsm.Runtime.X64.PoolInit.Walks
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.StopSite
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `POOL`'s closure with one thread (x86-64)

`closure_one`: with one thread in all (`TopologyAt 1`), `POOL`'s closure (`poolOnceClosureLabel`) allocates the
workers' array (`malloc(24)`) and the `Pool` (`posix_memalign(128, 640)`), writes them, stores the `Pool`'s address in
`POOL` and returns, or it reaches a stop entry where an allocation fails. It creates no thread and calls nothing else,
so the proof uses only the C library's contracts for the two allocations, with `Sc` bytes of stack.

The run is cut at the two calls: `to_malloc`, `malloc_step`, `to_posix`, `posix_step`, `finish`, over the walks of
`Walks`. `malloc_step` and `posix_step` serve any number of threads (`Many`). `Inv` is what holds throughout: the
runtime, what the run may have written (`V`), and the frame's words that it reads later.

`closure_one_or`: the same with the ends in any set `E` that has those of the closure's own code (`ClosureEnds`): a failed
allocation, the panic on an empty slot where `POOL` is at the address `0`, the capacity overflow with so many threads that
the array has more than `2 ^ 63 - 1` bytes. With one thread the last is not met.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_post Frame.refl Frame.get_eq not_isNone_of_isSome
  scratchRet_iff scratch_iff stackOk_mapped inRange_num toNat_add_of_lt)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

/-- The base of the closure's frame, entered at `m`: `48` bytes of pushes, `680` of locals and a call's return
slot. -/
abbrev fb (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 736

/-- **The closure's entry with `T` threads**, with the runtime at `σ` and `Sc` bytes of stack for the allocator: the
word at RDI points to `c`, whose first word is `P` (`POOL`'s address); `TOPOLOGY` complete; the words
the closure writes (`c`, `P`) data memory, off the stack, none of the runtime's, no GOT slot's and apart; the words it
reads off what it writes before. -/
structure ClosurePre [Host] (rt : Runtime) (Sc : Nat) (σ : RtState) (c P : BitVec 64) (T : Nat)
    (m : MachineData) : Prop where
  rtp : RtPre rt (Sc + 736) σ m
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  data : WordAt m.dmem (reg m .rdi) 8 c.toNat
  cap : WordAt m.dmem c 8 P.toNat
  topo : TopologyAt T m.dmem
  tLt : T < 2 ^ 64
  poolMap : Mapped m.dmem P 8
  dNw : NoWrap (reg m .rdi) 8
  cNw : NoWrap c 8
  pNw : NoWrap P 8
  tNw : NoWrap (addrOf topologyLabel) topoBytes
  dOff : ∀ q, InRange (reg m .rdi) 8 q → ¬ scratchRet m (Sc + 736) q ∧ ¬ InRange c 8 q
  cOff : ∀ q, InRange c 8 q → ¬ scratchRet m (Sc + 736) q ∧ ¬ σ.own q
  pOff : ∀ q, InRange P 8 q → ¬ scratchRet m (Sc + 736) q ∧ ¬ σ.own q
  tOff : ∀ q, InRange (addrOf topologyLabel) topoBytes q → ¬ scratchRet m (Sc + 736) q ∧ ¬ InRange c 8 q
  cGot : GotApart c 8
  pGot : GotApart P 8
  noThread : ∀ j, 0 < j → σ.tls j = 0

/-- `core::option::unwrap_failed`, which the closure calls if its slot is empty. -/
def unwrapFailedLabel : Label := "_RNvNtCskADBYZwJmSU_4core6option13unwrap_failed"

/-- The least number of threads whose array of `24` bytes a thread exceeds `2 ^ 63 - 1` bytes. -/
def threadCap : Nat := 384307168202282326

/-- **The ends of the closure's own code are in `E`**, with `T` threads and `POOL` at `P`: a failed allocation; the panic on an
empty slot, which is met only if `P` is the address `0`; the capacity overflow, met only from `threadCap` threads on, with
`TOPOLOGY` still holding that count. -/
structure ClosureEnds [Host] (T : Nat) (P : BitVec 64) (E : MachineState → Prop) : Prop where
  alloc : ∀ st, AllocStop st → E st
  empty : P = 0 → ∀ st : MachineState, st.pc = Kraken.label! unwrapFailedLabel → E st
  cap : threadCap ≤ T → ∀ st : MachineState, st.pc = Kraken.label! capacityOverflowLabel → TopologyAt T st.data.dmem → E st

/-- **A block the run got**: data memory in `d` that does not wrap around, each byte the runtime's or unmapped at the
entry `m` and no longer the runtime's in `σ'`. -/
def Blk (σ : RtState) (m : MachineData) (σ' : RtState) (d : MachineData) (w : BitVec 64) (n : Nat) : Prop :=
  Mapped d.dmem w n ∧ NoWrap w n ∧ ∀ i < n,
    (σ.own (w + BitVec.ofNat 64 i) ∨ (m.dmem.get? (w + BitVec.ofNat 64 i)).isNone) ∧ ¬ σ'.own (w + BitVec.ofNat 64 i)

/-- **The closure's return with one thread**, from `m` to `m'`: the runtime from `σ` to `σ'`, given nothing, memory
changed only in its memory, the stack, `c`'s word and `POOL`'s first word; two blocks newly live, the `Pool` `p` and
the workers' array `wp`, each a block the run got; `POOL` holds `p`; the `Pool`'s locks free and not poisoned, no
panic payload, the array and its length `1`; the one worker's `Once` word `3`: no thread started. -/
def ClosurePost [Host] (rt : Runtime) (Sc : Nat) (σ : RtState) (c P : BitVec 64) (m m' : MachineData) :
    Prop :=
  m'.df = false ∧ HoleKept m m' ∧ ∃ σ' p wp,
    RtPost rt (Sc + 736) (likeAt σ σ') σ' (fun q ↦ InRange c 8 q ∨ InRange P 8 q) m m' ∧ NoGift σ σ' m ∧
    σ'.live = (p, poolBytes) :: (wp, workerBytes) :: σ.live ∧
    Blk σ m σ' m' p poolBytes ∧ Blk σ m σ' m' wp workerBytes ∧ WordAt m'.dmem P 8 p.toNat ∧
    WordAt m'.dmem (p + BitVec.ofNat 64 poolDispatchLock) 5 0 ∧
    WordAt m'.dmem (p + BitVec.ofNat 64 poolPanicLock) 5 0 ∧
    WordAt m'.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0 ∧
    WordAt m'.dmem (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat ∧
    WordAt m'.dmem (p + BitVec.ofNat 64 poolWorkersLen) 8 1 ∧
    p.toNat % 128 = 0 ∧ WordAt m'.dmem (p + BitVec.ofNat 64 256) 8 (2 ^ 63) ∧
    WordAt m'.dmem (wp + BitVec.ofNat 64 workerOnce) 4 3 ∧ SameThreads σ σ'

/-- What the run may write: the stack, `c`'s word, `POOL`'s first word, and what was the runtime's or not data memory
at the entry. -/
def V (Sc : Nat) (σ : RtState) (c P : BitVec 64) (m : MachineData) (q : BitVec 64) : Prop :=
  scratch m (Sc + 736) q ∨ (InRange c 8 q ∨ InRange P 8 q) ∨ σ.own q ∨ (m.dmem.get? q).isNone

/-- The slots of the frame that the run writes and `Inv` does not read. -/
def slots : List Nat := [0, 128, 136, 160, 248]

/-- **What holds along the run** from `m` with `n` threads, at `d` with the runtime at `σ1`. -/
structure Inv [Host] (rt : Runtime) (Sc : Nat) (σ : RtState) (c P : BitVec 64) (n : Nat) (m : MachineData)
    (σ1 : RtState) (d : MachineData) : Prop where
  df : d.df = false
  fr : Fr rt σ σ1 (V Sc σ c P m) m d
  hole : HoleKept m d
  w40 : WordAt d.dmem (fb m + BitVec.ofNat 64 40) 8 n
  w152 : WordAt d.dmem (fb m + BitVec.ofNat 64 152) 8 P.toNat
  sv : ∀ x ∈ saves, WordAt d.dmem (fb m + BitVec.ofNat 64 x.2) 8 (m.regs.get64 x.1).toNat
  threads : SameThreads σ σ1

end

public section

/-! ## The entry's numbers -/

section Nums

variable [Host] {rt : Runtime} {Sc : Nat} {σ σa σb : RtState} {c P : BitVec 64} {m d d' : MachineData}

omit [Host] in
theorem saves_off : ∀ x ∈ saves, 688 ≤ x.2 ∧ x.2 ≤ 728 := by decide

omit [Host] in
theorem slots_off : ∀ x ∈ slots, x + 8 ≤ 736 ∧ x + 8 ≤ 688 := by decide

theorem fb_toNat (h : RtPre rt (Sc + 736) σ m) : (fb m).toNat = (rspOf m).toNat - 736 :=
  ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by have := h.1.1; omega)

theorem sr_iff (h : RtPre rt (Sc + 736) σ m) {q : BitVec 64} : scratchRet m (Sc + 736) q ↔
    (rspOf m).toNat - (Sc + 736) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 :=
  scratchRet_iff h.1.1 h.1.2.1

theorem s_iff (h : RtPre rt (Sc + 736) σ m) {q : BitVec 64} : scratch m (Sc + 736) q ↔
    (rspOf m).toNat - (Sc + 736) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat :=
  scratch_iff h.1.1

/-- The stack and the return address are data memory, none of the runtime's. -/
theorem stack_mine (h : RtPre rt (Sc + 736) σ m) {q : BitVec 64} (hq : scratchRet m (Sc + 736) q) :
    (m.dmem.get? q).isSome ∧ ¬ σ.own q := ⟨stackOk_mapped h.1 hq, h.2.2.2.1 q hq⟩

/-- The `n` bytes at `o` in the frame, as numbers. -/
theorem fb_in (h : RtPre rt (Sc + 736) σ m) {o n : Nat} {q : BitVec 64} (ho : o + n ≤ 744) (ho' : o < 744) :
    InRange (fb m + BitVec.ofNat 64 o) n q ↔
      (rspOf m).toNat - 736 + o ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 736 + o + n := by
  have h1 := h.1.1
  have h2 := h.1.2.1
  exact inRange_num (by rw [toNat_add_of_lt (by rw [fb_toNat h]; omega), fb_toNat h]) (by omega)

/-- The frame's bytes are on the entry's stack. -/
theorem fb_sr (h : RtPre rt (Sc + 736) σ m) {o n : Nat} {q : BitVec 64} (ho : o + n ≤ 744) (ho' : o < 744)
    (hq : InRange (fb m + BitVec.ofNat 64 o) n q) : scratchRet m (Sc + 736) q := by
  have h1 := h.1.1
  rw [fb_in h ho ho'] at hq
  rw [sr_iff h]; omega

theorem fb_sr0 (h : RtPre rt (Sc + 736) σ m) {q : BitVec 64} (hq : InRange (fb m) 744 q) :
    scratchRet m (Sc + 736) q :=
  fb_sr (o := 0) h (Nat.le_refl _) (by decide) (by rw [BitVec.add_zero]; exact hq)

theorem fb_noWrap (h : RtPre rt (Sc + 736) σ m) : NoWrap (fb m) 744 := by
  have h1 := h.1.1
  have h2 := h.1.2.1
  unfold NoWrap; rw [fb_toNat h]; omega

/-- The frame stays data memory. -/
theorem fb_mapped (h : RtPre rt (Sc + 736) σ m) (hk : KeptOff σ.own m.dmem d.dmem) : Mapped d.dmem (fb m) 744 :=
  fun i hi ↦ have hs := stack_mine h (fb_sr0 h (inRange_ofNat hi (by omega))); hk _ hs.2 hs.1

/-- A byte of the frame below the return address is on the scratch stack. -/
theorem fb_s (h : RtPre rt (Sc + 736) σ m) {o n : Nat} {q : BitVec 64} (ho : o + n ≤ 736) (ho' : o < 736)
    (hq : InRange (fb m + BitVec.ofNat 64 o) n q) : scratch m (Sc + 736) q := by
  have h1 := h.1.1
  rw [fb_in h (by omega) (by omega)] at hq
  rw [s_iff h]; omega

/-- A GOT slot's bytes at the entry: data memory, none of the runtime's, off the stack. -/
theorem got_mine (h : RtPre rt (Sc + 736) σ m) {l : Label} (hl : l ∈ runtimeSyms) {q : BitVec 64}
    (hq : InRange (gotAddr l) 8 q) :
    (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m (Sc + 736) q := by
  obtain ⟨i, hi, rfl⟩ := exists_of_inRange hq
  obtain ⟨hw, -, ho⟩ := h.2.2.2.2.1.1 l hl
  exact ⟨hw.1 i hi, ho i hi, h.2.2.2.2.2 l hl i hi⟩

/-- **A frame's byte across a call** entered at the frame's base: kept, off what the call writes for its caller. -/
theorem keep_call (h : RtPre rt (Sc + 736) σ m) {W G : BitVec 64 → Prop} {q : BitVec 64}
    (hf : Fr rt σ σa W m d) (hr : rspOf d = fb m) (hp : RtPost rt Sc σa σb G d d')
    (hq : (rspOf m).toNat - 736 ≤ q.toNat) (hm : (m.dmem.get? q).isSome) (ho : ¬ σ.own q) (hG : ¬ G q) :
    d'.dmem.get? q = d.dmem.get? q := by
  refine (Frame.of_post hp).get_eq (frame_own hf hm ho) (fun hs ↦ ?_) hG (hf.off _ ho hm)
  have h1 := h.1.1
  rw [scratch_iff (by rw [hr, fb_toNat h]; omega), hr, fb_toNat h] at hs
  omega

/-- A word of the frame across a call. -/
theorem word_call (h : RtPre rt (Sc + 736) σ m) {W G : BitVec 64 → Prop} {o v : Nat}
    (hf : Fr rt σ σa W m d) (hr : rspOf d = fb m) (hp : RtPost rt Sc σa σb G d d')
    (ho : o + 8 ≤ 744) (hG : ∀ q, InRange (fb m + BitVec.ofNat 64 o) 8 q → ¬ G q)
    (hw : WordAt d.dmem (fb m + BitVec.ofNat 64 o) 8 v) : WordAt d'.dmem (fb m + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ by
    have hin := inRange_ofNat (a := fb m + BitVec.ofNat 64 o) hi (by omega)
    have hn := (fb_in h ho (by omega)).1 hin
    have hs := stack_mine h (fb_sr h ho (by omega) hin)
    exact keep_call h hf hr hp (by omega) hs.1 hs.2 (hG _ hin)

/-- **The run's facts across a call** that gives the runtime nothing, whose writes for the closure are in the slot at
`248`. -/
theorem Inv.call (h : RtPre rt (Sc + 736) σ m) {G : BitVec 64 → Prop} {n : Nat} (hi : Inv rt Sc σ c P n m σa d)
    (hr : rspOf d = fb m) (hp : RtPost rt Sc σa σb G d d') (hng : NoGift σa σb d)
    (hG : ∀ q, G q → InRange (fb m + BitVec.ofNat 64 248) 8 q) (hh : HoleKept d d') (hdf : d'.df = false) :
    Inv rt Sc σ c P n m σb d' := by
  have h1 := h.1.1
  have off : ∀ o, o + 8 ≤ 744 → (o + 8 ≤ 248 ∨ 256 ≤ o) →
      ∀ q, InRange (fb m + BitVec.ofNat 64 o) 8 q → ¬ G q := fun o ho ho2 q hq hg ↦ by
    have e1 := (fb_in h ho (by omega)).1 hq
    have e2 := (fb_in h (by decide) (by decide)).1 (hG q hg)
    omega
  refine ⟨hdf, frame_callStep hi.fr hp hng fun q hq ↦ .inl ?_, hi.hole.trans hh,
    word_call h hi.fr hr hp (by decide) (off 40 (by decide) (by decide)) hi.w40,
    word_call h hi.fr hr hp (by decide) (off 152 (by decide) (by decide)) hi.w152, fun x hx ↦ ?_,
    ⟨hp.threads.1.trans hi.threads.1, hp.threads.2.trans hi.threads.2⟩⟩
  · rcases hq with hq | hq
    · rw [scratch_iff (by rw [hr, fb_toNat h]; omega), hr, fb_toNat h] at hq
      rw [s_iff h]; omega
    · exact fb_s h (by decide) (by decide) (hG q hq)
  · have hb := saves_off x hx
    exact word_call h hi.fr hr hp (by omega) (off _ (by omega) (by omega)) (hi.sv x hx)

omit [Host] in
theorem Blk.new {n : Nat} {w q : BitVec 64} (h : Blk σ m σa d w n) (hq : InRange w n q) :
    σ.own q ∨ (m.dmem.get? q).isNone := by
  obtain ⟨i, hi, rfl⟩ := exists_of_inRange hq
  exact (h.2.2 i hi).1

omit [Host] in
/-- A block the run got holds no byte that was data memory of the entry's and not the runtime's. -/
theorem Blk.off {n : Nat} {w q : BitVec 64} (h : Blk σ m σa d w n) (hm : (m.dmem.get? q).isSome) (ho : ¬ σ.own q) :
    ¬ InRange w n q := fun hq ↦ (h.new hq).elim ho (not_isNone_of_isSome hm)

/-- **A block handed out by a call** along the run. -/
theorem blk_of_handed {W : BitVec 64 → Prop} {n : Nat} {w : BitVec 64} (hf : Fr rt σ σa W m d)
    (hh : Handed Sc σa σb (fun _ ↦ False) d d' w n) : Blk σ m σb d' w n :=
  ⟨hh.1, hh.2.1, fun i hi ↦ ⟨by
    rcases (hh.2.2 i hi).1 with h | h | h
    · exact (hf.2.2.2.2.1 _ h).imp_right fun h ↦ h.elim id False.elim
    · exact hf.none h
    · exact h.elim, (hh.2.2 i hi).2.1⟩⟩

/-- **The run's facts across a step of the closure's own**, whose writes are in slots of the frame that no fact reads
(`slots`), or in memory the run got. -/
theorem Inv.step (h : RtPre rt (Sc + 736) σ m) {W' : BitVec 64 → Prop} {n : Nat} (hi : Inv rt Sc σ c P n m σa d)
    (hk : Kept d.dmem d'.dmem) (hs : SameOutside d.dmem d'.dmem W')
    (hW : ∀ q, W' q → (∃ o ∈ slots, InRange (fb m + BitVec.ofNat 64 o) 8 q) ∨
      ((σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σa.own q)) (hh : HoleKept d d') (hdf : d'.df = false) :
    Inv rt Sc σ c P n m σa d' := by
  have hword : ∀ o v, o + 8 ≤ 744 → (∀ x ∈ slots, o + 8 ≤ x ∨ x + 8 ≤ o) →
      WordAt d.dmem (fb m + BitVec.ofNat 64 o) 8 v → WordAt d'.dmem (fb m + BitVec.ofNat 64 o) 8 v :=
    fun o v ho hx hw ↦ hw.of_agree fun i hi' ↦ hs _ fun hq ↦ by
      have hin := inRange_ofNat (a := fb m + BitVec.ofNat 64 o) hi' (by omega)
      have e := (fb_in h ho (by omega)).1 hin
      have hst := stack_mine h (fb_sr h ho (by omega) hin)
      rcases hW _ hq with ⟨x, hxs, hq⟩ | ⟨hq, -⟩
      · have hb := (slots_off x hxs).1
        have e2 := (fb_in h (by omega) (by omega)).1 hq
        have := hx x hxs
        omega
      · exact hq.elim hst.2 (not_isNone_of_isSome hst.1)
  refine ⟨hdf, frame_step hi.fr hk hs (fun q hq ↦ ?_) fun l hl i hi' hq ↦ ?_, hi.hole.trans hh,
    hword 40 _ (by decide) (by decide) hi.w40, hword 152 _ (by decide) (by decide) hi.w152, fun x hx ↦ ?_, hi.threads⟩
  · rcases hW q hq with ⟨x, hxs, hq⟩ | hq
    · have hb := (slots_off x hxs).1
      have hst := stack_mine h (fb_sr h (by omega) (by omega) hq)
      exact ⟨.inl (fb_s h (by omega) (by omega) hq), frame_own hi.fr hst.1 hst.2⟩
    · exact ⟨.inr (.inr hq.1), hq.2⟩
  · have hg := got_mine h hl (inRange_ofNat hi' (by omega))
    rcases hW _ hq with ⟨x, hxs, hq⟩ | ⟨hq, -⟩
    · have hb := (slots_off x hxs).1
      exact hg.2.2 (fb_sr h (by omega) (by omega) hq)
    · exact hq.elim hg.2.1 (not_isNone_of_isSome hg.1)
  · have hb := saves_off x hx
    exact hword _ _ (by omega) (fun y hy ↦ .inr (by have := (slots_off y hy).2; omega)) (hi.sv x hx)

/-- **A byte the run got across a call** entered at the frame's base: as it was, and still not the runtime's. -/
theorem new_call (h : RtPre rt (Sc + 736) σ m) {G : BitVec 64 → Prop} (hr : rspOf d = fb m)
    (hp : RtPost rt Sc σa σb G d d') (hng : NoGift σa σb d) (hG : ∀ q, G q → scratchRet m (Sc + 736) q)
    {q : BitVec 64} (hn : σ.own q ∨ (m.dmem.get? q).isNone) (ho : ¬ σa.own q) (hm : (d.dmem.get? q).isSome) :
    d'.dmem.get? q = d.dmem.get? q ∧ ¬ σb.own q := by
  have h1 := h.1.1
  have hoff : ¬ scratchRet m (Sc + 736) q := fun hs ↦
    hn.elim (stack_mine h hs).2 (not_isNone_of_isSome (stack_mine h hs).1)
  refine ⟨(Frame.of_post hp).get_eq ho (fun hq ↦ hoff ((sr_iff h).2 ?_)) (fun hq ↦ hoff (hG q hq)) hm,
    fun h' ↦ (hng q h').elim ho (not_isNone_of_isSome hm)⟩
  rw [scratch_iff (by rw [hr, fb_toNat h]; omega), hr, fb_toNat h] at hq
  omega

/-- **A block the run got across a call** entered at the frame's base. -/
theorem Blk.call (h : RtPre rt (Sc + 736) σ m) {G : BitVec 64 → Prop} {n : Nat} {w : BitVec 64}
    (hb : Blk σ m σa d w n) (hr : rspOf d = fb m) (hp : RtPost rt Sc σa σb G d d') (hng : NoGift σa σb d)
    (hG : ∀ q, G q → scratchRet m (Sc + 736) q) :
    Blk σ m σb d' w n ∧ ∀ q, InRange w n q → d'.dmem.get? q = d.dmem.get? q := by
  have hn : ∀ i < n, _ := fun i hi ↦ new_call h hr hp hng hG (hb.2.2 i hi).1 (hb.2.2 i hi).2 (hb.1 i hi)
  refine ⟨⟨fun i hi ↦ by rw [(hn i hi).1]; exact hb.1 i hi, hb.2.1, fun i hi ↦ ⟨(hb.2.2 i hi).1, (hn i hi).2⟩⟩,
    fun q hq ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := exists_of_inRange hq
  exact (hn i hi).1

omit [Host] in
/-- A block a call hands out has no byte of one the run had. -/
theorem Blk.off_handed {n n' : Nat} {w p : BitVec 64} (hb : Blk σ m σa d w n)
    (hh : Handed Sc σa σb (fun _ ↦ False) d d' p n') : ∀ q, InRange p n' q → ¬ InRange w n q := fun q hq hq' ↦ by
  obtain ⟨i, hi, rfl⟩ := exists_of_inRange hq
  obtain ⟨j, hj, e⟩ := exists_of_inRange hq'
  rcases (hh.2.2 i hi).1 with h' | h' | h'
  · rw [e] at h'; exact (hb.2.2 j hj).2 h'
  · rw [e] at h'; exact not_isNone_of_isSome (hb.1 j hj) h'
  · exact h'

end Nums

/-! ## The run -/

section Run

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 σ2 : RtState} {c P : BitVec 64} {m : MachineData}
  {T : Nat} {E : MachineState → Prop}

omit [Host] in
/-- The code's test of a word against `0`. -/
theorem zero_of_test {x : BitVec 64} (h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = true) : x = 0 := by
  simpa [BinOp.apply, CmpOp.apply, low, ext] using h

/-- **The stop entries have the ends of the closure's own code.** -/
theorem closureEnds_atStop : ClosureEnds T P AtStop where
  alloc _ := AllocStop.atStop
  empty _ _ h := ⟨_, by simp [unwrapFailedLabel, stopEntries], h⟩
  cap _ _ h _ := ⟨_, by simp [capacityOverflowLabel, stopEntries], h⟩

/-- **The site of a call that stops**: RSP `8` into the frame, the eight bytes below it data memory. -/
theorem site8 (h : RtPre rt (Sc + 736) σ m) {d : MachineData} (hr : rspOf d = fb m + 8#64) (hk : KeptOff σ.own m.dmem d.dmem) :
    8 ≤ (rspOf d).toNat ∧ Mapped d.dmem (rspOf d - 8#64) 8 := by
  have h1 := h.1.1
  have h2 := h.1.2.1
  have hn := fb_toNat h
  refine ⟨by rw [hr, toNat_add_of_lt (by omega)]; omega, fun i hi ↦ ?_⟩
  rw [hr, BitVec.add_sub_cancel]
  have hs := stack_mine h (q := fb m + BitVec.ofNat 64 i) ((sr_iff h).2 (by
    rw [toNat_add_of_lt (by omega)]; omega))
  exact hk _ hs.2 hs.1

/-- **A call of `handle_alloc_error`** at directive `j`. -/
theorem alloc_at (hp : NativeRustcX64.Placed code k) (h : RtPre rt (Sc + 736) σ m) {j j' : Nat} {lf : Leaf}
    (hw : run code jumpTargets [] j stopS = some [lf]) (hl : lf.stop = .call handleAllocErrorLabel j')
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hr : rspOf st.data = fb m + 8#64)
    (hk : KeptOff σ.own m.dmem st.data.dmem) (href : Host.refuses) : Eventually (step1 Host.exe) AllocStop st :=
  StopSite.stop_call_alloc hp hw hl hpc (site8 h hr hk) href

/-- **The call of `raw_vec::handle_error`** at `739`, its argument the alignment `8`: a failed allocation. -/
theorem raw_at (hp : NativeRustcX64.Placed code k) (h : RtPre rt (Sc + 736) σ m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 739)) (hr : rspOf st.data = fb m + 8#64) (hk : KeptOff σ.own m.dmem st.data.dmem) (href : Host.refuses) :
    Eventually (step1 Host.exe) AllocStop st :=
  (StopSite.stop_call_fail (d' := 743) hp s739 rfl s739_rdi hpc (site8 h hr hk) (show (8#64 : BitVec 64) ≠ 0 by decide)).mono fun _ h ↦ ⟨.inr h, href⟩

/-- **The panic on an empty slot** at `664`. -/
theorem empty_at (hp : NativeRustcX64.Placed code k) (h : RtPre rt (Sc + 736) σ m) (hE : ClosureEnds T P E) (h0 : P = 0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 664)) (hr : rspOf st.data = fb m + 8#64)
    (hk : KeptOff σ.own m.dmem st.data.dmem) : Eventually (step1 Host.exe) E st :=
  StopSite.stop_call_to (d' := 667) hp s664 hpc (site8 h hr hk) fun lf hlf ↦ by
    obtain rfl := List.mem_singleton.mp hlf
    exact ⟨_, rfl, fun st' h _ ↦ hE.empty h0 st' h⟩

/-- The frame's base plus `8`, as a walk gives RSP. -/
theorem rsp8 {env : Env} (hb : env.base 0 = fb m) : (Sym.ptr 0 8).eval env = fb m + 8#64 := by
  show env.base 0 + BitVec.ofInt 64 8 = _
  rw [hb]; rfl

/-- The entry's regions with one thread. -/
abbrev entryR (m : MachineData) (c : BitVec 64) : List (BitVec 64 × Nat) :=
  [(fb m, 744), (c, 8), (reg m .rdi, 8), (addrOf topologyLabel, 20), (gotAddr "malloc", 8)]

/-- The entry's environment, `v` its ghosts: `POOL`'s address, then `TOPOLOGY`'s counts. -/
abbrev entryE (k : Nat) (m : MachineData) (c : BitVec 64) (v : Nat → BitVec 64) : Env :=
  { Env.ofMachine m (entryR m c) v (Host.addrOf (k + 35)).toBitVec with roRegions := [2, 3, 4] }

theorem entry_wf {T : Nat} (h : ClosurePre rt Sc σ c P T m) (v : Nat → BitVec 64) : (entryE k m c v).WFRo := by
  have hmal : "malloc" ∈ runtimeSyms := by decide
  obtain ⟨p, q, hp, hq, hw, -⟩ := h.topo
  have hg := h.rtp.2.2.2.2.1.1 _ hmal
  refine wfro_split (W := [(fb m, 744), (c, 8)])
    (R := [(reg m .rdi, 8), (addrOf topologyLabel, 20), (gotAddr "malloc", 8)]) rfl (fun r hr hl ↦ ?_) ?_ ?_ ?_
  · have hr' : r ∉ ([2, 3, 4] : List Nat) := hr
    have hl' : r < 5 := hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    show r < 2
    omega
  · intro x hx
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fb_noWrap h.rtp, fb_mapped h.rtp fun _ _ hq ↦ hq⟩
    · exact ⟨h.cNw, h.cap.1⟩
    · exact ⟨h.dNw, h.data.1⟩
    · refine ⟨h.tNw, fun i hi0 ↦ ?_⟩
      have hi : i < 20 := hi0
      have e : ∀ o j : Nat, addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 j =
          addrOf topologyLabel + BitVec.ofNat 64 (o + j) := fun o j ↦ addr_add _ _ _
      by_cases h8 : i < 8
      · exact hp.1 i h8
      by_cases h16 : i < 16
      · have := hq.1 (i - 8) (by omega)
        rwa [e, show 8 + (i - 8) = i by omega] at this
      · have := hw.1 (i - 16) (by omega)
        rwa [e, show 16 + (i - 16) = i by omega] at this
    · exact ⟨hg.2.1, hg.1.1⟩
  · refine List.pairwise_pair.mpr ?_
    show Apart (fb m) 744 c 8
    exact apart_of_inRange (by decide) (by decide) (fb_noWrap h.rtp) h.cNw fun q hq hq' ↦
      (h.cOff q hq').1 (fb_sr0 h.rtp hq)
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · show Apart (fb m) 744 (reg m .rdi) 8
      exact apart_of_inRange (by decide) (by decide) (fb_noWrap h.rtp) h.dNw fun q hq hq' ↦
        (h.dOff q hq').1 (fb_sr0 h.rtp hq)
    · show Apart (fb m) 744 (addrOf topologyLabel) 20
      exact apart_of_inRange (by decide) (by decide) (fb_noWrap h.rtp) h.tNw fun q hq hq' ↦
        (h.tOff q hq').1 (fb_sr0 h.rtp hq)
    · show Apart (fb m) 744 (gotAddr "malloc") 8
      exact apart_of_inRange (by decide) (by decide) (fb_noWrap h.rtp) hg.2.1 fun q hq hq' ↦
        (got_mine h.rtp hmal hq').2.2 (fb_sr0 h.rtp hq)
    · show Apart c 8 (reg m .rdi) 8
      exact apart_of_inRange (by decide) (by decide) h.cNw h.dNw fun q hq hq' ↦ (h.dOff q hq').2 hq
    · show Apart c 8 (addrOf topologyLabel) 20
      exact apart_of_inRange (by decide) (by decide) h.cNw h.tNw fun q hq hq' ↦ (h.tOff q hq').2 hq
    · show Apart c 8 (gotAddr "malloc") 8
      refine apart_of_inRange (by decide) (by decide) h.cNw hg.2.1 fun q hq hq' ↦ ?_
      obtain ⟨i, hi, rfl⟩ := exists_of_inRange hq'
      exact h.cGot _ hmal i hi hq

/-- The entry matches its symbolic state, for the counts `p` and `q` that `TOPOLOGY` holds, the values of `a` and
`b`. -/
theorem entry_match {T : Nat} (h : ClosurePre rt Sc σ c P T m) {v : Nat → BitVec 64} (hv : v 0 = P) {p q : Nat}
    {a b : Sym} (ha : a.eval (entryE k m c v) = BitVec.ofNat 64 p) (hb' : b.eval (entryE k m c v) = BitVec.ofNat 64 q)
    (hp : WordAt m.dmem (addrOf topologyLabel) 8 p) (hq : WordAt m.dmem (addrOf topologyLabel + 8#64) 8 q)
    (hw : WordAt m.dmem (addrOf topologyLabel + 16#64) 4 0) : Match (entryE k m c v) (entryS a b) m := by
  have hg := (h.rtp.2.2.2.2.1.1 "malloc" (by decide)).1
  have hb : Match (entryE k m c v) (initRo [2, 3, 4] [744, 8, 8, 20, 8] [(.rsp, .ptr 0 736), (.rdi, .ptr 2 0)]
      [(topologyLabel, 3), (gotLabel "malloc", 4)]) m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial trivial
    · show rspOf m = fb m + BitVec.ofInt 64 736
      rw [show BitVec.ofInt 64 736 = BitVec.ofNat 64 736 by decide, BitVec.sub_add_cancel]
    · exact (ptr0_eval (entryE k m c v) 2).symm
  refine (((((hb.withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes
    ?_).withKnownBytes ?_
  · exact known_word (x := c.toNat) (wz h.data) (by decide) ((ptr0_eval _ 1).trans (ofNat_toNat64 c).symm)
  · exact known_word (x := P.toNat) (wz h.cap) (by decide) (hv.trans (ofNat_toNat64 P).symm)
  · exact known_word (x := (Kraken.label! "malloc").toBitVec.toNat) (wz hg) (by decide) (ofNat_toNat64 _).symm
  · exact known_word (x := p) (wz hp) (by decide) ha
  · exact known_word (x := q) hq (by decide) hb'
  · exact known_word (x := 0) hw (by decide) rfl

/-- **At `malloc`'s call**: the run's facts from the walk's leaf. -/
theorem malloc_leaf {T : Nat} (hT : T < 2 ^ 64) (h : ClosurePre rt Sc σ c P T m) {v : Nat → BitVec 64} (hv : v 0 = P)
    {Sy : SState} {a b e : Sym} (hS : AtMallocS Sy a b e) (ha : a.eval (entryE k m c v) = BitVec.ofNat 64 T)
    (hb : b.eval (entryE k m c v) = BitVec.ofNat 64 (24 * T)) (he : e.eval (entryE k m c v) = BitVec.ofNat 64 T)
    {st : MachineState} (hm : Match (entryE k m c v) Sy st.data) (hdf : st.data.df = m.df) :
    Inv rt Sc σ c P T m σ st.data ∧ rspOf st.data = fb m ∧ reg st.data .rdi = BitVec.ofNat 64 (24 * T) ∧
      reg st.data .r14 = BitVec.ofNat 64 (24 * T) ∧ reg st.data .r15 = BitVec.ofNat 64 T := by
  obtain ⟨hmem, hrsp, hrdi, hr14, hr15⟩ := hS
  have hwf := entry_wf (k := k) h v
  have hso := same_of_covers hm hwf (L := [(0, 0, 736), (1, 0, 8)]) (by rw [hmem]; exact coverMalloc a)
  have hso' : SameOutside m.dmem st.data.dmem (fun q ↦ InRange (fb m + BitVec.ofNat 64 0) 736 q ∨ InRange c 8 q) := by
    refine fun q hq ↦ hso q fun ⟨x, hx, hin⟩ ↦ hq ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl hin
    · refine .inr ?_
      have hin' : InRange (c + BitVec.ofNat 64 0) 8 q := hin
      rwa [BitVec.add_zero] at hin'
  have hb0 : (entryE k m c v).regions[0]? = some (fb m, 744) := rfl
  refine ⟨⟨hdf.trans h.df, ?_, hole_walk hm hwf rfl, ?_, ?_, ?_, rfl, rfl⟩, ?_, (hm.regs _ _ hrdi).trans hb,
    (hm.regs _ _ hr14).trans hb, (hm.regs _ _ hr15).trans he⟩
  · refine frame_step (Frame.refl h.rtp) (hm.kept_ro hwf) hso' (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
    · rcases hq with hq | hq
      · exact ⟨.inl (fb_s h.rtp (by decide) (by decide) hq),
          (stack_mine h.rtp (fb_sr h.rtp (by decide) (by decide) hq)).2⟩
      · exact ⟨.inr (.inl (.inl hq)), (h.cOff q hq).2⟩
    · rcases hq with hq | hq
      · exact h.rtp.2.2.2.2.2 l hl i hi (fb_sr h.rtp (by decide) (by decide) hq)
      · exact h.cGot l hl i hi hq
  · refine wordAt_leaf hm (v := a) hb0 (by decide) (by decide) hT ha fun i hi ↦ ?_
    rw [hmem]
    exact find40 a i hi
  · exact wordAt_leaf hm (v := .var 0) hb0 (by decide) (by decide) P.isLt (hv.trans (ofNat_toNat64 P).symm)
      (by rw [hmem]; exact find152 a)
  · have hs : ∀ (r : Reg64) (o : Nat), o + 8 ≤ 744 → (∀ i < 8, findWrite 0 (o + i) Sy.mem = some (.reg r, i)) →
        WordAt st.data.dmem (fb m + BitVec.ofNat 64 o) 8 (m.regs.get64 r).toNat := fun r o ho hf ↦
      wordAt_leaf hm (v := .reg r) hb0 ho (by decide) (m.regs.get64 r).isLt (ofNat_toNat64 _).symm hf
    intro x hx
    have hb := saves_off x hx
    exact hs _ _ (by omega) (by rw [hmem]; exact findSaves a x hx)
  · exact (hm.regs _ _ hrsp).trans (ptr0_eval _ 0)

/-- What a cut's run reaches: an end in `E`, or the callee `l`'s entry, returning to directive `j`, with `Q` there. -/
@[expose] def Reach (E : MachineState → Prop) (k : Nat) (l : Label) (j : Nat) (Q : MachineData → Prop) (st : MachineState) : Prop :=
  E st ∨ (st.pc = Kraken.label! l ∧ retOf st.data = Host.addrOf (k + j) ∧ Q st.data)

/-- **From the entry to `malloc(24)`.** -/
theorem to_malloc (hp : NativeRustcX64.Placed code k) (hE : ClosureEnds T P E) (h : ClosurePre rt Sc σ c P 1 m) :
    Eventually (step1 Host.exe) (Reach E k "malloc" 35 fun d ↦ Inv rt Sc σ c P 1 m σ d ∧ rspOf d = fb m ∧
      reg d .rdi = 24#64 ∧ reg d .r14 = 24#64 ∧ reg d .r15 = 1#64) ⟨m, Host.addrOf (k + 0)⟩ := by
  obtain ⟨p, q, hwp, hwq, hw0, hT, -⟩ := h.topo
  have hwf := entry_wf (k := k) h fun _ ↦ P
  have hstop : ∀ st : MachineState, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 P P) (BitVec.ofNat 64 0) = true →
      st.pc = Host.addrOf (k + 664) → rspOf st.data = fb m + 8#64 →
      Kept m.dmem st.data.dmem → Eventually (step1 Host.exe) E st := fun st h0 h1 h2 h3 ↦
    empty_at hp h.rtp hE (zero_of_test h0) h1 h2 (kept_off h3)
  have hpq : (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by omega
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Eventually.bind (walk_df hp wA hwf (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial) rfl
      (entry_match h rfl (v := fun _ ↦ P) rfl rfl hwp hwq hw0)) fun st ⟨lf, hlf, hh, hdf⟩ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact (hstop st hh.2.1.1 hh.2.2 ((hh.1.regs _ _ wA_rsp).trans (rsp8 rfl)) (hh.1.kept_ro hwf)).mono fun _ h ↦ .inl h
    · exact .done _ (.inr ⟨hh.2.2.1, hh.2.2.2, malloc_leaf (by decide) h rfl wA_call rfl rfl rfl hh.1 hdf⟩)
  · refine Eventually.bind (walk_df hp wB hwf (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial) rfl
      (entry_match h rfl (v := fun _ ↦ P) rfl rfl hwp hwq hw0)) fun st ⟨lf, hlf, hh, hdf⟩ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact (hstop st hh.2.1.1 hh.2.2 ((hh.1.regs _ _ wB_rsp).trans (rsp8 rfl)) (hh.1.kept_ro hwf)).mono fun _ h ↦ .inl h
    · exact .done _ (.inr ⟨hh.2.2.1, hh.2.2.2, malloc_leaf (by decide) h rfl wB_call rfl rfl rfl hh.1 hdf⟩)

/-- The frame alone, as an environment at `d`. -/
theorem frame_wf (h : RtPre rt (Sc + 736) σ m) {d : MachineData} (hk : KeptOff σ.own m.dmem d.dmem) (ret : BitVec 64) :
    (Env.ofMachine d [(fb m, 744)] (fun _ ↦ 0) ret).WFRo :=
  (Env.wf_of (env := Env.ofMachine d [(fb m, 744)] (fun _ ↦ 0) ret)
    ⟨⟨fb_mapped h hk, fb_noWrap h⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo

/-- **`malloc` failed**: `raw_vec::handle_error`. -/
theorem malloc_failed (hp : NativeRustcX64.Placed code k) (h : RtPre rt (Sc + 736) σ m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 35)) (hr : rspOf st.data = fb m + 8#64) (hax : reg st.data .rax = 0)
    (hk : KeptOff σ.own m.dmem st.data.dmem) (href : Host.refuses) : Eventually (step1 Host.exe) AllocStop st := by
  refine walk_cases hp wF (frame_wf h hk (Host.addrOf (k + 743)).toBitVec) (by
    intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf; rfl) hpc ?_ fun lf hlf st' hh ↦ ?_
  · refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, hax, trivial⟩ trivial trivial trivial
    exact hr.trans (rsp8 rfl).symm
  · simp only [List.mem_singleton] at hlf
    subst hlf
    refine .done _ ⟨.inr ⟨hh.2.2.1, ?_⟩, href⟩
    rw [show reg st'.data .rdi = _ from hh.1.regs .rdi _ wF_rdi]
    exact (by decide : (8#64 : BitVec 64) ≠ 0)

/-- The regions after `malloc`. -/
abbrev arrayR (m : MachineData) (w : BitVec 64) : List (BitVec 64 × Nat) :=
  [(fb m, 744), (w, 24), (gotAddr "posix_memalign", 8)]

/-- What holds at `posix_memalign`'s call. -/
structure AtPosix [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (c P : BitVec 64) (m : MachineData)
    (σ1 : RtState) (w : BitVec 64) (d : MachineData) : Prop where
  inv : Inv rt Sc σ c P 1 m σ1 d
  rsp : rspOf d = fb m
  rdi : reg d .rdi = fb m + BitVec.ofNat 64 248
  rsi : reg d .rsi = 128#64
  rdx : reg d .rdx = 640#64
  rbx : reg d .rbx = w
  r14 : reg d .r14 = 1#64
  r15 : reg d .r15 = 1#64
  blk : Blk σ m σ1 d w 24
  once : WordAt d.dmem (w + BitVec.ofNat 64 8) 4 3

/-- **From `malloc`'s return with a block to `posix_memalign(out, 128, 640)`**: the one `Worker` written. -/
theorem to_posix (hp : NativeRustcX64.Placed code k) (hA : ∀ st, AllocStop st → E st) (h : RtPre rt (Sc + 736) σ m) {st : MachineState}
    {w : BitVec 64} (hpc : st.pc = Host.addrOf (k + 35)) (hr : rspOf st.data = fb m + 8#64)
    (hi : Inv rt Sc σ c P 1 m σ1 st.data) (hb : Blk σ m σ1 st.data w 24) (hax : reg st.data .rax = w)
    (h14 : reg st.data .r14 = 24#64) (h15 : reg st.data .r15 = 1#64) :
    Eventually (step1 Host.exe) (Reach E k "posix_memalign" 94 (AtPosix rt Sc σ c P m σ1 w)) st := by
  have hsym : "posix_memalign" ∈ runtimeSyms := by decide
  have h1 := h.1.1
  have hgs := hi.fr.2.2.2.2.2.1.1 _ hsym
  have hstk : ∀ q, InRange (fb m) 744 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦
    stack_mine h (fb_sr0 h hq)
  let env : Env := { Env.ofMachine st.data (arrayR m w) (fun _ ↦ 0) (Host.addrOf (k + 94)).toBitVec with
    roRegions := [2] }
  have hwf : env.WFRo := by
    refine wfro_split (W := [(fb m, 744), (w, 24)]) (R := [(gotAddr "posix_memalign", 8)]) rfl
      (fun r hr hl ↦ ?_) ?_ ?_ ?_
    · have hr' : r ∉ ([2] : List Nat) := hr
      have hl' : r < 3 := hl
      simp only [List.mem_singleton] at hr'
      show r < 2
      omega
    · intro x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨fb_noWrap h, fb_mapped h hi.fr.off⟩
      · exact ⟨hb.2.1, hb.1⟩
      · exact ⟨hgs.2.1, hgs.1.1⟩
    · refine List.pairwise_pair.mpr ?_
      show Apart (fb m) 744 w 24
      exact apart_of_inRange (by decide) (by decide) (fb_noWrap h) hb.2.1 fun q hq hq' ↦
        hb.off (hstk q hq).1 (hstk q hq).2 hq'
    · intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      subst hy
      rcases hx with rfl | rfl
      · show Apart (fb m) 744 (gotAddr "posix_memalign") 8
        exact apart_of_inRange (by decide) (by decide) (fb_noWrap h) hgs.2.1 fun q hq hq' ↦
          (got_mine h hsym hq').2.2 (fb_sr0 h hq)
      · show Apart w 24 (gotAddr "posix_memalign") 8
        exact apart_of_inRange (by decide) (by decide) hb.2.1 hgs.2.1 fun q hq hq' ↦
          hb.off (got_mine h hsym hq').1 (got_mine h hsym hq').2.1 hq
  have hm : Match env arrayS st.data := by
    have hbm : Match env (initRo [2] [744, 24, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r14, .lit 24),
        (.r15, .lit 1)] [(gotLabel "posix_memalign", 2)]) st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, h14, h15, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
      · exact hr.trans (rsp8 rfl).symm
      · exact hax.trans (ptr0_eval env 1).symm
    refine (hbm.withKnownBytes ?_).withKnownBytes ?_
    · exact known_word (x := 1) hi.w40 (by decide) rfl
    · exact known_word (x := (Kraken.label! "posix_memalign").toBitVec.toNat) (wz hgs.1) (by decide)
        (ofNat_toNat64 _).symm
  refine Eventually.bind (walk_df hp wW hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) hpc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · refine (raw_at hp h hh.2.2 ((hh.1.regs _ _ wW_rsp).trans (rsp8 rfl)) fun q ho hq ↦
      hh.1.kept_ro hwf q (hi.fr.off q ho hq)).mono fun _ h ↦ .inl (hA _ h)
  have hm' : Match env wW.S1 st'.data := hh.1
  obtain ⟨hrsp, hrdi, hrsi, hrdx, hrbx, hr14, hr15⟩ := wW_regs
  have hso := same_of_covers hm' hwf (L := [(0, 0, 8), (0, 248, 8), (1, 0, 24)]) (by rw [wW_mem]; decide)
  have hso' : SameOutside st.data.dmem st'.data.dmem (fun q ↦ (InRange (fb m + BitVec.ofNat 64 0) 8 q ∨
      InRange (fb m + BitVec.ofNat 64 248) 8 q) ∨ InRange w 24 q) := by
    refine fun q hq ↦ hso q fun ⟨x, hx, hin⟩ ↦ hq ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact .inl (.inl hin)
    · exact .inl (.inr hin)
    · refine .inr ?_
      have hin' : InRange (w + BitVec.ofNat 64 0) 24 q := hin
      rwa [BitVec.add_zero] at hin'
  have hstk2 : ∀ q, (InRange (fb m + BitVec.ofNat 64 0) 8 q ∨ InRange (fb m + BitVec.ofNat 64 248) 8 q) →
      scratch m (Sc + 736) q ∧ scratchRet m (Sc + 736) q := fun q hq ↦ hq.elim
    (fun hq ↦ ⟨fb_s h (by decide) (by decide) hq, fb_sr h (by decide) (by decide) hq⟩)
    fun hq ↦ ⟨fb_s h (by decide) (by decide) hq, fb_sr h (by decide) (by decide) hq⟩
  -- a word of the frame off the two the walk writes
  have hword : ∀ o v, o + 8 ≤ 744 → 8 ≤ o → (o + 8 ≤ 248 ∨ 256 ≤ o) →
      WordAt st.data.dmem (fb m + BitVec.ofNat 64 o) 8 v → WordAt st'.data.dmem (fb m + BitVec.ofNat 64 o) 8 v :=
    fun o v ho ho8 ho2 hw ↦ hw.of_agree fun i hi' ↦ hso' _ fun hq ↦ by
      have hin := inRange_ofNat (a := fb m + BitVec.ofNat 64 o) hi' (by omega)
      have e := (fb_in h ho (by omega)).1 hin
      have hs := stack_mine h (fb_sr h ho (by omega) hin)
      rcases hq with (hq | hq) | hq
      · have := (fb_in h (by decide) (by decide)).1 hq; omega
      · have := (fb_in h (by decide) (by decide)).1 hq; omega
      · exact hb.off hs.1 hs.2 hq
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept_ro hwf
  refine .done _ (.inr ⟨hh.2.2.1, hh.2.2.2, ⟨⟨hdf.trans hi.df, ?_, hi.hole.trans (hole_walk hm' hwf rfl),
    hword 40 _ (by decide) (by decide) (by decide) hi.w40, hword 152 _ (by decide) (by decide) (by decide) hi.w152,
    fun x hx ↦ ?_, hi.threads⟩, (hm'.regs _ _ hrsp).trans (ptr0_eval env 0), hm'.regs _ _ hrdi, hm'.regs _ _ hrsi,
    hm'.regs _ _ hrdx, (hm'.regs _ _ hrbx).trans (ptr0_eval env 1), hm'.regs _ _ hr14, hm'.regs _ _ hr15,
    ⟨fun i hi' ↦ hk' _ (hb.1 i hi'), hb.2⟩, ?_⟩⟩)
  · refine frame_step hi.fr hk' hso' (fun q hq ↦ ?_) fun l hl i hi' hq ↦ ?_
    · rcases hq with hq | hq
      · have hs := stack_mine h (hstk2 q hq).2
        exact ⟨.inl (hstk2 q hq).1, frame_own hi.fr hs.1 hs.2⟩
      · refine ⟨.inr (.inr (hb.new hq)), ?_⟩
        obtain ⟨i, hi', rfl⟩ := exists_of_inRange hq
        exact (hb.2.2 i hi').2
    · have hg := got_mine h hl (inRange_ofNat hi' (by omega))
      rcases hq with hq | hq
      · exact hg.2.2 (hstk2 _ hq).2
      · exact hb.off hg.1 hg.2.1 hq
  · have hx' := saves_off x hx
    exact hword _ _ (by omega) (by omega) (by omega) (hi.sv x hx)
  · exact wordAt_leaf hm' (r := 1) (v := .lit 3) rfl (by decide) (by decide) (by decide) rfl (by rw [wW_mem]; decide)

/-- **`posix_memalign` failed**: `handle_alloc_error`. -/
theorem posix_failed (hp : NativeRustcX64.Placed code k) (h : RtPre rt (Sc + 736) σ m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 94)) (hr : rspOf st.data = fb m + 8#64)
    (hax : (reg st.data .rax).setWidth 32 ≠ 0) (hk : KeptOff σ.own m.dmem st.data.dmem) (href : Host.refuses) :
    Eventually (step1 Host.exe) AllocStop st := by
  have hwf := frame_wf h hk 0
  refine walk_cases hp wE hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) hpc ?_ fun lf hlf st' hh ↦ ?_
  · refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    exact hr.trans (rsp8 rfl).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact alloc_at (j' := 674) hp h s670 rfl hh.2.2
        ((hh.1.regs _ _ wE_rsp).trans (rsp8 rfl)) (fun q ho hq ↦ hh.1.kept_ro hwf q (hk q ho hq)) href
    · have hc : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))).eval
          (Env.ofMachine st.data [(fb m, 744)] (fun _ ↦ 0) 0) = false := hh.2.1.1
      rw [test32_eval] at hc
      simp only [Bool.not_eq_false', beq_iff_eq] at hc
      exact absurd hc hax

/-- **From `posix_memalign`'s return with a block to the closure's return**: the `Pool` written, its address stored in
`POOL`; with one thread the spawning loop is not entered. -/
theorem finish (hp : NativeRustcX64.Placed code k) (hA : ∀ st, AllocStop st → E st) (h : ClosurePre rt Sc σ c P 1 m) {st : MachineState}
    {w p : BitVec 64} (hpc : st.pc = Host.addrOf (k + 94)) (hr : rspOf st.data = fb m + 8#64)
    (hi : Inv rt Sc σ c P 1 m σ2 st.data) (hbw : Blk σ m σ2 st.data w 24) (hbp : Blk σ m σ2 st.data p 640)
    (hwp : Apart p 640 w 24) (hlive : σ2.live = (p, 640) :: (w, 24) :: σ.live)
    (hout : WordAt st.data.dmem (fb m + BitVec.ofNat 64 248) 8 p.toNat)
    (hbx : reg st.data .rbx = w) (h14 : reg st.data .r14 = 1#64) (h15 : reg st.data .r15 = 1#64)
    (honce : WordAt st.data.dmem (w + BitVec.ofNat 64 8) 4 3) (hal : p.toNat % 128 = 0) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ClosurePost rt Sc σ c P m st'.data) ∨ E st') st := by
  have h1 := h.rtp.1.1
  have h2 := h.rtp.1.2.1
  have hstk : ∀ q, InRange (fb m) 744 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦
    stack_mine h.rtp (fb_sr0 h.rtp hq)
  have hPm : ∀ q, InRange P 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦
    ⟨mapped_inRange h.poolMap hq, (h.pOff q hq).2⟩
  let env : Env := Env.ofMachine st.data [(fb m, 744), (P, 8), (p, 640)] (fun _ ↦ 0) 0
  have hwf : env.WFRo := by
    refine (Env.wf_of (env := env) ⟨⟨fb_mapped h.rtp hi.fr.off, fb_noWrap h.rtp⟩,
      ⟨fun i hi' ↦ hi.fr.off _ (hPm _ (inRange_ofNat hi' (by omega))).2 (h.poolMap i hi'), h.pNw⟩,
      ⟨hbp.1, hbp.2.1⟩, trivial⟩ ?_).toWFRo
    refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · show Apart (fb m) 744 P 8
        exact apart_of_inRange (by decide) (by decide) (fb_noWrap h.rtp) h.pNw fun q hq hq' ↦
          (h.pOff q hq').1 (fb_sr0 h.rtp hq)
      · show Apart (fb m) 744 p 640
        exact apart_of_inRange (by decide) (by decide) (fb_noWrap h.rtp) hbp.2.1 fun q hq hq' ↦
          hbp.off (hstk q hq).1 (hstk q hq).2 hq'
    · rw [List.mem_singleton] at he
      subst he
      show Apart P 8 p 640
      exact apart_of_inRange (by decide) (by decide) h.pNw hbp.2.1 fun q hq hq' ↦
        hbp.off (hPm q hq).1 (hPm q hq).2 hq'
  have hm : Match env poolS st.data := by
    have hb : Match env (init [744, 8, 640] [(.rsp, .ptr 0 8), (.r14, .lit 1), (.r15, .lit 1)]) st.data := by
      refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, h14, h15, trivial⟩ trivial trivial trivial
      exact hr.trans (rsp8 rfl).symm
    refine ((hb.withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_
    · exact known_word (x := 1) hi.w40 (by decide) rfl
    · exact known_word (x := P.toNat) hi.w152 (by decide) ((ptr0_eval env 1).trans (ofNat_toNat64 P).symm)
    · exact known_word (x := p.toNat) hout (by decide) ((ptr0_eval env 2).trans (ofNat_toNat64 p).symm)
  have hstop : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 670) → rspOf st'.data = fb m + 8#64 →
      Kept st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) E st' := fun st' e1 e2 e3 ↦
    (alloc_at (j' := 674) hp h.rtp s670 rfl e1 e2 fun q ho hq ↦ e3 q (hi.fr.off q ho hq)).mono fun _ ↦ hA _
  refine Eventually.bind (walk_df hp wR hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> trivial) hpc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · exact (hstop st' hh.2.2 ((hh.1.regs _ _ wR_rsp.1).trans (rsp8 rfl)) (hh.1.kept_ro hwf)).mono fun _ h ↦ .inr h
  · exact (hstop st' hh.2.2 ((hh.1.regs _ _ wR_rsp.2.1).trans (rsp8 rfl)) (hh.1.kept_ro hwf)).mono fun _ h ↦ .inr h
  have hm' : Match env wR.S2 st'.data := hh.1
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept_ro hwf
  have hso := same_of_covers hm' hwf (L := [(0, 136, 8), (1, 0, 8), (2, 0, 640)]) (by rw [wR_mem]; decide)
  have hso' : SameOutside st.data.dmem st'.data.dmem (fun q ↦ InRange (fb m + BitVec.ofNat 64 136) 8 q ∨
      InRange P 8 q ∨ InRange p 640 q) := by
    refine fun q hq ↦ hso q fun ⟨x, hx, hin⟩ ↦ hq ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact .inl hin
    · have hin' : InRange (P + BitVec.ofNat 64 0) 8 q := hin
      rw [BitVec.add_zero] at hin'
      exact .inr (.inl hin')
    · have hin' : InRange (p + BitVec.ofNat 64 0) 640 q := hin
      rw [BitVec.add_zero] at hin'
      exact .inr (.inr hin')
  have hfr : Fr rt σ σ2 (V Sc σ c P m) m st'.data := by
    refine frame_step hi.fr hk' hso' (fun q hq ↦ ?_) fun l hl i hi' hq ↦ ?_
    · rcases hq with hq | hq | hq
      · have hs := stack_mine h.rtp (fb_sr h.rtp (by decide) (by decide) hq)
        exact ⟨.inl (fb_s h.rtp (by decide) (by decide) hq), frame_own hi.fr hs.1 hs.2⟩
      · exact ⟨.inr (.inl (.inr hq)), frame_own hi.fr (hPm q hq).1 (hPm q hq).2⟩
      · refine ⟨.inr (.inr (hbp.new hq)), ?_⟩
        obtain ⟨i, hi', rfl⟩ := exists_of_inRange hq
        exact (hbp.2.2 i hi').2
    · have hg := got_mine h.rtp hl (inRange_ofNat hi' (by omega))
      rcases hq with hq | hq | hq
      · exact hg.2.2 (fb_sr h.rtp (by decide) (by decide) hq)
      · exact h.pGot l hl i hi' hq
      · exact hbp.off hg.1 hg.2.1 hq
  have hb1 : env.regions[1]? = some (P, 8) := rfl
  have hb2 : env.regions[2]? = some (p, 640) := rfl
  have hreg : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r := by
    have hs : ∀ x ∈ saves, st'.data.regs.get64 x.1 = m.regs.get64 x.1 := fun x hx ↦ by
      rw [hm'.regs _ _ (wR_saves x hx)]
      show env.load 0 x.2 8 = _
      rw [load_word (env := env) (r := 0) (hi.sv x hx), ofNat_toNat64]
    intro r hr'
    have hx : ∃ x ∈ saves, x.1 = r := by revert hr'; cases r <;> decide
    obtain ⟨x, hx, rfl⟩ := hx
    exact hs x hx
  refine .done _ (.inl ⟨?_, ?_, hdf.trans hi.df, hi.hole.trans (hole_walk hm' hwf rfl), σ2, p, w,
    rtPost_of_frame hreg hfr (fun _ h ↦ h), fun q hq ↦ (hfr.2.2.2.2.1 q hq).imp_right fun h ↦ h.elim id False.elim,
    hlive, ⟨fun i hi' ↦ hk' _ (hbp.1 i hi'), hbp.2⟩, ⟨fun i hi' ↦ hk' _ (hbw.1 i hi'), hbw.2⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, hal, ?_, ?_, hi.threads⟩)
  · -- the return address
    refine Eq.trans (show st'.pc = Int64.ofBitVec (env.load 0 736 8) from hh.2.2) (retOf_load (fun j hj ↦ ?_)
      fun j hj ↦ ?_)
    · exact (stack_mine h.rtp ((sr_iff h.rtp).2 (by rw [toNat_add_of_lt (by omega)]; omega))).1
    · have e : fb m + BitVec.ofNat 64 (736 + j) = rspOf m + BitVec.ofNat 64 j := by
        rw [← addr_add, BitVec.sub_add_cancel]
      show st.data.dmem.get? (fb m + BitVec.ofNat 64 (736 + j)) = _
      rw [e]
      have hn : (rspOf m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat + j := toNat_add_of_lt (by omega)
      have hs : scratchRet m (Sc + 736) (rspOf m + BitVec.ofNat 64 j) := (sr_iff h.rtp).2 (by omega)
      have hmine := stack_mine h.rtp hs
      refine hi.fr.get_eq hmine.2 (fun hv ↦ ?_) id hmine.1
      rcases hv with hv | (hv | hv) | hv | hv
      · rw [s_iff h.rtp] at hv; omega
      · exact (h.cOff _ hv).1 hs
      · exact (h.pOff _ hv).1 hs
      · exact hmine.2 hv
      · exact not_isNone_of_isSome hmine.1 hv
  · refine (hm'.regs _ _ wR_rsp.2.2).trans ?_
    show fb m + BitVec.ofInt 64 744 = _
    rw [show BitVec.ofInt 64 744 = BitVec.ofNat 64 (736 + 8) by decide, ← addr_add, BitVec.sub_add_cancel]
  · have := wordAt_leaf hm' (r := 1) (o := 0) (w := 8) (x := p.toNat) (v := .ptr 2 0) hb1 (by decide) (by decide)
      p.isLt ((ptr0_eval env 2).trans (ofNat_toNat64 p).symm) (by rw [wR_mem]; decide)
    rwa [BitVec.add_zero] at this
  · exact wordAt_leaf hm' (v := .lit 0) hb2 (by decide) (by decide) (by decide) rfl (by rw [wR_mem]; decide)
  · exact wordAt_leaf hm' (v := .lit 0) hb2 (by decide) (by decide) (by decide) rfl (by rw [wR_mem]; decide)
  · exact wordAt_leaf hm' (v := .lit 0) hb2 (by decide) (by decide) (by decide) rfl (by rw [wR_mem]; decide)
  · exact wordAt_leaf hm' (v := .reg .rbx) hb2 (by decide) (by decide) w.isLt (hbx.trans (ofNat_toNat64 w).symm)
      (by rw [wR_mem]; decide)
  · exact wordAt_leaf hm' (v := .lit 1) hb2 (by decide) (by decide) (by decide) rfl (by rw [wR_mem]; decide)
  · exact wordAt_leaf hm' (v := .lit 9223372036854775808) hb2 (by decide) (by decide) (by decide) rfl
      (by rw [wR_mem]; decide)
  · refine honce.of_agree fun i hi' ↦ hso' _ fun hq ↦ ?_
    have hin : InRange w 24 (w + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
      rw [addr_add]; exact inRange_ofNat (by omega) (by omega)
    rcases hq with hq | hq | hq
    · have hs := stack_mine h.rtp (fb_sr h.rtp (by decide) (by decide) hq)
      exact hbw.off hs.1 hs.2 hin
    · exact hbw.off (hPm _ hq).1 (hPm _ hq).2 hin
    · have e1 := (Sym.inRange_iff hbw.2.1).1 hin
      have e2 := (Sym.inRange_iff hbp.2.1).1 hq
      unfold Apart at hwp
      omega

/-- **`malloc(N)`** for the workers' array, called by a run with `n` threads: the block, or `raw_vec::handle_error`. -/
theorem malloc_step (hp : NativeRustcX64.Placed code k) (hA : ∀ st, AllocStop st → E st) (hmal : MallocSpec rt Sc) (h : RtPre rt (Sc + 736) σ m) (h16 : (rspOf m).toNat % 16 = 8) {n N : Nat}
    (h0 : 0 < N) (hN : N < 2 ^ 64) {st : MachineState} (hpc : st.pc = Kraken.label! "malloc")
    (hret : retOf st.data = Host.addrOf (k + 35)) (hi : Inv rt Sc σ c P n m σ st.data) (hr : rspOf st.data = fb m)
    (hdi : reg st.data .rdi = BitVec.ofNat 64 N) :
    Eventually (step1 Host.exe) (fun st' ↦ E st' ∨ (st'.pc = Host.addrOf (k + 35) ∧
      rspOf st'.data = fb m + 8#64 ∧ ∃ σ1, Inv rt Sc σ c P n m σ1 st'.data ∧
        Blk σ m σ1 st'.data (reg st'.data .rax) N ∧ σ1.live = (reg st'.data .rax, N) :: σ.live ∧
        ∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r)) st := by
  have hdn : (reg st.data .rdi).toNat = N := by rw [hdi]; exact toNat_ofNat_lt hN
  refine Eventually.bind (Spec.apply (hmal σ) hpc ⟨rtPre_below h hi.fr hr (Nat.le_refl _),
    by rw [hdn]; exact h0, (by call_rule hi.df)⟩) fun st2 ⟨hpc2, hr2, ⟨σ1, hpost, halt, hh⟩, hdf2⟩ ↦ ?_
  rw [hret] at hpc2
  rw [hr] at hr2
  have hng : NoGift σ σ1 st.data := fun q hq ↦ (hpost.2.2.2.2.1 q hq).imp_right fun h ↦ h.elim id False.elim
  have hi2 : Inv rt Sc σ c P n m σ1 st2.data := hi.call h hr hpost hng (fun _ h ↦ h.elim) hh hdf2
  rcases halt with ⟨h0, -, hr⟩ | ⟨-, hhd, -, hl⟩
  · exact (malloc_failed hp h hpc2 hr2 h0 hi2.fr.off hr).mono fun _ h ↦ .inl (hA _ h)
  rw [hdn] at hhd hl
  exact .done _ (.inr ⟨hpc2, hr2, σ1, hi2, blk_of_handed hi.fr hhd, hl, hpost.1.1⟩)

/-- **`posix_memalign(out, 128, 640)`** for the `Pool`, `out` the frame's slot at `248`, called by a run with `n`
threads: the block at `p`, or `handle_alloc_error`. -/
theorem posix_step (hp : NativeRustcX64.Placed code k) (hA : ∀ st, AllocStop st → E st) (hpos : PosixMemalignSpec rt Sc) (h : RtPre rt (Sc + 736) σ m) (h16 : (rspOf m).toNat % 16 = 8) {n : Nat}
    {st : MachineState} (hpc : st.pc = Kraken.label! "posix_memalign") (hret : retOf st.data = Host.addrOf (k + 94))
    (hi : Inv rt Sc σ c P n m σ1 st.data) (hr : rspOf st.data = fb m)
    (hdi : reg st.data .rdi = fb m + BitVec.ofNat 64 248) (hsi : reg st.data .rsi = 128#64)
    (hdx : reg st.data .rdx = 640#64) :
    Eventually (step1 Host.exe) (fun st' ↦ E st' ∨ (st'.pc = Host.addrOf (k + 94) ∧
      rspOf st'.data = fb m + 8#64 ∧ ∃ σ2 p, Inv rt Sc σ c P n m σ2 st'.data ∧
        RtPost rt Sc σ1 σ2 (InRange (fb m + BitVec.ofNat 64 248) 8) st.data st'.data ∧ NoGift σ1 σ2 st.data ∧
        Handed Sc σ1 σ2 (fun _ ↦ False) st.data st'.data p 640 ∧ σ2.live = (p, 640) :: σ1.live ∧
        WordAt st'.data.dmem (fb m + BitVec.ofNat 64 248) 8 p.toNat ∧ p.toNat % 128 = 0)) st := by
  have h1 := h.1.1
  have h2 := h.1.2.1
  have hslot : ∀ i < 8, scratchRet m (Sc + 736) (fb m + BitVec.ofNat 64 248 + BitVec.ofNat 64 i) := fun i hi ↦
    fb_sr h (n := 8) (by decide) (by decide) (inRange_ofNat hi (by omega))
  refine Eventually.bind (Spec.apply (hpos σ1) hpc ⟨⟨rtPre_below h hi.fr hr (Nat.le_refl _), ⟨7, by decide,
    (congrArg BitVec.toNat hsi).trans (by decide)⟩, ?_, ?_, ?_, ?_, by rw [hdx]; decide⟩, (by call_rule hi.df)⟩)
    fun st4 ⟨hpc4, hr4, ⟨σ2, halt, hh4⟩, hdf4⟩ ↦ ?_
  · rw [hdi]; exact fun i hi' ↦ hi.fr.off _ (stack_mine h (hslot i hi')).2 (stack_mine h (hslot i hi')).1
  · rw [hdi]; unfold NoWrap; rw [toNat_add_of_lt (by rw [fb_toNat h]; omega), fb_toNat h]; omega
  · rw [hdi]
    intro i hi'
    have hs := stack_mine h (hslot i hi')
    refine ⟨frame_own hi.fr hs.1 hs.2, fun hq ↦ ?_⟩
    have e := (fb_in h (o := 248) (n := 8) (by decide) (by decide)).1 (inRange_ofNat hi' (by omega))
    rw [scratchRet_iff (by rw [hr, fb_toNat h]; omega) (by rw [hr, fb_toNat h]; omega), hr, fb_toNat h] at hq
    omega
  · rw [hdi]
    exact fun l hl i hi' hq ↦ h.2.2.2.2.2 l hl i hi' (fb_sr h (by decide) (by decide) hq)
  rw [hret] at hpc4
  rw [hr] at hr4
  rcases halt with ⟨-, p, hpost2, hng2, hout, hhd2, hal, hl2⟩ | ⟨hne, hpost2, -, href⟩
  rotate_left
  · exact (posix_failed hp h hpc4 hr4 hne (fun q ho hq ↦ hpost2.1.2 q (fun h' ↦
      h'.elim (frame_own hi.fr hq ho) id) (hi.fr.off q ho hq)) href).mono fun _ h ↦ .inl (hA _ h)
  rw [hdi] at hpost2 hout
  rw [hdx] at hhd2 hl2
  rw [hsi] at hal
  exact .done _ (.inr ⟨hpc4, hr4, σ2, p, hi.call h hr hpost2 hng2 (fun _ h ↦ h) hh4 hdf4, hpost2, hng2, hhd2, hl2,
    hout, hal⟩)

/-- **`POOL`'s closure with one thread meets its contract**, using the C library's two allocations with `Sc` bytes of
stack, its ends in `E`. No thread is created. -/
theorem closure_one_or (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (σ : RtState) (c P : BitVec 64) (hE : ClosureEnds 1 P E) :
    Fmt.SpecOr (step1 Host.exe) E (Kraken.label! poolOnceClosureLabel) (ClosurePre rt Sc σ c P 1) (ClosurePost rt Sc σ c P) := by
  intro m h
  rw [show poolOnceClosureLabel = entryLabel from rfl, hp.label entry_at, entry_zero]
  refine Eventually.bind (to_malloc hp hE h) fun st1 hst1 ↦ ?_
  rcases hst1 with hs | ⟨hpc1, hret1, hi1, hr1, hdi1, h141, h151⟩
  · exact .done _ (.inr hs)
  refine Eventually.bind (malloc_step hp hE.alloc hmal h.rtp h.al (N := 24) (by decide) (by decide) hpc1 hret1 hi1 hr1 hdi1)
    fun st2 hst2 ↦ ?_
  rcases hst2 with hs | ⟨hpc2, hr2, σ1, hi2, hbw, hl1, hsv⟩
  · exact .done _ (.inr hs)
  refine Eventually.bind (to_posix hp hE.alloc h.rtp hpc2 hr2 hi2 hbw rfl ((hsv .r14 rfl).trans h141)
    ((hsv .r15 rfl).trans h151)) fun st3 hst3 ↦ ?_
  rcases hst3 with hs | ⟨hpc3, hret3, a⟩
  · exact .done _ (.inr hs)
  refine Eventually.bind (posix_step hp hE.alloc hpos h.rtp h.al hpc3 hret3 a.inv a.rsp a.rdi a.rsi a.rdx) fun st4 hst4 ↦ ?_
  rcases hst4 with hs | ⟨hpc4, hr4, σ2, p, hi4, hpost2, hng2, hhd2, hl2, hout, hal⟩
  · exact .done _ (.inr hs)
  generalize hw : reg st2.data .rax = w at hbw a hl1
  have hbp : Blk σ m σ2 st4.data p 640 := blk_of_handed a.inv.fr hhd2
  -- the workers' array across the call
  obtain ⟨hbw4, hag⟩ := a.blk.call h.rtp a.rsp hpost2 hng2 fun q hq ↦ fb_sr h.rtp (by decide) (by decide) hq
  have honce : WordAt st4.data.dmem (w + BitVec.ofNat 64 8) 4 3 := a.once.of_agree fun i hi ↦
    hag _ (by rw [addr_add]; exact inRange_ofNat (by omega) (by omega))
  exact finish hp hE.alloc h hpc4 hr4 hi4 hbw4 hbp
    (apart_of_inRange (by decide) (by decide) hbp.2.1 a.blk.2.1 (a.blk.off_handed hhd2))
    (hl2.trans (congrArg (List.cons (p, 640)) hl1)) hout ((hpost2.1.1 .rbx rfl).trans a.rbx)
    ((hpost2.1.1 .r14 rfl).trans a.r14) ((hpost2.1.1 .r15 rfl).trans a.r15) honce hal

/-- **`POOL`'s closure with one thread meets its contract**, its ends the stop entries. -/
theorem closure_one (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (σ : RtState) (c P : BitVec 64) :
    SpecOrStop (Kraken.label! poolOnceClosureLabel) (ClosurePre rt Sc σ c P 1) (ClosurePost rt Sc σ c P) :=
  closure_one_or hp hmal hpos σ c P closureEnds_atStop

end Run

end

#guard_axioms closure_one_or
#guard_axioms closure_one

end ProverAsm.Runtime.X64.PoolInit
