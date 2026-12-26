module

public import ProverX64V3Clmul.Pool.FinishCall.Drain
public import ProverX64V3Clmul.Pool.FinishCall.Cut

/-!
# `finish`'s fixups' dispatch in `segments::run`, from the cut to `drain`'s call (x86-64)

`fixups_site`: from the cut at `finish`'s first block (`L567`, directive `3625`), under `FixSite`
(the head's facts, the dispatching thread's, the frame's, the runtime's, the outputs' (`FixOuts`),
and, for two threads or more, a pool), the machine reaches a stop entry, or `drain`'s call with
everything `finishFixups_site_env` takes (`FixDrain`: `DrainPre`, `FixupsInv`, `RtAt`,
`TlsScratch`, the job's bytes and `drain`'s stack off the runtime's state and apart), or the inline
path (`FixInline`).

Memory from the cut's `d0` changes only in the stack (`stk`), `IN_TASK` and the pool's memory.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

section
variable [Kraken.Labels]

/-- The fixups' bytes off the frame: the segments' bytes `sb` the trampoline reads, the outputs, the
jump table, and the counts. -/
def FixFar (fx : Nat → List (BitVec 64 × Nat)) (base : BitVec 64) (L : Nat) (sb : BitVec 64 → Prop)
    (q : BitVec 64) : Prop :=
  sb q ∨ InRange base (584 * L) q ∨ InRange (addrOf fixupsJT) 24 q ∨ ∃ k < L, segReg fx k q

/-- **What the fixups' dispatch takes at the cut**, memory `d`: the head's facts (`HeadPre`); the
dispatching thread (`PubPre`); the frame's place (`R` 16-byte aligned; `FrameFit` keeps the job's
chain, the frame's `[704, 1048)`, off the last address, as `FixupsInv.low` asks), the futex
wake's and `drain`'s stacks within `S`; the stack data memory the runtime does not own, apart from
its GOT slots, the statics, the cell, `IN_TASK` and the counts; the runtime's state; the vtable's
`call` slot holding the trampoline; the outputs (`FixOuts`) and the jump table, not wrapping, the job's bytes off
the frame (`FixFar`) apart from the stack and `IN_TASK`; the workers' scratches (`TlsScratch`), the
stack, `IN_TASK`, the job's bytes and the statics off the runtime's state, the statics no count; for two threads or more, the pool
(`PPool`), off the runtime's state and apart from the job's bytes. -/
structure FixSite (rt : Runtime) (S Sw Sd : Nat) (R it cell base : BitVec 64) (L T w0 : Nat)
    (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (sb : BitVec 64 → Prop) (d : DataMem) : Prop where
  head : HeadPre R it base L T d
  pub : PubPre T it cell w0 σ d
  frame : FrameFit S R
  align : R.toNat % 16 = 0
  sw : Sw ≤ S
  sd : Sd + drainFrame ≤ S
  lowOk : ∀ q, stk R S q → (d.get? q).isSome ∧ ¬ σ.own q
  got : GotApart (R - BitVec.ofNat 64 (S + 8)) (S + 2456)
  rt : RtAt rt σ d
  statLow : ∀ q, Statics q → ¬ stk R S q
  cellLow : ∀ i < 8, ¬ stk R S (cell + BitVec.ofNat 64 i)
  itLow : ¬ stk R S it
  vt : WordAt d (fixVtA + BitVec.ofNat 64 vtableCall) 8
    (Kraken.label! finishFixupsTrampoline).toBitVec.toNat
  vtNw : NoWrap fixVtA (vtableCall + 8)
  vtOff : ∀ i < 8, ¬ stk R S (fixVtA + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
    ¬ InRange it 1 (fixVtA + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  outs : FixOuts fx base L sb d
  jt : ∀ i < 6, JTEntryAt d i
  jtNw : NoWrap (addrOf fixupsJT) 24
  jtSeg : ∀ q, InRange (addrOf fixupsJT) 24 q → ∀ k < L, ¬ segReg fx k q
  frameSeg : ∀ q, stk R S q → ∀ k < L, ¬ segReg fx k q
  far : ∀ q, FixFar fx base L sb q → ¬ stk R S q ∧ ¬ InRange it 1 q
  tls : TlsScratch σ T tbs off lines d
  rtOff : ∀ q, stk R S q ∨ InRange it 1 q ∨ FixFar fx base L sb q → OffRt σ T tbs off lines q
  statOff : ∀ q, Statics q → OffRt σ T tbs off lines q
  statSeg : ∀ q, Statics q → ∀ k < L, ¬ segReg fx k q
  pool : 2 ≤ T → ∃ p wp, PPool fixVt S R it cell p wp T σ d ∧
    (∀ q, PoolMem p wp T d q → OffRt σ T tbs off lines q) ∧
    ∀ q, FixFar fx base L sb q → ¬ PoolMem p wp T d q

/-- What `finishFixups_site_env` takes at `drain`'s call, for the layout `F`, on `S` bytes of
`drain`'s stack. -/
def FixupsPre (S T : Nat) (vt cell : BitVec 64) (w0 : Nat) (rt : Runtime) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout) (m : MachineData) : Prop :=
  DrainPre S T (finishFixupsJob F.data vt F.w F.L) cell 0 w0 m ∧ FixupsInv fx F m.dmem ∧
    RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
    (∀ p, F.J fx p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
    ∀ p, scratchRet m (S + drainFrame) p → ¬ F.J fx p

end

section
variable [Host]

/-- **At `drain`'s call for the fixups' job**: `drain(p)` with the return address directive `3776`,
RSP the return slot, R13 `0`, the `Pool` as the join reads it (`JoinAt`), what
`finishFixups_site_env` takes (`FixupsPre`), the lock's address in the
frame at `80` and `IN_TASK`'s at `64`; memory kept from the cut's `d0`, changed only in the stack,
`IN_TASK` and the pool's memory, the `Pool` only at the publication's offsets, the workers' array
not; the pool's facts at the cut (`PPool`), off the runtime's state and apart from the job's bytes;
the frame's words `finOs` kept. -/
def FixDrain (k S Sd : Nat) (rt : Runtime) (σ : RtState) (R it cell base : BitVec 64) (L T w0 : Nat)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (sb : BitVec 64 → Prop) (p wp : BitVec 64) (d0 : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Kraken.label! drainLabel ∧ retOf st.data = Host.addrOf (k + 3776) ∧
    reg st.data .rsp = R - 8#64 ∧ reg st.data .rdi = p ∧ reg st.data .r13 = 0#64 ∧
    reg st.data .rbp = p ∧ JoinAt p st.data.dmem ∧ FixupsPre Sd T fixVtA cell w0 rt σ tbs off lines fx (fixLayout R base L T sb) st.data ∧
    WordAt st.data.dmem (R + 80#64) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat ∧
    WordAt st.data.dmem (R + 64#64) 8 it.toNat ∧
    Kept d0 st.data.dmem ∧ SameOutside d0 st.data.dmem (fun q ↦ stk R S q ∨ InRange it 1 q ∨ PoolMem p wp T d0 q) ∧
    (∀ i < poolBytes, ¬ PubOff i →
      st.data.dmem.get? (p + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i)) ∧
    (∀ q, InRange wp (workerBytes * T) q → st.data.dmem.get? q = d0.get? q) ∧
    2 ≤ T ∧ PPool fixVt S R it cell p wp T σ d0 ∧
    (∀ q, PoolMem p wp T d0 q → OffRt σ T tbs off lines q) ∧
    (∀ q, FixFar fx base L sb q → ¬ PoolMem p wp T d0 q) ∧ FWords finOs R d0 st.data.dmem

/-- **The fixups' inline path**, with fewer than two tasks or threads: with no outputs, at `L608`
(`3849`); else at the trampoline, called on `[0, n)` (RDI the environment `R + 704`, RSI `0`, RDX
`n`) with the return address directive `3847`, the job's invariant (`FixupsInv`), the runtime's
state and the workers' scratches in memory. Memory kept from the cut's `d0`, changed only in the
stack and `IN_TASK`, the frame's words `finOs` kept. -/
def FixInline (k S : Nat) (rt : Runtime) (σ : RtState) (R it base : BitVec 64) (L T : Nat)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (sb : BitVec 64 → Prop) (d0 : DataMem) (st : MachineState) :
    Prop :=
  (nTasksOf L T < 2 ∨ T < 2) ∧ Kept d0 st.data.dmem ∧
    SameOutside d0 st.data.dmem (fun q ↦ stk R S q ∨ InRange it 1 q) ∧
    FWords finOs R d0 st.data.dmem ∧ st.data.df = false ∧
    ((st.pc = Host.addrOf (k + 3849) ∧ L = 0 ∧ reg st.data .rsp = R ∧ reg st.data .rax = it) ∨
     (st.pc = Kraken.label! finishFixupsTrampoline ∧ 0 < L ∧ retOf st.data = Host.addrOf (k + 3847) ∧
      reg st.data .rsp = R - 8#64 ∧ reg st.data .rdi = R + 704#64 ∧ reg st.data .rsi = 0#64 ∧
      reg st.data .rdx = BitVec.ofNat 64 (nTasksOf L T) ∧
      FixupsInv fx (fixLayout R base L T sb) st.data.dmem ∧ RtAt rt σ st.data.dmem ∧
      TlsScratch σ T tbs off lines st.data.dmem))

end

/-! ## The frame's addresses -/

/-- The return slot and the futex wake's stack are below `R`. -/
theorem wakeSt_lt {S Sw : Nat} {R q : BitVec 64} (hF : FrameFit S R) (hsw : Sw ≤ S) (h : wakeSt R Sw q) :
    q.toNat < R.toNat := by
  have h3 := hF.hi
  have h4 := hF.lo
  have e := hF.wakeSt_toNat hsw
  have := q.isLt
  unfold wakeSt InRange at h
  rw [BitVec.toNat_sub, e] at h
  omega

/-- A frame window's bytes are at least `R + lo`. -/
theorem FrameFit.win_ge {S : Nat} {R q : BitVec 64} (h : FrameFit S R) {lo n : Nat}
    (hl : lo + n ≤ 2448) (hn : 0 < n) (hq : InRange (R + BitVec.ofNat 64 lo) n q) :
    R.toNat + lo ≤ q.toNat ∧ q.toNat < R.toNat + lo + n := by
  have hh := h.hi
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.off_toNat (by omega)]; omega),
    h.off_toNat (by omega)] at hq
  exact hq

/-- The frame's byte at `o ≥ lo + n` is not in the window at `lo`. -/
theorem FrameFit.not_win {S : Nat} {R : BitVec 64} (h : FrameFit S R) {lo n o : Nat}
    (hl : lo + n ≤ o) (ho : o < 2448) : ¬ InRange (R + BitVec.ofNat 64 lo) n (R + BitVec.ofNat 64 o) := by
  have hh := h.hi
  intro hin
  unfold InRange at hin
  rw [BitVec.toNat_sub, h.off_toNat ho, h.off_toNat (by omega)] at hin
  have := R.isLt
  omega

/-- The frame's byte at `o < lo` is not in the window at `lo`. -/
theorem FrameFit.not_win_lt {S : Nat} {R : BitVec 64} (h : FrameFit S R) {lo n o : Nat}
    (hl : lo + n ≤ 2448) (ho : o < lo) : ¬ InRange (R + BitVec.ofNat 64 lo) n (R + BitVec.ofNat 64 o) := by
  have hh := h.hi
  intro hin
  unfold InRange at hin
  rw [BitVec.toNat_sub, h.off_toNat (by omega), h.off_toNat (by omega)] at hin
  have := R.isLt
  have : (2 ^ 64 - (R.toNat + lo) + (R.toNat + o)) % 2 ^ 64 = 2 ^ 64 - (lo - o) := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  omega

/-- The frame's bytes are not in the return slot. -/
theorem FrameFit.not_ret {S : Nat} {R : BitVec 64} (h : FrameFit S R) {o : Nat} (ho : o < 2448) :
    ¬ InRange (R - 8#64) 8 (R + BitVec.ofNat 64 o) := by
  have hh := h.hi
  have h1 := h.fb
  have hl := h.lo
  intro hin
  unfold InRange at hin
  rw [BitVec.toNat_sub, h.off_toNat ho, h1] at hin
  have := R.isLt
  omega

/-- The environment's chain's words are in the frame's window `[704, 1048)`. -/
theorem chain_win [Kraken.Labels] {S : Nat} {R base : BitVec 64} {L T : Nat} {sb : BitVec 64 → Prop}
    (hF : FrameFit S R) {p : BitVec 64}
    (h : ∃ a, (a = (fixLayout R base L T sb).data ∨ a = (fixLayout R base L T sb).e + 8#64 ∨
      a = (fixLayout R base L T sb).v ∨ a = (fixLayout R base L T sb).v + 8#64 ∨
      a = (fixLayout R base L T sb).v + 16#64) ∧ InRange a 8 p) :
    InRange (R + 704#64) 344 p := by
  obtain ⟨a, ha, hin⟩ := h
  obtain ⟨c, rfl, hc1, hc2⟩ : ∃ c, a = R + BitVec.ofNat 64 c ∧ 704 ≤ c ∧ c + 8 ≤ 1048 := by
    simp only [fixLayout] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨704, rfl, by omega, by omega⟩
    · exact ⟨808, add_ofNat_add_ofNat _ _ _, by omega, by omega⟩
    · exact ⟨1024, rfl, by omega, by omega⟩
    · exact ⟨1032, add_ofNat_add_ofNat _ _ _, by omega, by omega⟩
    · exact ⟨1040, add_ofNat_add_ofNat _ _ _, by omega, by omega⟩
  have hh := hF.hi
  have := hF.win_ge (lo := c) (n := 8) (by omega) (by omega) hin
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.off_toNat (o := 704) (by omega)]; omega),
    hF.off_toNat (o := 704) (by omega)]
  omega

/-- The environment's chain survives a change of memory that keeps the frame's window `[704, 1048)`. -/
theorem envAt_of_agree [Kraken.Labels] {S : Nat} {R base : BitVec 64} {L T : Nat} {sb : BitVec 64 → Prop}
    (hF : FrameFit S R) {d d' : DataMem} (h : FinishFixupsEnvAt (fixLayout R base L T sb) d)
    (hag : ∀ q, InRange (R + 704#64) 344 q → d'.get? q = d.get? q) :
    FinishFixupsEnvAt (fixLayout R base L T sb) d' := by
  have hw : ∀ {a : BitVec 64} {v : Nat}, (a = (fixLayout R base L T sb).data ∨
      a = (fixLayout R base L T sb).e + 8#64 ∨ a = (fixLayout R base L T sb).v ∨
      a = (fixLayout R base L T sb).v + 8#64 ∨ a = (fixLayout R base L T sb).v + 16#64) →
      WordAt d a 8 v → WordAt d' a 8 v := fun ha hw ↦
    hw.of_agree fun i hi ↦ hag _ (chain_win hF ⟨_, ha, inRange_add (by decide) hi⟩)
  exact ⟨hw (.inl rfl) h.data, hw (.inr (.inl rfl)) h.view, hw (.inr (.inr (.inl rfl))) h.base,
    hw (.inr (.inr (.inr (.inl rfl)))) h.width, hw (.inr (.inr (.inr (.inr rfl)))) h.len⟩

/-! ## The job's invariant -/

/-- **The fixups' invariant** in memory `m` that keeps the job's bytes off the frame as at the cut
`d0` and the chain as at the publication's `dH`. -/
theorem fixupsInv_at [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {R it cell base : BitVec 64}
    {L T w0 : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {d0 dH m : DataMem}
    (h : FixSite rt S Sw Sd R it cell base L T w0 σ tbs off lines fx sb d0)
    (henv : FinishFixupsEnvAt (fixLayout R base L T sb) dH) (hk : Kept d0 m)
    (hfar : ∀ q, FixFar fx base L sb q → m.get? q = d0.get? q)
    (hchain : ∀ q, InRange (R + 704#64) 344 q → m.get? q = dH.get? q) :
    FixupsInv fx (fixLayout R base L T sb) m := by
  have hF := h.frame
  have hjt : ∀ i < 6, JTEntryAt m i := fun i hi ↦ by
    obtain ⟨v, hv, he⟩ := h.jt i hi
    refine ⟨v, hv.of_agree fun j hj ↦ hfar _ (.inr (.inr (.inl ?_))), he⟩
    rw [add_ofNat_ofNat _ rfl]
    exact inRange_add_ofNat _ (by omega) (by decide)
  refine fixupsInv_of (h.outs.of_agree hk fun q hq ↦ hfar q (.inl hq)) (envAt_of_agree hF henv hchain)
    hjt h.jtNw h.jtSeg fun p hp ↦ ?_
  have hw := chain_win hF hp
  have := hF.win_ge (lo := 704) (n := 344) (by decide) (by decide) hw
  exact ⟨by have := hF.hi; omega, h.frameSeg p (hF.win_stk (by decide) (by decide) hw)⟩

/-- **The job's bytes and `drain`'s stack off the runtime's state, and apart**, RSP the return slot. -/
theorem fixupsOff [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {R it cell base : BitVec 64}
    {L T w0 : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {d0 : DataMem}
    (h : FixSite rt S Sw Sd R it cell base L T w0 σ tbs off lines fx sb d0) {m : MachineData}
    (hrsp : rspOf m = R - 8#64) :
    (∀ p, (fixLayout R base L T sb).J fx p ∨ scratchRet m (Sd + drainFrame) p →
      OffRt σ T tbs off lines p) ∧
    ∀ p, scratchRet m (Sd + drainFrame) p → ¬ (fixLayout R base L T sb).J fx p := by
  have hF := h.frame
  have hsr : ∀ p, scratchRet m (Sd + drainFrame) p → wakeSt R (Sd + drainFrame) p := fun p hp ↦ by
    unfold scratchRet at hp; rw [hrsp] at hp; exact hp
  -- The job's bytes: the chain's, in the frame's window, or off the frame.
  have hJ : ∀ p, (fixLayout R base L T sb).J fx p →
      InRange (R + 704#64) 344 p ∨ FixFar fx base L sb p := by
    intro p hp
    rcases hp with ((hp | hp | hp | hp) | ⟨k, hk, hr⟩)
    · exact .inl (chain_win hF hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr ⟨k, hk, hr⟩)))
  refine ⟨fun p hp ↦ h.rtOff p ?_, fun p hp hj ↦ ?_⟩
  · rcases hp with hp | hp
    · rcases hJ p hp with hw | hf
      · exact .inl (hF.win_stk (by decide) (by decide) hw)
      · exact .inr (.inr hf)
    · exact .inl (wakeSt_stk hF h.sd (hsr p hp))
  · have hs := hsr p hp
    rcases hJ p hj with hw | hf
    · have := hF.win_ge (lo := 704) (n := 344) (by decide) (by decide) hw
      have := wakeSt_lt hF h.sd hs
      omega
    · exact (h.far p hf).1 (wakeSt_stk hF h.sd hs)

/-- The workers' scratches survive a change of memory off the runtime's state. -/
theorem TlsScratch.of_off [Kraken.Labels] {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d d' : DataMem} {C : BitVec 64 → Prop}
    (h : TlsScratch σ T tbs off lines d) (hk : Kept d d') (hs : SameOutside d d' C)
    (hC : ∀ q, C q → OffRt σ T tbs off lines q) : TlsScratch σ T tbs off lines d' := fun i hi ↦
  ⟨(h i hi).1.of_sameOutside hk hs fun j hj _ hc ↦
      (hC _ hc).2.2 i hi (.inl (inRange_add (by decide) hj)),
    (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.1,
    fun p hp ↦ ⟨hk p ((h i hi).2.2.2.2.2.1 p hp).1, ((h i hi).2.2.2.2.2.1 p hp).2⟩, (h i hi).2.2.2.2.2.2⟩

/-! ## The frame's words -/

/-- A frame byte is the stack's. -/
theorem frame_byte_stk {S : Nat} {R : BitVec 64} (hF : FrameFit S R) {o : Nat} (ho : o < 2448) :
    stk R S (R + BitVec.ofNat 64 o) :=
  hF.win_stk (lo := o) (n := 1) (by omega) (by decide)
    (by have := inRange_add (a := R + BitVec.ofNat 64 o) (n := 1) (i := 0) (by decide) (by decide)
        rwa [BitVec.add_zero] at this)

theorem finOs_cases {o i : Nat} (ho : o ∈ finOs) (hi : i < 8) :
    o + i < 80 ∨ (88 ≤ o + i ∧ o + i < 448) ∨ (984 ≤ o + i ∧ o + i < 1000) := by
  simp only [finOs, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Frame offset `o` in the frame's `[984, 1000)`. -/
theorem rm_of {R : BitVec 64} {o : Nat} (h1 : 984 ≤ o) (h2 : o < 1000) :
    InRange (R + 984#64) 16 (R + BitVec.ofNat 64 o) := by
  have e : R + BitVec.ofNat 64 o = R + 984#64 + BitVec.ofNat 64 (o - 984) := by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat, show 984 + (o - 984) = o by omega]
  rw [e]
  exact inRange_add (by decide) (by omega)

/-- **The head keeps the frame's words `finOs`.** -/
theorem fwords_head {S : Nat} {R it : BitVec 64} (hF : FrameFit S R) (hit : ¬ stk R S it)
    {d d' : DataMem}
    (hout : ∀ q, ¬ InRange (R + 448#64) 600 q → ¬ InRange it 1 q → d'.get? q = d.get? q)
    (hrm : ∀ q, InRange (R + 984#64) 16 q → d'.get? q = d.get? q) : FWords finOs R d d' := by
  intro o ho i hi
  have hs := frame_byte_stk hF (o := o + i) (by rcases finOs_cases ho hi with h | h | h <;> omega)
  have hnit : ¬ InRange it 1 (R + BitVec.ofNat 64 (o + i)) := fun hin ↦
    hit (eq_of_inRange_one hin ▸ hs)
  rcases finOs_cases ho hi with h | h | h
  · exact hout _ (hF.not_win_lt (lo := 448) (n := 600) (by decide) (by omega)) hnit
  · exact hout _ (hF.not_win_lt (lo := 448) (n := 600) (by decide) (by omega)) hnit
  · exact hrm _ (rm_of h.1 h.2)

/-- **The publication keeps the frame's words `os`**, apart from the lock's word at `lo`. -/
theorem fwords_pub {S Sw lo : Nat} {R p wp : BitVec 64} {T : Nat} {d d' : DataMem} {os : List Nat}
    (hF : FrameFit S R) (hsw : Sw ≤ S) (hl : lo + 8 ≤ 2448) (hT : 2 ≤ T)
    (hlow : ∀ q, PoolMem p wp T d q → ¬ stk R S q)
    (hs : SameOutside d d' (pubW lo R Sw p wp T d))
    (hos : ∀ o ∈ os, ∀ i < 8, o + i < 2448 ∧ (o + i < lo ∨ lo + 8 ≤ o + i)) : FWords os R d d' := by
  refine FWords.of_same hs fun o ho i hi hw ↦ ?_
  obtain ⟨hlt, hlo⟩ := hos o ho i hi
  have hst := frame_byte_stk hF hlt
  rcases hw with hw | hw | hw | hw
  · rcases hlo with h | h
    · exact hF.not_win_lt (lo := lo) (n := 8) (by omega) h hw
    · exact hF.not_win (lo := lo) (n := 8) h hlt hw
  · exact hlow _ ⟨hT, .inl hw⟩ hst
  · exact hlow _ (hw.poolMem hT) hst
  · exact not_wakeSt_off hF hsw hlt hw

/-! ## From the cut -/

section
variable [Host]

/-- **`finish`'s fixups' dispatch, from the cut** (`L567`, `3625`): under `FixSite`, the machine
reaches a stop entry, or `drain`'s call with what `finishFixups_site_env` takes (`FixDrain`), or the
inline path (`FixInline`). -/
theorem fixups_site {k : Nat} (hp : Placed Execute.SegmentsRun.code k) {rt : Runtime} {S Sw Sd : Nat}
    {R it cell base : BitVec 64} {L T w0 : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625)) (hrsp : rspOf st.data = R)
    (hdf : st.data.df = false)
    (h : FixSite rt S Sw Sd R it cell base L T w0 σ tbs off lines fx sb st.data.dmem)
    (hwake : FutexWakeSpec Sw) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ p wp, FixDrain k S Sd rt σ R it cell base L T w0 tbs off lines fx sb p wp st.data.dmem st') ∨
      FixInline k S rt σ R it base L T tbs off lines fx sb st.data.dmem st') st := by
  set d0 := st.data.dmem with hd0
  have hF := h.frame
  have hpub := h.pub
  have hT32 := h.head.T32
  have hL63 := h.head.L63
  have hw0 := chunkW_pos L T
  have hwle := chunkW_le L T
  refine Eventually.bind (head_spec hp hpc hrsp h.head) fun st1 h1 ↦ ?_
  rcases h1 with hs | ⟨hpc1, ho⟩
  · exact .done _ (.inl hs)
  set dH := st1.data.dmem with hdH
  have hwin : ∀ q, InRange (R + 448#64) 600 q → stk R S q := fun q hq ↦
    hF.win_stk (lo := 448) (by decide) (by decide) hq
  have hit : ∀ {q}, InRange it 1 q → q = it := fun hq ↦ eq_of_inRange_one hq
  -- Memory at the publication: the cut's, but in the stack and `IN_TASK`.
  have hag : ∀ q, ¬ stk R S q → ¬ InRange it 1 q → dH.get? q = d0.get? q := fun q h1 h2 ↦
    ho.out q (fun hw ↦ h1 (hwin q hw)) h2
  have hsH : SameOutside d0 dH (fun q ↦ stk R S q ∨ InRange it 1 q) := fun q hq ↦
    hag q (fun h' ↦ hq (.inl h')) fun h' ↦ hq (.inr h')
  have hownC : ∀ q, stk R S q ∨ InRange it 1 q → ¬ σ.own q := fun q hq ↦
    hq.elim (fun hs ↦ (h.lowOk q hs).2) fun hi ↦ hit hi ▸ hpub.itOwn
  have hgotC : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ (stk R S (gotAddr l + BitVec.ofNat 64 i) ∨
      InRange it 1 (gotAddr l + BitVec.ofNat 64 i)) := fun l hl i hi hq ↦
    hq.elim (h.got l hl i hi) (hpub.itGot l hl i hi)
  have hrtH : RtAt rt σ dH := RtAt.of_same h.rt ho.kept hsH hownC hgotC
  have hstat : ∀ q, Statics q → dH.get? q = d0.get? q := fun q hq ↦
    hag q (h.statLow q hq) fun hi ↦ hpub.itStatics (hit hi ▸ hq)
  have hy : PHyp fixVt finishFixupsTrampoline rt S Sw Sd R it cell T w0 σ dH :=
    { frame := hF, align := h.align, sw := h.sw, sd := h.sd
      lowOk := fun q hq ↦ ⟨ho.kept q (h.lowOk q hq).1, (h.lowOk q hq).2⟩
      got := h.got, rt := hrtH
      topo := TopologyAt.of_agree hpub.topo fun i hi ↦ hstat _ (.inl (inRange_add (by decide) hi))
      topoNw := hpub.topoNw, poolNw := hpub.poolNw, panicNw := hpub.panicNw
      tlt := by omega
      cellW := hpub.cellW.of_agree fun i hi ↦ hag _ (h.cellLow i hi)
        fun hi' ↦ hpub.itCell (hit hi' ▸ inRange_add (by decide) hi)
      w0 := hpub.w0, statLow := h.statLow, cellLow := h.cellLow, itLow := h.itLow
      vt := h.vt.of_agree fun i hi ↦ hag _ (h.vtOff i hi).1 (h.vtOff i hi).2
      vtNw := h.vtNw, vtOff := h.vtOff }
  -- The pool at the publication.
  have hpoolH : 2 ≤ T → ∀ p wp, PPool fixVt S R it cell p wp T σ d0 →
      (∀ q, PoolMem p wp T d0 q → dH.get? q = d0.get? q) ∧
      (∀ q, PoolMem p wp T dH q ↔ PoolMem p wp T d0 q) ∧ PPool fixVt S R it cell p wp T σ dH := by
    intro hT2 p wp hpp
    have hagP : ∀ q, PoolMem p wp T d0 q → dH.get? q = d0.get? q := fun q hq ↦
      hag q (hpp.lowPool q hq) fun hi ↦ hpp.pre.itApart (hit hi ▸ hq)
    have hiff : ∀ q, PoolMem p wp T dH q ↔ PoolMem p wp T d0 q :=
      poolMem_congr fun q hq ↦ hagP q ⟨hT2, .inr (.inl hq)⟩
    exact ⟨hagP, hiff, ⟨hpp.pre.of_agree hT2 (fun q hq ↦ hq.elim (hagP q) (hstat q)) hpp.pre.own,
      fun q hq ↦ hpp.lowPool q ((hiff q).mp hq), fun i hi hq ↦ hpp.vtPool i hi ((hiff _).mp hq)⟩⟩
  have hFar : ∀ q, FixFar fx base L sb q → dH.get? q = d0.get? q := fun q hq ↦
    hag q (h.far q hq).1 (h.far q hq).2
  have hchainS : ∀ q, InRange (R + 704#64) 344 q → stk R S q := fun q hq ↦
    hF.win_stk (lo := 704) (by decide) (by decide) hq
  have hchainGe : ∀ q, InRange (R + 704#64) 344 q → R.toNat + 704 ≤ q.toNat := fun q hq ↦
    (hF.win_ge (lo := 704) (n := 344) (by decide) (by decide) hq).1
  have hCoff : ∀ q, stk R S q ∨ InRange it 1 q → OffRt σ T tbs off lines q := fun q hq ↦
    h.rtOff q (hq.elim .inl fun hi ↦ .inr (.inl hi))
  have hfwH : FWords finOs R d0 dH := fwords_head hF h.itLow ho.out ho.rm
  have hLw : L + chunkW L T - 1 < 2 ^ 64 := by omega
  refine Eventually.bind (pub_spec hp hy (Q := fun p wp ↦ 2 ≤ T ∧ PPool fixVt S R it cell p wp T σ d0 ∧
      (∀ q, PoolMem p wp T d0 q → OffRt σ T tbs off lines q) ∧
      ∀ q, FixFar fx base L sb q → ¬ PoolMem p wp T d0 q) (fun hT2 ↦ ?_) hwake hw0 (by omega) hLw
    hpc1 ho.rsp (ho.df.trans hdf) rfl ho.rbx ho.r14 ho.r15) fun st2 h2 ↦ ?_
  · obtain ⟨p, wp, hpp, hQ⟩ := h.pool hT2
    exact ⟨p, wp, (hpoolH hT2 p wp hpp).2.2, hT2, hpp, hQ⟩
  set m := st2.data.dmem with hm
  rcases h2 with ⟨p, wp, ⟨hT2, hpp, hppOff, hppFar⟩, hc⟩ | ⟨hlt, hi⟩
  · -- `drain`'s call.
    obtain ⟨hpc2, hret2, hrsp2, hrdi2, hr132, hrbp2, hjoin2, hpre2, hrt2, hla2, hk2, hs2, hpk2, harr2⟩ := hc
    obtain ⟨hagP, hiff, hppH⟩ := hpoolH hT2 p wp hpp
    have hW : ∀ q, pubW 80 R Sw p wp T dH q → stk R S q ∨ PoolMem p wp T d0 q := by
      intro q hq
      rcases hq with hq | hq | hq | hq
      · exact .inl (hF.win_stk (lo := 80) (by decide) (by decide) hq)
      · exact .inr ⟨hT2, .inl hq⟩
      · exact .inr ((hiff q).mp (hq.poolMem hT2))
      · exact .inl (wakeSt_stk hF h.sw hq)
    have hsm : SameOutside d0 m (fun q ↦ stk R S q ∨ InRange it 1 q ∨ PoolMem p wp T d0 q) :=
      fun q hq ↦ by
        simp only [not_or] at hq
        rw [hs2 q fun hw ↦ (hW q hw).elim hq.1 hq.2.2]
        exact hag q hq.1 hq.2.1
    have hkm : Kept d0 m := fun q hq ↦ hk2 q (ho.kept q hq)
    have hchain : ∀ q, InRange (R + 704#64) 344 q → m.get? q = dH.get? q := fun q hq ↦ by
      refine hs2 q fun hw ↦ ?_
      have hge := hchainGe q hq
      rcases hw with hw | hw | hw | hw
      · have := (hF.win_ge (lo := 80) (n := 8) (by decide) (by decide) hw).2
        omega
      · exact hpp.lowPool q ⟨hT2, .inl hw⟩ (hchainS q hq)
      · exact hpp.lowPool q ((hiff q).mp (hw.poolMem hT2)) (hchainS q hq)
      · have := wakeSt_lt hF h.sw hw
        omega
    refine .done _ (.inr (.inl ⟨p, wp, hpc2, hret2, hrsp2, hrdi2, hr132, hrbp2, hjoin2,
      ⟨hpre2, fixupsInv_at h (ho.env sb) hkm (fun q hq ↦ hsm q fun hc ↦ ?_) hchain, hrt2,
        TlsScratch.of_off h.tls hkm hsm fun q hq ↦
          hq.elim (fun hs ↦ hCoff q (.inl hs)) fun hq ↦ hq.elim (fun hi ↦ hCoff q (.inr hi)) (hppOff q),
        fixupsOff h hrsp2⟩, hla2, ?_, hkm, hsm,
      fun i hi hP ↦ (hpk2 i hi hP).trans (hagP _ ⟨hT2, .inl (inRange_add (by decide) hi)⟩),
      fun q hq ↦ (harr2 q hq).trans (hagP q ⟨hT2, .inr (.inl hq)⟩), hT2, hpp, hppOff, hppFar,
      hfwH.trans (fwords_pub hF h.sw (by decide) hT2 (fun q hq ↦ hpp.lowPool q ((hiff q).mp hq)) hs2 (by decide))⟩))
    · rcases hc with hc | hc | hc
      · exact (h.far q hq).1 hc
      · exact (h.far q hq).2 hc
      · exact hppFar q hq hc
    · -- `IN_TASK`'s address, the frame's word at `64`.
      refine h.head.wIt.of_agree fun i hi ↦ ?_
      have e : R + 64#64 + BitVec.ofNat 64 i = R + BitVec.ofNat 64 (64 + i) := add_ofNat_add_ofNat _ _ _
      have hs : stk R S (R + 64#64 + BitVec.ofNat 64 i) := hF.win_stk (lo := 64) (n := 8) (by decide)
        (by decide) (inRange_add (by decide) hi)
      rw [hs2 _ fun hw ↦ ?_]
      · refine ho.out _ ?_ fun hi' ↦ h.itLow (hit hi' ▸ hs)
        rw [e]; exact hF.not_win_lt (lo := 448) (n := 600) (by omega) (by omega)
      · rcases hw with hw | hw | hw | hw
        · rw [e] at hw; exact hF.not_win_lt (lo := 80) (n := 8) (by omega) (by omega) hw
        · exact hpp.lowPool _ ⟨hT2, .inl hw⟩ hs
        · exact hpp.lowPool _ ((hiff _).mp (hw.poolMem hT2)) hs
        · rw [e] at hw; exact not_wakeSt_off hF h.sw (by omega) hw
  · -- The inline path.
    have hret : ∀ q, InRange (R - 8#64) 8 q → stk R S q ∧ q.toNat < R.toNat := fun q hq ↦ by
      have h1 := hF.fb
      have hl := hF.lo
      have := q.isLt
      refine ⟨hF.stk_of_frame ?_, ?_⟩
      · unfold InRange at hq ⊢; omega
      · unfold InRange at hq
        rw [BitVec.toNat_sub, h1] at hq
        omega
    rcases hi with ⟨hpc2, hL0, hd2, hrsp2, hdf2, hax2⟩ | ⟨hpc2, hL0, hret2, hrsp2, hrdi2, hrsi2, hrdx2, hdf2,
      hk2, hs2⟩
    · refine .done _ (.inr (.inr ⟨hlt, fun q hq ↦ by rw [hd2]; exact ho.kept q hq,
        fun q hq ↦ by rw [hd2]; exact hsH q hq, by rw [hd2]; exact hfwH, hdf2,
        .inl ⟨hpc2, hL0, hrsp2, (hax2 _ (hfwH.word (o := 64) (by decide) h.head.wIt)).trans
          (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])⟩⟩))
    · have hsm : SameOutside d0 m (fun q ↦ stk R S q ∨ InRange it 1 q) := fun q hq ↦ by
        rw [hs2 q fun hr ↦ hq (.inl (hret q hr).1)]
        exact hsH q hq
      have hkm : Kept d0 m := fun q hq ↦ hk2 q (ho.kept q hq)
      refine .done _ (.inr (.inr ⟨hlt, hkm, hsm,
        hfwH.trans (FWords.of_same hs2 fun o ho i hi ↦ hF.not_ret (by
          rcases finOs_cases ho hi with h | h | h <;> omega)),
        hdf2, .inr ⟨hpc2, hL0, hret2, hrsp2, hrdi2, hrsi2, hrdx2,
        fixupsInv_at h (ho.env sb) hkm (fun q hq ↦ hsm q fun hc ↦ hc.elim (h.far q hq).1 (h.far q hq).2)
          (fun q hq ↦ hs2 q fun hr ↦ by
            have := hchainGe q hq
            have := (hret q hr).2
            omega),
        RtAt.of_same h.rt hkm hsm hownC hgotC, TlsScratch.of_off h.tls hkm hsm hCoff⟩⟩))

end

end

end ProverX64V3Clmul.Pool.FinishCall
