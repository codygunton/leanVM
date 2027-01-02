module

public import ProverAsm.Commit.X64.Keep.PubCut
public import ProverAsm.Commit.X64.Keep.RunLink
public import ProverAsm.Commit.X64.Keep.SegLoad
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A sink call up to its first load of the `Once` word, while another claim can have the call open

The first two boundaries of a sink call on the model with the opener (`Keep/RunRep.lean`), and the segment between them.

- `RunJob`: what the job says of a call in the memory now: the machine's part of the call's precondition, the
  representation `RunRep`, and the job's clauses for the block at the model's memory. Each boundary holds it.
- `RunAt0`: the call is at its entry. `RunAt1`: right after `absorb`'s load of the `Once` word. EAX has the value that
  the load found; if it is `0`, the flags are allocated in the model. The callee-saved registers and the frame are as at
  the load (`ClaimFrame`), and the rest of memory can have changed since.
- `ClaimMove`: what a segment did to memory and to the ghost state.
- `leadAt_of_call`, `RunJob.lead`: what `absorb` asks up to that load (`AbsorbPreL`) holds at each such entry. If
  another claim has the call open, the word is RUNNING, and memory has no `BuilderAt`. Then the facts come from the
  memory with the word INCOMPLETE (`patch_word`), which represents the same state, and none of them is about the word.
- `RunJob.stack`: a run that writes the call's stack alone keeps `RunJob`.
- `run_seg0`: from `RunAt0` the segment ends in the load, an atomic access to the word (`SegEnd`), and then the call is
  at `RunAt1`; or it stops. The model takes no step. No step before the load reads a byte of the `OnceLock`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreL Xa PLd)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## Memory with the word INCOMPLETE -/

/-- Memory with the 4 bytes at `W` set to INCOMPLETE. -/
theorem patch_word (M : DataMem) (W : BitVec 64) :
    ∃ d', WordAt d' W 4 3 ∧ Kept M d' ∧ ∀ q, ¬InRange W 4 q → d'.get? q = M.get? q := by
  refine ⟨writeBytes M W (fun i ↦ UInt8.ofNat (3 / 256 ^ i)) 4, wordAt_of_digits (by decide) fun i hi ↦ ?_,
    kept_writeBytes _ _ _ _, fun q hq ↦ ?_⟩
  · rw [get?_writeBytes _ _ _ _ 4 (by decide), toNat_add_ofNat_sub W (by omega), ite_eq_left hi]
  · rw [get?_writeBytes _ _ _ _ 4 (by decide)]
    exact ite_eq_right hq

/-- The bytes of the header at 8, 312 and 320 are off the `Once` word at 304. -/
theorem off_lockWord (x : BitVec 64) {o i : Nat} (h : o + i < 304 ∨ 308 ≤ o + i) (hn : o + i < 328) :
    ¬InRange (x + BitVec.ofNat 64 304) 4 (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have := x.isLt
  simp only [InRange, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **What `absorb` asks up to its load does not depend on the `Once` word**: it holds in the memory of `m` if it holds
in a memory `d'` that agrees with it off the word. -/
theorem lead_of_word {st : Builder} {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)}
    {first : Nat} {xs : List K} {m : MachineData} {d' : DataMem}
    (h : AbsorbPreL rt S σ st np up ups fp first xs { m with dmem := d' }) (hrt : RtPre rt S σ m)
    (hk : Kept d' m.dmem) (hs : ∀ q, ¬InRange (reg m .rdi + BitVec.ofNat 64 304) 4 q → d'.get? q = m.dmem.get? q) :
    AbsorbPreL rt S σ st np up ups fp first xs m where
  run := hrt
  df := h.df
  pow := h.pow
  row := ProverAsm.Bus.X64.UsizeAt.of_eq h.row fun _ _ ↦ (hs _ (off_lockWord _ (by omega) (by omega))).symm
  leavesU := ProverAsm.Bus.X64.UsizeAt.of_eq h.leavesU fun _ _ ↦ (hs _ (off_lockWord _ (by omega) (by omega))).symm
  cutU := ProverAsm.Bus.X64.UsizeAt.of_eq h.cutU fun _ _ ↦ (hs _ (off_lockWord _ (by omega) (by omega))).symm
  header := fun i hi ↦ hk _ (h.header i hi)
  cut8 := h.cut8
  leaf := h.leaf
  rsi := h.rsi
  firstN := h.firstN
  rcx := h.rcx
  lenB := h.lenB
  regions := h.regions

/-- **Memory with the word INCOMPLETE again represents the model's state** while a call is open. -/
theorem RunOpen.patched {M M0 d' : DataMem} {s : DataMem × (Claim → RLoc)} {c : Claim}
    (h : RunOpen cx σ0 T sc lanes m0 pin a w M s c M0) (hw : WordAt d' (lockWord m0) 4 3)
    (hd : ∀ q, ¬InRange (lockWord m0) 4 q → d'.get? q = M.get? q) :
    readPRepAt cx σ0 T sc lanes m0 pin a w d' (dropRun s) := by
  refine readPRepAt_reads w M0 d' (dropRun s) h.rep fun q hq ↦ ?_
  rcases hq with hq | ⟨b, hb, -⟩
  · by_cases hi : InRange (lockWord m0) 4 q
    · rw [hw.byte4 (by decide) hi, h.cold.byte4 (by decide) hi]
    · exact (hd q hi).trans (h.same q hq hi)
  · have h0 : OnceDone (frameAt m0 1344) M0 := (mem_merkleHeap_iff.mp hb).1
    exact absurd (h.cold.2.symm.trans h0) (by decide)

/-! ## `absorb`'s precondition up to the load -/

/-- **A call of the sink is ready to run up to `absorb`'s load of the word**: the closure's environment word is data
memory and names the builder, and `AbsorbPreL` holds at `absorb`'s entry, for a builder of the context's shape. The block
passes `absorb`'s checks. -/
def LeadAt (rt : Runtime) (Ss : Nat) (σ : RtState) (m0 : MachineData) (pin : JPins) (cx : Ctx) (first : Nat)
    (xs : List K) (m : MachineData) : Prop :=
  NativeRustcX64.word m.dmem (reg m .rdi) = frameAt m0 1344 ∧ Mapped m.dmem (reg m .rdi) 8 ∧
    ∃ (b : Builder) (fp : Option (BitVec 64 × Nat)),
      (b.leaves = cx.lh ∧ b.cut = cx.sh.c ∧ b.numLeaves = 2 ^ cx.sh.h) ∧ Absorb.Whole b first xs fp ∧
      ∀ m1, Sink.Tail m m1 → AbsorbPreL rt Ss σ b pin.np pin.up pin.ups fp first xs m1

/-- **From memory that represents the model's state** (`readPRep`), the word INCOMPLETE or COMPLETE. -/
theorem leadAt_of_call (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    {first : Nat} {xs : List K} {m : MachineData} {s : DataMem × (Claim → MLoc)}
    (hc : SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ first xs m)
    (hf : RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ m.dmem)
    (hM : readPRep cx σ0 T sc lanes m0 pin w m.dmem s)
    (hP : (readJobP cx σ0 T sc lanes m0 msg pin a).Pre first xs s.1)
    (hD : ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Done s.1 first)
    (hF : (readJobP cx σ0 T sc lanes m0 msg pin a).Fits cx.sh.b first xs.length s.1) :
    LeadAt rt Ss σ m0 pin cx first xs m := by
  have hpre := readCallPre_of_prep h hS hps hfa hc hf hM hP hD hF
  have hpM := sinkCallPre_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hpre
  obtain ⟨-, hrdi, -, -, -, -, -, -, -, hHl, -⟩ := hc
  have hI := claimImage_of_readP h hRI hpM fun r hr ↦ hHl r (List.mem_append_right _ hr)
  have hrdi : reg m .rdi = frameAt m0 296 := hrdi
  obtain ⟨d0, x, hR, -, hA⟩ := apreW_of_sinkCallP h hS hps hcx hpM hI
  exact ⟨by rw [hrdi]; exact hI.env, by rw [hrdi]; exact hI.envm, x.1, _, repP_shape hR,
    whole_of_fits h hS hps hcx hM hF hR, fun m1 ht ↦ (hA m1 ht).lead⟩

omit [Host] in
/-- The closure's environment word is off the builder's `Once` word. -/
theorem env_off_lock {i : Nat} (hi : i < 8) : ¬InRange (lockWord m0) 4 (frameAt m0 296 + BitVec.ofNat 64 i) := by
  have := (rspOf m0).isLt
  simp only [lockWord, frameAt, off, mbOnce, InRange, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **While a call is open** (`RunOpen`), the word RUNNING. -/
theorem leadAt_of_open (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    {first : Nat} {xs : List K} {m : MachineData} {s : DataMem × (Claim → RLoc)} {c : Claim} {M0 : DataMem}
    (hc : SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ first xs m)
    (hf : RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ m.dmem)
    (hO : RunOpen cx σ0 T sc lanes m0 pin a w m.dmem s c M0)
    (hP : (readJobP cx σ0 T sc lanes m0 msg pin a).Pre first xs s.1)
    (hD : ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Done s.1 first)
    (hF : (readJobP cx σ0 T sc lanes m0 msg pin a).Fits cx.sh.b first xs.length s.1) :
    LeadAt rt Ss σ m0 pin cx first xs m := by
  obtain ⟨d', hw, hk, hd⟩ := patch_word m.dmem (lockWord m0)
  have hM := hO.patched hw hd
  obtain ⟨hrt, hrdi, -, -, -, -, -, -, hJo, hHl, -, hrown, -, hrJ, -, -⟩ := id hc
  have hrdi : reg m .rdi = frameAt m0 296 := hrdi
  have hJw : ∀ q, InRange (lockWord m0) 4 q → readJ m0 lanes pin q :=
    fun q hq ↦ readJ_hdr (hdr_of_sub (o := mbOnce) (n := 4) (by decide) hq)
  -- the runtime in the memory with the word INCOMPLETE
  have hrt' : ProverAsm.Runtime.RtAt rt σ d' := by
    refine ⟨rt.inv_frame _ _ _ hrt.2.1 fun q hq ↦ hd q fun hi ↦ (hJo q (hJw q hi)).1 hq,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.2.1 hk,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside (W := InRange (lockWord m0) 4) hrt.2.2.2.2.1 hd
        fun l hl i hi hi' ↦ (hJo _ (hJw _ hi')).2 l hl i hi ?_⟩
    unfold InRange
    rw [BitVec.sub_self]
    decide
  have hnone : merkleHeap (frameAt m0 1344) d' = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun b hb ↦ ?_
    have h0 : OnceDone (frameAt m0 1344) d' := (mem_merkleHeap_iff.mp hb).1
    exact absurd (hw.2.symm.trans h0) (by decide)
  have htail : ∀ b ∈ readHeap lanes m0 pin d', b ∈ readHeap lanes m0 pin m.dmem := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · rw [hnone] at hb
      cases hb
    · exact List.mem_append_right _ hb
  have hc' : SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ first xs
      { m with dmem := d' } := by
    refine sinkCallAt_change hc (fun q hq ↦ hk q (mapped_of_scratchRet hrt.1 hq))
      (fun q hq ↦ hd q fun hi ↦ ?_) hrt' (fun b hb ↦ hHl b (htail b hb)) (fun q hq ↦ ?_) fun b hb ↦ .inl (htail b hb)
    · have hn := hrJ _ hq
      unfold off at hn
      rw [← ProverAsm.Runtime.eq_add_of_inRange hq] at hn
      exact hn (hJw q hi)
    · rcases hq with hq | hq | hq
      · exact hrt.2.2.2.1 q hq
      · have hn := hrown _ hq
        unfold off at hn
        rwa [← ProverAsm.Runtime.eq_add_of_inRange hq] at hn
      · exact (hJo q hq).1
  have hf' : RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ d' := by
    rintro q (hq | hq | ⟨_, hi, -⟩)
    · exact hf q (.inl hq)
    · refine hf q (.inr (.inl ?_))
      cases he : m.dmem.get? q with
      | none => rfl
      | some _ => exact absurd (hk q (by rw [he]; rfl)) (not_isSome hq)
    · exact absurd hi (Nat.not_lt_zero _)
  obtain ⟨henv, hmap, b, fp, hsh, hwh, hA⟩ := leadAt_of_call h hS hRI hps hcx hfa hc' hf' hM.1 hP hD hF
  -- the closure's environment word is the same in both memories
  have hslot : ∀ i < 8, d'.get? (reg m .rdi + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) :=
    fun i hi ↦ hd _ (by rw [hrdi]; exact env_off_lock hi)
  have hword : NativeRustcX64.word d' (reg m .rdi) = NativeRustcX64.word m.dmem (reg m .rdi) := word_same hslot
  have henv : NativeRustcX64.word d' (reg m .rdi) = frameAt m0 1344 := henv
  refine ⟨hword.symm.trans henv, fun i hi ↦ ?_, b, fp, hsh, hwh, fun m1 ht ↦ ?_⟩
  · rw [← hslot i hi]
    exact hmap i hi
  have hr1 : reg m1 .rdi = frameAt m0 1344 := ht.2.2.1.trans (hword.symm.trans henv)
  have hA1 := hA { m1 with dmem := d' } ⟨rfl, ht.2.1, ht.2.2.1.trans hword.symm, ht.2.2.2⟩
  refine lead_of_word hA1 (rtPre_congr hrt (Sink.rspOf_tail ht) ht.1) (fun q hq ↦ ?_) fun q hq ↦ ?_
  · rw [ht.1]
    by_cases hi : InRange (lockWord m0) 4 q
    · obtain ⟨u, -, hu, hwu⟩ := hO.run.word
      rw [hwu.byte4 hu hi]
      rfl
    · rw [← hd q hi]
      exact hq
  · rw [ht.1]
    rw [hr1] at hq
    exact hd q hq

/-! ## The boundaries -/

/-- **What the job says of the call for block `i` of claim `c`, entered with `m`, in the memory `M` now**, the ghost
state `γ`, the model in the state `s`.

- `call`, `fresh`: the machine's part of the call's precondition holds of `M`, the runtime at `γ.rt`.
- `rep`: `M` represents `s`; the word may be RUNNING.
- `bl`: the claim is at the start of block `i`. `pre`, `notDone`, `fits`: the job's clauses at the model's memory. -/
structure RunJob (rt : Runtime) (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (w : Nat) (c : Claim) (i : Nat) (m : MachineData)
    (M : DataMem) (γ : Ghost) (s : DataMem × (Claim → RLoc)) : Prop where
  claim : ClaimOf T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) c
  lo : c.start ≤ i
  hi : i < c.stop
  call : SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) γ.rt (callRow cx m0 msg pin w i)
    (callRows cx m0 msg pin w i) { m with dmem := M }
  fresh : RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) γ.rt M
  rep : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s
  bl : mBl (winTask cx pin w) c i (s.2 c).1
  pre : (readJobP cx σ0 T sc lanes m0 msg pin a).Pre (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) s.1
  notDone : ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Done s.1 (callRow cx m0 msg pin w i)
  fits : (readJobP cx σ0 T sc lanes m0 msg pin a).Fits cx.sh.b (callRow cx m0 msg pin w i)
    (callRows cx m0 msg pin w i).length s.1

/-- **The call's return address is the one of its entry** `m`, in memory `d`. -/
abbrev RetKept (m : MachineData) (d : DataMem) : Prop :=
  NativeRustcX64.word d (rspOf m) = NativeRustcX64.word m.dmem (rspOf m)

/-- **Boundary `0`**: the call is at the closure's entry, its own call of `Once::call` not open. -/
structure RunAt0 (rt : Runtime) (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (w : Nat) (c : Claim) (i : Nat) (m : MachineData)
    (γ : Ghost) (on : Option OnceRun) (st : MachineState) (s : DataMem × (Claim → RLoc)) : Prop where
  at_ : st = ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩
  job : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s
  idle : ¬Opens s c
  shut : on = none
  ret : RetKept m st.data.dmem

/-- The base of `absorb`'s frame in a call entered with `m`: its RSP is 8 above it. -/
abbrev frameBase (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 Absorb.fsz

/-- **`absorb`'s frame and callee-saved registers since the load of the `Once` word**, for registers `rg` and memory `d`
now: at the load the machine was at some `s0`, `absorb`'s cut `cLd`, for the builder at `m0`'s frame. The callee-saved
registers and the frame are as at `s0`, but for the 8 bytes at the frame's base, where a call puts its return address.
The call's own return address, above the frame, was the entry's in the memory `e` of the closure's entry.
The other bytes of memory can have changed since, so nothing is said of them. -/
def ClaimFrame (rt : Runtime) (Ss : Nat) (m0 : MachineData) (pin : JPins) (cx : Ctx) (ka first : Nat) (xs : List K)
    (m : MachineData) (rg : Reg64 → BitVec 64) (d : DataMem) : Prop :=
  ∃ (σ₁ : RtState) (e : DataMem) (m1 : MachineData) (s0 : MachineState) (b : Builder)
    (fp : Option (BitVec 64 × Nat)) (g : Nat → BitVec 64), Sink.Tail { m with dmem := e } m1 ∧
      reg m1 .rdi = frameAt m0 1344 ∧ RetKept m e ∧
      (b.leaves = cx.lh ∧ b.cut = cx.sh.c ∧ b.numLeaves = 2 ^ cx.sh.h) ∧
      AtF ka m1 Absorb.fsz σ₁ Ss (Xa m1 b pin.np pin.up pin.ups fp) Absorb.cLd
        (PLd rt σ₁ m1 (Xa m1 b pin.np pin.up pin.ups fp) b first xs) g s0 (rtRel σ₁.own) ∧
      (∀ r, calleeSaved r = true → rg r = s0.data.regs.get64 r) ∧
      ∀ j, 8 ≤ j → j < Absorb.fsz + 8 →
        d.get? (frameBase m + BitVec.ofNat 64 j) = s0.data.dmem.get? (frameBase m + BitVec.ofNat 64 j)

/-- **The state right after `absorb`'s load of the `Once` word**, which found `v` there and left it in RAX. -/
structure AfterLoad (rt : Runtime) (Ss : Nat) (m0 : MachineData) (pin : JPins) (cx : Ctx) (ka first : Nat)
    (xs : List K) (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (ka + 81)
  rax : reg st.data .rax = BitVec.ofNat 64 v
  rsp : rspOf st.data = frameBase m + 8#64
  df : st.data.df = false
  frame : ClaimFrame rt Ss m0 pin cx ka first xs m st.data.regs.get64 st.data.dmem

/-- **What a segment of worker `wk` did to memory and to the ghost state**: the ghost state's step (`GhostStep`), and
each byte that is not in `W` is as before, but for the runtime's memory and bytes that were not data memory. No byte of
the hole becomes data memory. -/
def ClaimMove (wk : Nat) (γ γ' : Ghost) (M M' : DataMem) (W : BitVec 64 → Prop) : Prop :=
  GhostStep wk γ γ' M M' ∧ (SameOutside M M' fun q ↦ W q ∨ γ.rt.own q ∨ (M.get? q).isNone) ∧
    ∀ p, InHole p → (M.get? p).isNone → (M'.get? p).isNone

omit [Host] in
/-- **A run that leaves the ghost state as it is**, and unmaps at most the runtime's bytes. -/
theorem ghostStep_same {wk : Nat} {γ : Ghost} {M M' : DataMem} (hk : KeptRel (rtRel γ.rt.own) M M') :
    GhostStep wk γ γ M M' :=
  ⟨fun _ hp hm ↦ hk.getRt (fun ho ↦ hp (.inl ho)) hm, fun _ _ ↦ rfl, fun _ hb ↦ .inl hb, fun _ ho ↦ .inl ho,
    fun _ hb hn ↦ absurd hb hn, fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, rfl, rfl⟩

omit [Host] in
/-- **A segment that leaves the ghost state as it is**: a byte of the hole that it writes was data memory. -/
theorem claimMove_same {wk : Nat} {γ : Ghost} {M M' : DataMem} {W : BitVec 64 → Prop} (hs : SameOutside M M' W)
    (hW : ∀ q, W q → InHole q → (M.get? q).isSome) (hk : KeptRel (rtRel γ.rt.own) M M') : ClaimMove wk γ γ M M' W := by
  refine ⟨ghostStep_same hk, fun q hq ↦ hs q fun hw ↦ hq (.inl hw), fun p hp hn ↦ ?_⟩
  rw [hs p fun hw ↦ ?_]
  · exact hn
  · have h := hW p hw hp
    rw [Option.isNone_iff_eq_none.mp hn] at h
    cases h

omit [Host] in
/-- A segment that does nothing. -/
theorem claimMove_refl {wk : Nat} {γ : Ghost} {M : DataMem} {W : BitVec 64 → Prop} : ClaimMove wk γ γ M M W :=
  ⟨ghostStep_same (Kept.toRel fun _ h ↦ h), fun _ _ ↦ rfl, fun _ _ h ↦ h⟩

omit [Host] in
theorem ClaimMove.mono {wk : Nat} {γ γ' : Ghost} {M M' : DataMem} {W W' : BitVec 64 → Prop}
    (h : ClaimMove wk γ γ' M M' W) (hW : ∀ q, W q → W' q) : ClaimMove wk γ γ' M M' W' :=
  ⟨h.1, fun q hq ↦ h.2.1 q fun hw ↦ hq (hw.imp_left (hW q)), h.2.2⟩

/-- **Boundary `1`**: the call is right after its first load of the `Once` word (`AfterLoad`), which found one of the
word's four values. If it found `0`, the model has the flags allocated. The word now can be another value. -/
structure RunAt1 (rt : Runtime) (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka w : Nat) (c : Claim) (i : Nat) (m : MachineData)
    (γ : Ghost) (on : Option OnceRun) (st : MachineState) (s : DataMem × (Claim → RLoc)) : Prop where
  job : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s
  idle : ¬Opens s c
  shut : on = none
  load : ∃ v, (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 5) ∧ (v = 0 → OnceDone (frameAt m0 1344) s.1) ∧
    AfterLoad rt Ss m0 pin cx ka (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m v st

variable {c : Claim} {i : Nat} {m : MachineData} {M M' : DataMem} {γ : Ghost} {s : DataMem × (Claim → RLoc)}

/-- **The word has one of its four values, and `0` says that the model has the flags allocated.** -/
theorem RunRep.value (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) :
    ∃ v, (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 5) ∧ (v = 0 → OnceDone (frameAt m0 1344) s.1) ∧ WordAt M (lockWord m0) 4 v := by
  rcases h.2 with hC | ⟨c, M0, hO⟩
  · rcases hC.word with hw | hw
    · exact ⟨3, .inr (.inr (.inl rfl)), fun e ↦ absurd e (by decide), hw⟩
    · exact ⟨0, .inl rfl, fun _ ↦ (samePRep_once (J := readJ m0 lanes pin) readJ_header hC.rep.1).mp hw.2, hw⟩
  · rcases hO.run with hw | hw
    · exact ⟨1, .inr (.inl rfl), fun e ↦ absurd e (by decide), hw⟩
    · exact ⟨5, .inr (.inr (.inr rfl)), fun e ↦ absurd e (by decide), hw⟩

/-- **The call is ready to run up to the load, whatever the word is.** -/
theorem RunJob.lead (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) :
    LeadAt rt Ss γ.rt m0 pin cx (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) { m with dmem := M } := by
  rcases hJ.rep.2 with hC | ⟨c', M0, hO⟩
  · exact leadAt_of_call h hS hRI hps hcx hfa hJ.call hJ.fresh hC.rep.1 hJ.pre hJ.notDone hJ.fits
  · exact leadAt_of_open h hS hRI hps hcx hfa hJ.call hJ.fresh hO hJ.pre hJ.notDone hJ.fits

/-- **A run that writes the call's stack alone keeps `RunJob`.** `hk`: a mapped byte that the runtime does not own stays
mapped. -/
theorem RunJob.stack (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (hs : SameOutside M M' (scratchRet m Ss)) (hk : KeptRel (rtRel γ.rt.own) M M') :
    RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M' γ s := by
  obtain ⟨hrt, -, -, -, -, -, -, hsJ, hJo, hHl, hoff, hrown, -, -, -, hHS⟩ := id hJ.call
  have hown : ∀ q, scratchRet m Ss q → ¬γ.rt.own q := hrt.2.2.2.1
  have hrt' : ProverAsm.Runtime.RtAt rt γ.rt M' :=
    ⟨rt.inv_frame _ _ _ hrt.2.1 fun q hq ↦ hs q fun hw ↦ hown q hw hq,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept_rt hrt.2.2.1 hk fun b hb j hj ↦ hrt.2.2.1.1 b hb j hj,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2.2.2.1 hs hrt.2.2.2.2.2⟩
  have hjob : ∀ q, JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) M q → M'.get? q = M.get? q :=
    fun q hq ↦ hs q fun hw ↦ by
      rcases hq with hq | ⟨b, hb, hin⟩
      · exact hsJ q hw hq
      · exact hHS b (readHeap_sub _ _ hb) q hin hw
  have hheap : readHeap lanes m0 pin M' = readHeap lanes m0 pin M := by
    show merkleHeap _ _ ++ _ = merkleHeap _ _ ++ _
    rw [merkleHeap_hdr M M' fun q hq ↦ hjob q (.inl (readJ_hdr hq))]
  have hrow : ∀ q, InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q → ¬γ.rt.own q := fun q hq ↦ by
    have hn := hrown _ hq
    unfold off at hn
    rwa [← ProverAsm.Runtime.eq_add_of_inRange hq] at hn
  refine ⟨hJ.claim, hJ.lo, hJ.hi, ?_, ?_, hJ.rep.silent ⟨hrt', hJ.rep.1.2⟩ (fun _ h ↦ h) hjob, hJ.bl, hJ.pre,
    hJ.notDone, hJ.fits⟩
  · refine sinkCallAt_change (m := { m with dmem := M }) (M' := M') hJ.call
      (fun q hq ↦ hk.getRt (hown q hq) (mapped_of_scratchRet hrt.1 hq))
      (fun q hq ↦ hs q (ProverAsm.Runtime.Fragment.not_scratchRet_of_offStack (m := { m with dmem := M }) hrt.1 hoff
        hq)) hrt' (fun b hb ↦ ?_)
      (fun q hq ↦ ?_) fun b hb ↦ .inl ?_
    · rw [hheap] at hb
      exact hHl b hb
    · rcases hq with hq | hq | hq
      · exact hown q hq
      · exact hrow q hq
      · exact (hJo q hq).1
    · rw [hheap] at hb
      exact hb
  · rintro q (hq | hq | ⟨_, hi, -⟩)
    · exact hJ.fresh q (.inl hq)
    · by_cases ho : γ.rt.own q
      · exact hJ.fresh q (.inl ho)
      · refine hJ.fresh q (.inr (.inl ?_))
        cases he : M.get? q with
        | none => rfl
        | some _ => exact absurd (hk.getRt ho (by rw [he]; rfl)) (not_isSome hq)
    · exact absurd hi (Nat.not_lt_zero _)

/-- The `Once` word is aligned: `commit_keeping`'s RSP is a multiple of 16. -/
theorem lockWord_aligned (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    AlignedWords [(lockWord m0, 4)] := by
  have h16 : (rspOf m0).toNat % 16 = 0 := h.2.1
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  refine ⟨.inr (.inr (.inl rfl)), ?_⟩
  simp only [lockWord, frameAt, off, mbOnce, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The segment from boundary `0`** ends at the load of the `Once` word, one atomic access that reads the word alone,
and after it the call is at boundary `1`, the model in the same state (`hG`). The steps before the load
read `prefixRdO`, which has no byte of the `OnceLock`, and write the call's stack. The word is shared, and no other
claim has it in its write set (`hsh`); other claims may load it too. -/
theorem run_seg0 {on : Option OnceRun} {st : MachineState}
    (h0 : RunAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m γ on st s)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) {kc ka : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) (hSs : Absorb.fsz ≤ Ss)
    {rt' rt₁ : Runtime} {tb : BitVec 64} {Rd oR oW held Sh : BitVec 64 → Prop}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop} (hRd : ∀ q, prefixRdO Ss st.data q → Rd q)
    (hsh : ∀ q, InRange (lockWord m0) 4 q → Sh q ∧ ¬oW q)
    (hG : ∀ s', RunAt1 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m γ on s' s →
      ClaimMove c.worker γ γ st.data.dmem s'.data.dmem (scratchRet m Ss) → G (fun _ ↦ False) on s') :
    Eventually (RunStepIn Host.exe rt' Rd (scratchRet m Ss))
      (fun st₁ ↦ Stp st₁ ∨ SegEnd Host.exe rt₁ tb on Rd (scratchRet m Ss) oR oW held Sh Stp st₁ G) st := by
  obtain ⟨M, hst⟩ : ∃ M, st = ⟨{ m with dmem := M }, (keepSink m0).entry⟩ := ⟨_, h0.at_⟩
  subst hst
  have hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s := h0.job
  obtain ⟨henv, hmap, b, fp, hshp, hwh, hA⟩ := hJ.lead h hS hRI hps hcx hfa
  obtain ⟨hrt, hrdi, -⟩ := id hJ.call
  have hrdi : reg m .rdi = frameAt m0 296 := hrdi
  have hnw : NoWrap (reg ({ m with dmem := M } : MachineData) .rdi) 8 := by
    show NoWrap (reg m .rdi) 8
    rw [hrdi]
    exact noWrap_slot h (by decide) (by decide)
  have hrun := claim_toLoadG (tr := RunStepIn Host.exe rt' Rd (scratchRet m Ss))
    (fun _ _ hs ↦ .step _ _ (.inl (step1Acc_iff.mp hs)) fun _ h ↦ .done _ h) hpc (hpc.label (j := 0) rfl) hpa hrt.1 hmap hnw hA hSs hRd fun _ hq ↦ hq
  refine (run_writes hrun).monoR fun st₁ ⟨hst₁, hso⟩ ↦ ?_
  rcases hst₁ with hst₁ | ⟨m1, ht, g, hL⟩
  · exact absurd hwh hst₁.2
  have hr1 : reg m1 .rdi = frameAt m0 1344 := ht.2.2.1.trans henv
  have hso : SameOutside M st₁.data.dmem (scratchRet m Ss) := hso
  have hk : KeptRel (rtRel γ.rt.own) M st₁.data.dmem := by
    have hk := hL.kept
    rw [show m1.dmem = M from ht.1] at hk
    exact hk
  have hJ' := hJ.stack hso hk
  obtain ⟨v, hv, hv0, hw⟩ := hJ'.rep.value
  have hnwW : NoWrap (off (reg m1 .rdi) 304) 4 := by
    rw [hr1]
    show NoWrap (off (off (rspOf m0) 1344) 304) 4
    rw [show off (off (rspOf m0) 1344) 304 = frameAt m0 1648 from add_ofNat_add _ _ _]
    exact noWrap_slot h (by decide) (by decide)
  have hW : off (reg m1 .rdi) 304 = lockWord m0 := by rw [hr1]; rfl
  obtain ⟨hat, hstep⟩ := load_at hpa hL (v := v) (by rw [hW]; exact hw) hnwW
  rw [hW] at hat hstep
  refine .inr (.inr (.inl ⟨(lockWord m0, 4), lockWord_aligned h, hsh, hat, .inr ?_⟩))
  have hrsp1 : rspOf st₁.data = frameBase m + 8#64 := by
    have hb0 : (Absorb.cLd.envAt ka g st₁.data).regions[0]? =
        some (rspOf m1 - BitVec.ofNat 64 Absorb.fsz, Absorb.fsz + 8) := by
      rw [Absorb.rs3_regions (k := ka) hL rfl rfl (d := st₁.data)]
      rfl
    have h1 := (hL.m.regs .rsp (.ptr 0 8) (by decide +kernel)).trans (eval_ptr hb0 8)
    rw [Sink.rspOf_tail ht] at h1
    exact h1
  refine allIn_mono (fun q hq ↦ .inr hq) (fun _ hq ↦ hq.elim)
    (fun s' ⟨hpc', hd, hdf, hax, hreg⟩ ↦ hG s' ?_ (by rw [hd]; exact claimMove_same hso (fun q hq _ ↦
      mapped_of_scratchRet (m := { m with dmem := M }) hrt.1 hq) hk)) _ hstep
  exact
    { job := by rw [hd]; exact hJ'
      idle := h0.idle
      shut := h0.shut
      load := ⟨v, hv, hv0,
        { pc := hpc'
          rax := hax
          rsp := (hreg .rsp (by decide)).trans hrsp1
          df := hdf.trans hL.p.1
          frame := ⟨γ.rt, M, m1, st₁, b, fp, g, ht, hr1, h0.ret, hshp, hL, fun r hr ↦ hreg r (by rintro rfl; cases hr),
            fun j _ _ ↦ by rw [hd]⟩ }⟩ }

end

end

#guard_axioms leadAt_of_call
#guard_axioms leadAt_of_open
#guard_axioms RunRep.value
#guard_axioms RunJob.lead
#guard_axioms RunJob.stack
#guard_axioms run_seg0

end ProverAsm.Commit.X64.Keep
