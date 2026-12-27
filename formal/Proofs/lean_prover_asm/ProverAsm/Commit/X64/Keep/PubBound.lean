module

public import ProverAsm.Commit.X64.Keep.PubCall
public import ProverAsm.Commit.X64.Keep.PubHeap
public import ProverAsm.Commit.X64.Keep.PubRun
public import ProverAsm.Commit.X64.Keep.PubSegs
public import ProverAsm.Commit.X64.Keep.SameRep
import ProverAsm.Heavy

/-!
# The first two boundaries of a sink call, the flags' publication apart

`SinkCodeSteps` cuts a call of the sink at boundaries `At`. This module gives boundaries `0` and `1` and the segment
between them, for the job `readJobP`, the heap `readHeap`, the representation `readPRep` and the segments `pSegs`, whose
segment `0` is the flags' allocation.

- `SinkAt0`: the machine is at the closure's entry. The facts are those of the field `start`. They speak of the memory
  now, which other calls can change after the entry, and of any runtime state that meets them.
- `SinkCut`: the machine is at the return of the call's `Once::call`. The facts speak of the memory now: the call's
  precondition holds of it, and the call's own stack is as `Once::call` left it.
- `SinkAt1`: a warm call, still at the entry with the flags allocated, or a call at `SinkCut`.
- `sinkAt0_start`: the field `start`. `sinkAt0_rep`, `sinkAt1_rep`: the field `rep`.
- `readCallPre_of_prep`, `SinkAt0.callPre`: the field `start` gives the job's clauses at the model's memory. They hold
  at the machine's memory too, so the call meets `SinkCallPre`.
- `seg0_sinkAt`: the field `seg` at boundary `0` for a warm call, which takes no step.
- `sinkAt1_of_cut`: the state at the return of a cold call's `Once::call` in `claim_swap_readH` is at boundary `1`.
- `sinkAt0_seg`: the field `seg` at boundary `0` for every call.

Not here: boundary `2` and those after it, and the final access sets.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## The call's block -/

/-- The first task of the window `w`. -/
abbrev winTask (cx : Ctx) (pin : JPins) (w : Nat) : Nat := 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)

/-- The first row of the call for block `i` of the window `w`. -/
abbrev callRow [Host] (cx : Ctx) (m0 : MachineData) (msg : List K) (pin : JPins) (w i : Nat) : Nat :=
  (keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b

/-- The rows of the call for block `i` of the window `w`. -/
abbrev callRows [Host] (cx : Ctx) (m0 : MachineData) (msg : List K) (pin : JPins) (w i : Nat) : List K :=
  blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane
    (callRow cx m0 msg pin w i)

/-! ## The boundaries -/

/-- **Boundary `0`**: the call for block `i` of claim `c`, entered with the data `m`, is at the closure's entry in the
state `st`, and the model is in the state `s`.

- `pc`, `data`: the program counter is at the entry, and only memory can differ from `m`.
- `stack`, `kept`: the call's stack and rows are as in `m`, and each byte off the job's `Fresh` stays mapped.
- `call`: the machine's part of the precondition holds of `st`, for some runtime state.
- `rep`, `bl`: memory represents `s`, in which the claim is at the start of block `i`. The sink's invariant at `s` is a
  part of `rep`.
- `pre`, `notDone`, `fits`: the job's clauses for the block, at the model's memory. -/
structure SinkAt0 [Host] (rt : Runtime) (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat)
    (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop where
  pc : st.pc = (keepSink m0).entry
  data : st.data = { m with dmem := st.data.dmem }
  stack : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
    st.data.dmem.get? q = m.dmem.get? q
  kept : KeptOff (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh m.dmem st.data.dmem
  claim : ClaimOf T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) c
  lo : c.start ≤ i
  hi : i < c.stop
  call : ∃ σ, SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ
      (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) st.data ∧
    RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ st.data.dmem
  rep : readPRep cx σ0 T sc lanes m0 pin w st.data.dmem s
  bl : mBl (winTask cx pin w) c i (s.2 c)
  pre : (readJobP cx σ0 T sc lanes m0 msg pin a).Pre (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) s.1
  notDone : ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Done s.1 (callRow cx m0 msg pin w i)
  fits : (readJobP cx σ0 T sc lanes m0 msg pin a).Fits cx.sh.b (callRow cx m0 msg pin w i)
    (callRows cx m0 msg pin w i).length s.1

/-- **A cold call at the return of its `Once::call`**, the model in the state `s`. Another claim's step can change
memory here. So the cut keeps `ClaimCut` for an old memory only: `ClaimCut` holds `OnceInitPost`, which says that each
flag is clear, and that is false after another claim's `xchg` of its own flag.

- `entry`, `once`: the facts of boundary `0` hold of the memory now, for the call's registers at the entry, and the
  flags are allocated.
- `kept`, `ret`: each byte off `Fresh` that was data memory at the entry is data memory, and the return address is the
  entry's.
- `back`: `Once::call` returned with memory `dc` (`ClaimCut`), for the call entered with memory `d` and a builder `b` of
  the context's shape. The call's stack is as in `dc`. -/
structure SinkCut [Host] (rt : Runtime) (Ss Sc : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat)
    (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop where
  entry : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i { m with dmem := st.data.dmem }
    ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩ s
  once : OnceDone (frameAt m0 1344) st.data.dmem
  kept : KeptOff (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh m.dmem st.data.dmem
  ret : NativeRustcX64.word st.data.dmem (rspOf m) = NativeRustcX64.word m.dmem (rspOf m)
  back : ∃ (d dc : DataMem) (σ₀ : RtState) (b : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool),
    (b.leaves = cx.lh ∧ b.cut = cx.sh.c ∧ b.numLeaves = 2 ^ cx.sh.h) ∧
    NativeRustcX64.word d (reg m .rdi) = frameAt m0 1344 ∧
    ClaimCut rt Ss Sc σ₀ b pin.np pin.up pin.ups fp done (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) ka ki
      { m with dmem := d } ⟨{ st.data with dmem := dc }, st.pc⟩ ∧
    ∀ q, scratchRet m Ss q → st.data.dmem.get? q = dc.get? q

/-- **Boundary `1`**: a warm call, still at the closure's entry with the flags allocated in the machine's memory, or a
cold call at the return of its `Once::call`. -/
def SinkAt1 [Host] (rt : Runtime) (Ss Sc : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat)
    (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop :=
  (SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s ∧ OnceDone (frameAt m0 1344) st.data.dmem) ∨
    SinkCut rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s

/-! ## The fields -/

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- The task of the call for block `i` is the window's first task plus `i`. -/
theorem callRow_task (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) (w i : Nat) :
    callRow cx m0 msg pin w i / 2 ^ cx.sh.b = winTask cx pin w + i := by
  have hbb : cx.sh.b + pin.b ≤ cx.sh.h := by rw [hcx.hb, hcx.hh]; exact (b_of_pin h hps).2
  have hwr : 2 ^ (codeLogOf m0 - pin.b) = 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ cx.sh.b := by
    rw [← hcx.hh, ← Nat.pow_add]; congr 1; omega
  show (2 ^ (codeLogOf m0 - pin.b) * (w - 1) + i * 2 ^ cx.sh.b) / 2 ^ cx.sh.b =
    2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) + i
  rw [hwr, Nat.mul_right_comm, ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- **The field `start` of `SinkCodeSteps`** for boundary `0`, at the window `w`. -/
theorem sinkAt0_start : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (s : DataMem × (Claim → MLoc)),
    ClaimOf T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) c → c.start ≤ i → i < c.stop →
    SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ
      ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane
        ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)) m →
    RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ m.dmem →
    readPRep cx σ0 T sc lanes m0 pin w m.dmem s →
    mBl (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) c i (s.2 c) →
    (readJobP cx σ0 T sc lanes m0 msg pin a).Inv s.1 →
    (readJobP cx σ0 T sc lanes m0 msg pin a).Pre ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane
        ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)) s.1 →
    ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Done s.1
      ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b) →
    (readJobP cx σ0 T sc lanes m0 msg pin a).Fits cx.sh.b
      ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane
        ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)).length s.1 →
    SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m ⟨m, (keepSink m0).entry⟩ s :=
  fun _ _ σ _ _ hcl h1 h2 hc hf hM hb _ hP hD hF ↦
    { pc := rfl
      data := rfl
      stack := fun _ _ ↦ rfl
      kept := fun _ _ hq ↦ hq
      claim := hcl
      lo := h1
      hi := h2
      call := ⟨σ, hc, hf⟩
      rep := hM
      bl := hb
      pre := hP
      notDone := hD
      fits := hF }

/-- **The field `rep`** at boundary `0`. -/
theorem sinkAt0_rep (c : Claim) (i : Nat) (m : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc))
    (h : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s) :
    readPRep cx σ0 T sc lanes m0 pin w st.data.dmem s :=
  h.rep

/-- **The field `rep`** at boundary `1`. -/
theorem sinkAt1_rep {Sc ka ki : Nat} (c : Claim) (i : Nat) (m : MachineData) (st : MachineState)
    (s : DataMem × (Claim → MLoc))
    (h : SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s) :
    readPRep cx σ0 T sc lanes m0 pin w st.data.dmem s :=
  Or.elim h (fun h ↦ h.1.rep) fun h ↦ h.entry.rep

/-! ## The sink's precondition at the machine's memory -/

/-- **A call of `readJobP` in a dispatch meets the sink's precondition**: `readCallPre_of_rep` with `readPRep` for
`readRep`. The job's clauses hold at the model's memory. They hold at its renaming (`Same`), and then at the machine's
memory, which agrees with the renaming on the job's bytes and heap. -/
theorem readCallPre_of_prep (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    {σ : RtState} {k first : Nat} {xs : List K} {m : MachineData} {s : DataMem × (Claim → MLoc)}
    (hc : SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ first xs m)
    (hf : RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ m.dmem)
    (hM : readPRep cx σ0 T sc lanes m0 pin w m.dmem s)
    (hP : (readJobP cx σ0 T sc lanes m0 msg pin a).Pre first xs s.1)
    (hD : ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Done s.1 first)
    (hF : (readJobP cx σ0 T sc lanes m0 msg pin a).Fits k first xs.length s.1) :
    Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (readHeap lanes m0 pin) σ k first xs m := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hHS⟩ := hc
  have hC : (readJobP cx σ0 T sc lanes m0 msg pin a).Composes (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) :=
    merkleP_composes (layout_of_pin h hS hps)
      (fun q hq => ((inv_of_pin h hS hps).1 q (.inr (.inr (.inr (.inl hq))))).2.1) hfa _ _
  obtain ⟨⟨hi, -⟩, d, hd, -, ha⟩ := hM
  -- the renaming and the machine's memory have the same heap, so they agree on the job's bytes and the heap
  have hH : merkleHeap (frameAt m0 1344) d = merkleHeap (frameAt m0 1344) m.dmem :=
    merkleHeap_hdr _ _ fun q hq ↦ (ha q (.inl (readJ_hdr hq))).symm
  have hA : AgreeJH (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) d m.dmem := fun q hq ↦ by
    refine (ha q ?_).symm
    rcases hq with hq | ⟨b, hb, hin⟩
    · exact .inl hq
    · exact .inr ⟨b, by rw [← hH]; exact hb, hin⟩
  have hs : (readJobP cx σ0 T sc lanes m0 msg pin a).Same s.1 d := hC.symm d s.1 hd
  exact ⟨hrt, hrdi, hrsi, hrcx, hks, hC.inv _ _ hA (hC.invSame _ _ hs hi),
    hC.pre _ _ hA _ _ (hC.preSame _ _ hs _ _ hP), hC.notDone _ _ hA _ (hC.notDoneSame _ _ hs _ hD),
    hC.fits _ _ hA _ _ _ (hC.fitsSame _ _ hs _ _ _ hF), hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hf,
    hHS⟩

/-- **The call at boundary `0` meets the sink's precondition** at its state, for some runtime state.
`sinkCallPre_sees` then gives it for the runtime state of the segment. -/
theorem SinkAt0.callPre {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) :
    ∃ σ, Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (readHeap lanes m0 pin) σ cx.sh.b (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) st.data := by
  obtain ⟨σ, hc, hf⟩ := h0.call
  exact ⟨σ, readCallPre_of_prep h hS hps hfa hc hf h0.rep h0.pre h0.notDone h0.fits⟩

omit [Host] in
/-- `SinkSees` reads of the entry's data only its registers, so it holds for the data with the memory now. -/
theorem sinkSees_data [Kraken.Labels] {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    {xs : List K} {σ₀ : RtState} {m m' : MachineData} (hd : m' = { m with dmem := m'.dmem })
    (h : SinkSees rt Ss j J H xs σ₀ m m'.dmem) : SinkSees rt Ss j J H xs σ₀ m' m'.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hsr : ∀ q, scratchRet m' Ss q = scratchRet m Ss q :=
    fun q ↦ (congrArg (fun x ↦ scratchRet x Ss q) hd).trans rfl
  have hrd : reg m' .rdx = reg m .rdx := (congrArg (fun x ↦ reg x .rdx) hd).trans rfl
  exact ⟨h1, h2, h3, fun q hq ↦ h4 q (by rwa [hsr, hrd] at hq)⟩

/-! ## From boundary `0` to boundary `1` -/

/-- **The field `seg` at boundary `0` for a warm call**: with the flags allocated in the machine's memory, the call is
at boundary `1` in the same machine state, and segment `0` does not change the model's state (`seg0_warm`). -/
theorem seg0_sinkAt {Sc ka ki : Nat} {σ₀ : RtState} {Rd Wr : BitVec 64 → Prop}
    {L : DataMem → List (BitVec 64 × Nat)} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s)
    (ho : OnceDone (frameAt m0 1344) st.data.dmem) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 0 []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨
        (0 + 1 < segs.length ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m · s')) ∨
        SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st₁ s') st :=
  seg0_warm (J := readJ m0 lanes pin)
    (At := fun _ st s ↦ SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s)
    readJ_header h0.rep ho (Or.inl ⟨h0, ho⟩) (fun _ ↦ a) (winTask cx pin w) c i

/-- **A cold call's segment `0` ends at boundary `1`.** `claim_swap_readH`, from the call's state `st0` at boundary `0`,
gives the configuration `x` (`hR`) and, at the return of `Once::call`, its `Cut` (`hcut`). That state is at
boundary `1`, the model's state after segment `0`. `hsees` is the premise of the field `seg`. The block is still at its
first step in the model (`samePRep_startP`), so the job's clauses hold (`mqP_ready`). `claimCut_call` gives the
machine's part. -/
theorem sinkAt1_of_cut (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    {Sc ka ki : Nat} {c : Claim} {i : Nat} {m : MachineData} {st0 st : MachineState}
    {s0 : DataMem × (Claim → MLoc)} (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st0 s0) {σ₀ : RtState}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (readHeap lanes m0 pin) (callRows cx m0 msg pin w i) σ₀ m st0.data.dmem)
    {d0 : DataMem} {x : MerkleConf}
    (hR : RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (st0.data.dmem, canonLs x.2) x)
    (hcut : ClaimCut rt Ss Sc σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) st0.data.dmem)
        (flagsDone (frameAt m0 1344) st0.data.dmem) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) ka ki
        st0.data st ∧
      KeptCut (frameAt m0 1344) Ss σ₀ st0.data st.data.dmem ∧
      readPRep cx σ0 T sc lanes m0 pin w st.data.dmem (liftStep c (pstep cx (frameAt m0 1344)
        (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) s0)) :
    SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st
      (runSteps (((pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
        (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).getD 0 []).map
          (liftStep c)) s0) := by
  obtain ⟨hc, hk, hM⟩ := hcut
  obtain ⟨σ, hpre⟩ := h0.callPre h hS hps hfa
  have hsees' := sinkSees_data h0.data hsees
  have hL := layout_of_pin h hS hps
  -- the block is at its first step in the model's state after the allocation
  obtain ⟨d1, y, hRy, hy⟩ := samePRep_startP hL hfa h0.rep hpre.2.2.2.2.2.2.1 c
    (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
  obtain ⟨⟨hI0, -⟩, -⟩ := id h0.rep
  obtain ⟨hQ1, -⟩ := id hM
  obtain ⟨hxs, -⟩ := id h0.pre
  have hhi := h0.hi
  have hstop : c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b) := h0.claim.2.1
  obtain ⟨h1, h2, h3⟩ := mqP_ready hL (by rw [hcx.hh]) (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hI0 hQ1 (i := i)
    (by omega) (callRow_task h hps hcx w i) hxs hRy hy
  -- the machine's part, in the memory there
  obtain ⟨hword, ho, hkept, σ', hcall, hfresh⟩ := claimCut_call h hS hRI hps (sinkCallPre_sees hpre hsees')
    (live_of_sees hsees') hc hk
  have he : ({ st0.data with dmem := st.data.dmem } : MachineData) = { m with dmem := st.data.dmem } :=
    (congrArg (fun x : MachineData ↦ { x with dmem := st.data.dmem }) h0.data).trans rfl
  have hcall' : SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ'
      (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) { m with dmem := st.data.dmem } := by
    rw [← he]; exact hcall
  have hrsp : rspOf st0.data = rspOf m := (congrArg rspOf h0.data).trans rfl
  have hrdi : reg st0.data .rdi = reg m .rdi := (congrArg (fun x ↦ reg x .rdi) h0.data).trans rfl
  have hret := claimCut_ret hc
  rw [hrsp] at hret
  rw [hrdi] at hword
  have hc' : ClaimCut rt Ss Sc σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) st0.data.dmem)
      (flagsDone (frameAt m0 1344) st0.data.dmem) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) ka ki
      { m with dmem := st0.data.dmem } st := by rw [← h0.data]; exact hc
  rw [pSegs_zero_run, ← callRow_task h hps hcx w i]
  exact Or.inr
    { entry :=
        { pc := rfl
          data := rfl
          stack := fun _ _ ↦ rfl
          kept := fun _ _ hq ↦ hq
          claim := h0.claim
          lo := h0.lo
          hi := h0.hi
          call := ⟨σ', hcall', hfresh⟩
          rep := hM
          bl := by rw [pstep_snd]; exact h0.bl
          pre := h1
          notDone := h2
          fits := h3 _ h0.fits }
      once := ho
      kept := fun q hq hm ↦ hkept q hq (h0.kept q hq hm)
      ret := hret.trans (word_same fun _ hi ↦
        h0.stack _ (Or.inl (scratchRet_ret (ProverAsm.Runtime.inRange_add hi))))
      back := ⟨st0.data.dmem, st.data.dmem, σ₀, x.1, _, _, repP_shape hR, hword, hc', fun _ _ ↦ rfl⟩ }

/-- **The field `seg` of `SinkCodeSteps` at boundary `0`**, for every call: from `SinkAt0` and `SinkSees`, the machine
gets to a stop or to `SinkAt1`, the model's state after segment `0`. A warm call takes no step (`seg0_sinkAt`). A cold
call runs the program's own instructions up to its `Once::call`, and that call is the segment's last step: the run is
that of `claim_swap_readH`, cut at the call's return (`sinkAt1_of_cut`). `Rd` and `Wr` hold `callRd` and `callWr` at the
state `st`. -/
theorem sinkAt0_seg {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hb : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {σ₀ : RtState} {Rd Wr : BitVec 64 → Prop}
    {L : DataMem → List (BitVec 64 × Nat)} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem)
    (hRd : ∀ q, callRd Ss st.data q → Rd q) (hWr : ∀ q, callWr Ss st.data q → Wr q) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 0 []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨
        (0 + 1 < segs.length ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m · s')) ∨
        SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st₁ s') st := by
  by_cases ho : OnceDone (frameAt m0 1344) st.data.dmem
  · exact seg0_sinkAt h0 ho
  intro _ _
  obtain ⟨sd, pc⟩ := st
  obtain rfl : pc = (keepSink m0).entry := h0.pc
  obtain ⟨σ, hpre⟩ := h0.callPre h hS hps hfa
  obtain ⟨d0, x, hR, -, -, hrun⟩ := claim_swap_readH hpc hpa hpi hpf h hS hRI hps hcx hfa hb hSs hpre
    (sinkSees_data h0.data hsees) h0.rep c hRd hWr
  -- each step up to the call is one instruction
  have hrun' : Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr) _ _ := hrun.of_imp fun _ _ h ↦ Or.inl (Or.inl h)
  refine hrun'.bindR fun s1 hs1 ↦ ?_
  rcases hs1 with hs1 | ⟨hw, -⟩ | ⟨-, hcall⟩
  · exact .done _ (Or.inl hs1)
  · exact absurd hw ho
  -- the `Once::call` is the last step
  refine .step _ _ (Or.inr hcall) fun s2 hs2 ↦ ?_
  rcases hs2 with hs2 | ⟨hcut, -⟩
  · exact .done _ (Or.inl hs2)
  · exact .done _ (Or.inr (Or.inr (sinkAt1_of_cut h hS hRI hps hcx hfa h0 hsees hR hcut)))

end

end

#guard_axioms callRow_task
#guard_axioms sinkAt0_start
#guard_axioms sinkAt0_rep
#guard_axioms sinkAt1_rep
#guard_axioms readCallPre_of_prep
#guard_axioms SinkAt0.callPre
#guard_axioms seg0_sinkAt
#guard_axioms sinkAt1_of_cut
#guard_axioms sinkAt0_seg

end ProverAsm.Commit.X64.Keep
