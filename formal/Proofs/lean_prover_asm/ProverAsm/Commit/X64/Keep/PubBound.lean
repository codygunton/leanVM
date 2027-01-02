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
- `sinkAt1_of_cut`: the state at the return of a cold call's `Once::call` is at boundary `1`.

Not here: boundary `2` and those after it, and the final access sets.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## The call's block -/

/-- The first task of the window `w`. -/
abbrev winTask (cx : Ctx) (P : Place) (w : Nat) : Nat := 2 ^ (cx.sh.h - cx.sh.b - P.b) * (w - 1)

/-- The first row of the call for block `i` of the window `w`. -/
abbrev callRow [Host] (cx : Ctx) (P : Place) (w i : Nat) : Nat :=
  P.firstRow w + i * 2 ^ cx.sh.b

/-- The rows of the call for block `i` of the window `w`. -/
abbrev callRows [Host] (cx : Ctx) (P : Place) (w i : Nat) : List K :=
  blockRows P.N P.rate P.rw cx.sh.b P.lane
    (callRow cx P w i)

/-! ## The boundaries -/

/-- **Boundary `0`**: the call for block `i` of claim `c`, entered with the data `m`, is at the closure's entry in the
state `st`, and the model is in the state `s`.

- `pc`, `data`: the program counter is at the entry, and only memory can differ from `m`.
- `stack`, `kept`: the call's stack and rows are as in `m`, and each byte off the job's `Fresh` stays mapped.
- `call`: the machine's part of the precondition holds of `st`, for some runtime state.
- `rep`, `bl`: memory represents `s`, in which the claim is at the start of block `i`. The sink's invariant at `s` is a
  part of `rep`.
- `pre`, `notDone`, `fits`: the job's clauses for the block, at the model's memory. -/
structure SinkAt0 [Host] (rt : Runtime) (Ss : Nat)
    (P : Place) (cx : Ctx) (a : BitVec 64) (w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop where
  pc : st.pc = P.sink.entry
  data : st.data = { m with dmem := st.data.dmem }
  stack : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx P w i).length) q →
    st.data.dmem.get? q = m.dmem.get? q
  kept : KeptOff (P.readJobP cx a).Fresh m.dmem st.data.dmem
  claim : ClaimOf P.T (2 ^ (cx.sh.h - cx.sh.b - P.b)) c
  lo : c.start ≤ i
  hi : i < c.stop
  call : ∃ σ, SinkCallAt rt Ss P.sink P.readJ P.readHeap σ
      (callRow cx P w i) (callRows cx P w i) st.data ∧
    RtFresh (P.readJobP cx a) σ st.data.dmem
  rep : P.readPRep cx w st.data.dmem s
  bl : mBl (winTask cx P w) c i (s.2 c)
  pre : (P.readJobP cx a).Pre (callRow cx P w i) (callRows cx P w i) s.1
  notDone : ¬ (P.readJobP cx a).Done s.1 (callRow cx P w i)
  fits : (P.readJobP cx a).Fits cx.sh.b (callRow cx P w i)
    (callRows cx P w i).length s.1

/-- **A cold call at the return of its `Once::call`**, the model in the state `s`. Another claim's step can change
memory here. So the cut keeps `ClaimCut` for an old memory only: `ClaimCut` holds `OnceInitPost`, which says that each
flag is clear, and that is false after another claim's `xchg` of its own flag.

- `entry`, `once`: the facts of boundary `0` hold of the memory now, for the call's registers at the entry, and the
  flags are allocated.
- `kept`, `ret`: each byte off `Fresh` that was data memory at the entry is data memory, and the return address is the
  entry's.
- `back`: `Once::call` returned with memory `dc` (`ClaimCut`), for the call entered with memory `d` and a builder `b` of
  the context's shape. The call's stack is as in `dc`. -/
structure SinkCut [Host] (rt : Runtime) (Ss Sc : Nat)
    (P : Place) (cx : Ctx) (a : BitVec 64) (ka ki w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop where
  entry : SinkAt0 rt Ss P cx a w c i { m with dmem := st.data.dmem }
    ⟨{ m with dmem := st.data.dmem }, P.sink.entry⟩ s
  once : OnceDone P.hdr st.data.dmem
  kept : KeptOff (P.readJobP cx a).Fresh m.dmem st.data.dmem
  ret : NativeRustcX64.word st.data.dmem (rspOf m) = NativeRustcX64.word m.dmem (rspOf m)
  back : ∃ (d dc : DataMem) (σ₀ : RtState) (b : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool),
    (b.leaves = cx.lh ∧ b.cut = cx.sh.c ∧ b.numLeaves = 2 ^ cx.sh.h) ∧
    NativeRustcX64.word d (reg m .rdi) = P.hdr ∧
    ClaimCut rt Ss Sc σ₀ b P.np P.up P.ups fp done (callRow cx P w i) (callRows cx P w i) ka ki
      { m with dmem := d } ⟨{ st.data with dmem := dc }, st.pc⟩ ∧
    ∀ q, scratchRet m Ss q → st.data.dmem.get? q = dc.get? q

/-- **Boundary `1`**: a warm call, still at the closure's entry with the flags allocated in the machine's memory, or a
cold call at the return of its `Once::call`. -/
def SinkAt1 [Host] (rt : Runtime) (Ss Sc : Nat)
    (P : Place) (cx : Ctx) (a : BitVec 64) (ka ki w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop :=
  (SinkAt0 rt Ss P cx a w c i m st s ∧ OnceDone P.hdr st.data.dmem) ∨
    SinkCut rt Ss Sc P cx a ka ki w c i m st s

/-! ## The fields -/

section
variable [Host] {rt : Runtime} {S Ss : Nat} {P : Place} {lanes : Nat} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- The task of the call for block `i` is the window's first task plus `i`. -/
theorem callRow_task (h : P.Ok)
    (hcx : P.CtxOk cx lanes) (w i : Nat) :
    callRow cx P w i / 2 ^ cx.sh.b = winTask cx P w + i := by
  have hbb : cx.sh.b + P.b ≤ cx.sh.h := by rw [hcx.hb, hcx.hh]; exact h.kb
  have hwr : 2 ^ (P.N - P.b) = 2 ^ (cx.sh.h - cx.sh.b - P.b) * 2 ^ cx.sh.b := by
    rw [← hcx.hh, ← Nat.pow_add]; congr 1; omega
  show (2 ^ (P.N - P.b) * (w - 1) + i * 2 ^ cx.sh.b) / 2 ^ cx.sh.b =
    2 ^ (cx.sh.h - cx.sh.b - P.b) * (w - 1) + i
  rw [hwr, Nat.mul_right_comm, ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- **The field `start` of `SinkCodeSteps`** for boundary `0`, at the window `w`. -/
theorem sinkAt0_start : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (s : DataMem × (Claim → MLoc)),
    ClaimOf P.T (2 ^ (cx.sh.h - cx.sh.b - P.b)) c → c.start ≤ i → i < c.stop →
    SinkCallAt rt Ss P.sink P.readJ P.readHeap σ
      (P.firstRow w + i * 2 ^ cx.sh.b)
      (blockRows P.N P.rate P.rw cx.sh.b P.lane
        (P.firstRow w + i * 2 ^ cx.sh.b)) m →
    RtFresh (P.readJobP cx a) σ m.dmem →
    P.readPRep cx w m.dmem s →
    mBl (2 ^ (cx.sh.h - cx.sh.b - P.b) * (w - 1)) c i (s.2 c) →
    (P.readJobP cx a).Inv s.1 →
    (P.readJobP cx a).Pre (P.firstRow w + i * 2 ^ cx.sh.b)
      (blockRows P.N P.rate P.rw cx.sh.b P.lane
        (P.firstRow w + i * 2 ^ cx.sh.b)) s.1 →
    ¬ (P.readJobP cx a).Done s.1
      (P.firstRow w + i * 2 ^ cx.sh.b) →
    (P.readJobP cx a).Fits cx.sh.b
      (P.firstRow w + i * 2 ^ cx.sh.b)
      (blockRows P.N P.rate P.rw cx.sh.b P.lane
        (P.firstRow w + i * 2 ^ cx.sh.b)).length s.1 →
    SinkAt0 rt Ss P cx a w c i m ⟨m, P.sink.entry⟩ s :=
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
    (h : SinkAt0 rt Ss P cx a w c i m st s) :
    P.readPRep cx w st.data.dmem s :=
  h.rep

/-- **The field `rep`** at boundary `1`. -/
theorem sinkAt1_rep {Sc ka ki : Nat} (c : Claim) (i : Nat) (m : MachineData) (st : MachineState)
    (s : DataMem × (Claim → MLoc))
    (h : SinkAt1 rt Ss Sc P cx a ka ki w c i m st s) :
    P.readPRep cx w st.data.dmem s :=
  Or.elim h (fun h ↦ h.1.rep) fun h ↦ h.entry.rep

/-! ## The sink's precondition at the machine's memory -/

/-- **A call of `readJobP` in a dispatch meets the sink's precondition**. The job's clauses hold at the model's memory.
They hold at its renaming (`Same`), and then at the machine's
memory, which agrees with the renaming on the job's bytes and heap. -/
theorem readCallPre_of_prep (h : P.Ok)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    {σ : RtState} {k first : Nat} {xs : List K} {m : MachineData} {s : DataMem × (Claim → MLoc)}
    (hc : SinkCallAt rt Ss P.sink P.readJ P.readHeap σ first xs m)
    (hf : RtFresh (P.readJobP cx a) σ m.dmem)
    (hM : P.readPRep cx w m.dmem s)
    (hP : (P.readJobP cx a).Pre first xs s.1)
    (hD : ¬ (P.readJobP cx a).Done s.1 first)
    (hF : (P.readJobP cx a).Fits k first xs.length s.1) :
    Sink.SinkCallPre rt Ss P.sink (P.readJobP cx a) P.readJ
      P.readHeap σ k first xs m := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hHS⟩ := hc
  have hC : (P.readJobP cx a).Composes P.readJ (merkleHeap P.hdr) :=
    merkleP_composes h.layout
      h.free hfa _ _
  obtain ⟨⟨hi, -⟩, d, hd, -, ha⟩ := hM
  -- the renaming and the machine's memory have the same heap, so they agree on the job's bytes and the heap
  have hH : merkleHeap P.hdr d = merkleHeap P.hdr m.dmem :=
    merkleHeap_hdr _ _ fun q hq ↦ (ha q (.inl (readJ_hdr hq))).symm
  have hA : AgreeJH P.readJ (merkleHeap P.hdr) d m.dmem := fun q hq ↦ by
    refine (ha q ?_).symm
    rcases hq with hq | ⟨b, hb, hin⟩
    · exact .inl hq
    · exact .inr ⟨b, by rw [← hH]; exact hb, hin⟩
  have hs : (P.readJobP cx a).Same s.1 d := hC.symm d s.1 hd
  exact ⟨hrt, hrdi, hrsi, hrcx, hks, hC.inv _ _ hA (hC.invSame _ _ hs hi),
    hC.pre _ _ hA _ _ (hC.preSame _ _ hs _ _ hP), hC.notDone _ _ hA _ (hC.notDoneSame _ _ hs _ hD),
    hC.fits _ _ hA _ _ _ (hC.fitsSame _ _ hs _ _ _ hF), hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hf,
    hHS⟩

/-- **The call at boundary `0` meets the sink's precondition** at its state, for some runtime state.
`sinkCallPre_sees` then gives it for the runtime state of the segment. -/
theorem SinkAt0.callPre {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss P cx a w c i m st s)
    (h : P.Ok)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i)) :
    ∃ σ, Sink.SinkCallPre rt Ss P.sink (P.readJobP cx a) P.readJ
      P.readHeap σ cx.sh.b (callRow cx P w i) (callRows cx P w i) st.data := by
  obtain ⟨σ, hc, hf⟩ := h0.call
  exact ⟨σ, readCallPre_of_prep h hfa hc hf h0.rep h0.pre h0.notDone h0.fits⟩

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

/-- **A cold call's segment `0` ends at boundary `1`.** The run from the call's state `st0` at boundary `0`
gives the configuration `x` (`hR`) and, at the return of `Once::call`, its `Cut` (`hcut`). That state is at
boundary `1`, the model's state after segment `0`. `hsees` is the premise of the field `seg`. The block is still at its
first step in the model (`samePRep_startP`), so the job's clauses hold (`mqP_ready`). `claimCut_call` gives the
machine's part. -/
theorem sinkAt1_of_cut (h : P.Ok)
    (hRI : P.Image)
    (hcx : P.CtxOk cx lanes)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    {Sc ka ki : Nat} {c : Claim} {i : Nat} {m : MachineData} {st0 st : MachineState}
    {s0 : DataMem × (Claim → MLoc)} (h0 : SinkAt0 rt Ss P cx a w c i m st0 s0) {σ₀ : RtState}
    (hsees : SinkSees rt Ss (P.readJobP cx a) P.readJ
      P.readHeap (callRows cx P w i) σ₀ m st0.data.dmem)
    {d0 : DataMem} {x : MerkleConf}
    (hR : RepP cx P.hdr P.np P.uptr (2 ^ P.N) P.cut d0
      P.Arena P.Free 0 (st0.data.dmem, canonLs x.2) x)
    (hcut : ClaimCut rt Ss Sc σ₀ x.1 P.np P.up P.ups (flagsOf P.hdr st0.data.dmem)
        (flagsDone P.hdr st0.data.dmem) (callRow cx P w i) (callRows cx P w i) ka ki
        st0.data st ∧
      KeptCut P.hdr Ss σ₀ st0.data st.data.dmem ∧
      P.readPRep cx w st.data.dmem (liftStep c (pstep cx P.hdr
        P.Arena (fun _ ↦ a) (callRow cx P w i / 2 ^ cx.sh.b)) s0)) :
    SinkAt1 rt Ss Sc P cx a ka ki w c i m st
      (runSteps (((pSegs cx P.hdr P.np P.uptr (2 ^ P.N)
        P.cut P.Arena (fun _ ↦ a) (winTask cx P w) c i).getD 0 []).map
          (liftStep c)) s0) := by
  obtain ⟨hc, hk, hM⟩ := hcut
  obtain ⟨σ, hpre⟩ := h0.callPre h hfa
  have hsees' := sinkSees_data h0.data hsees
  have hL := h.layout
  -- the block is at its first step in the model's state after the allocation
  obtain ⟨d1, y, hRy, hy⟩ := samePRep_startP hL hfa h0.rep hpre.2.2.2.2.2.2.1 c
    (callRow cx P w i / 2 ^ cx.sh.b)
  obtain ⟨⟨hI0, -⟩, -⟩ := id h0.rep
  obtain ⟨hQ1, -⟩ := id hM
  obtain ⟨hxs, -⟩ := id h0.pre
  have hhi := h0.hi
  have hstop : c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - P.b) := h0.claim.2.1
  obtain ⟨h1, h2, h3⟩ := mqP_ready hL (by rw [hcx.hh]) (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hI0 hQ1 (i := i)
    (by omega) (callRow_task h hcx w i) hxs hRy hy
  -- the machine's part, in the memory there
  obtain ⟨hword, ho, hkept, σ', hcall, hfresh⟩ := claimCut_call h hRI (sinkCallPre_sees hpre hsees')
    (live_of_sees hsees') hc hk
  have he : ({ st0.data with dmem := st.data.dmem } : MachineData) = { m with dmem := st.data.dmem } :=
    (congrArg (fun x : MachineData ↦ { x with dmem := st.data.dmem }) h0.data).trans rfl
  have hcall' : SinkCallAt rt Ss P.sink P.readJ P.readHeap σ'
      (callRow cx P w i) (callRows cx P w i) { m with dmem := st.data.dmem } := by
    rw [← he]; exact hcall
  have hrsp : rspOf st0.data = rspOf m := (congrArg rspOf h0.data).trans rfl
  have hrdi : reg st0.data .rdi = reg m .rdi := (congrArg (fun x ↦ reg x .rdi) h0.data).trans rfl
  have hret := claimCut_ret hc
  rw [hrsp] at hret
  rw [hrdi] at hword
  have hc' : ClaimCut rt Ss Sc σ₀ x.1 P.np P.up P.ups (flagsOf P.hdr st0.data.dmem)
      (flagsDone P.hdr st0.data.dmem) (callRow cx P w i) (callRows cx P w i) ka ki
      { m with dmem := st0.data.dmem } st := by rw [← h0.data]; exact hc
  rw [pSegs_zero_run, ← callRow_task h hcx w i]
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

end

end

#guard_axioms callRow_task
#guard_axioms sinkAt0_start
#guard_axioms sinkAt0_rep
#guard_axioms sinkAt1_rep
#guard_axioms readCallPre_of_prep
#guard_axioms SinkAt0.callPre
#guard_axioms sinkAt1_of_cut

end ProverAsm.Commit.X64.Keep
