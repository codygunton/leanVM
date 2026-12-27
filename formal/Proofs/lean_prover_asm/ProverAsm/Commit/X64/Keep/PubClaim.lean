module

public import ProverAsm.Commit.X64.Keep.PubCut
public import ProverAsm.Commit.X64.Keep.PubFlag
public import ProverAsm.Commit.X64.Keep.PubStable
public import ProverAsm.Runtime.LibcWitness.Common
import ProverAsm.Heavy

/-!
# The claim's segment of a sink call: boundary `2`

Segment `1` of `pSegs` is the claim's step. This module gives boundary `2`, right after the claim's `xchgb` on a clear
flag, and the segment from boundary `1` to it.

- `SinkAt2`: `absorb` is at its cut `cXs`. The facts speak of the memory now: with the block's flag set back to clear
  (`clearFlag`), the call's precondition holds of it (`SinkAt0`), and memory represents the model's state before the
  claim's step. The call's registers and stack are as the `xchgb` left them (`ClaimXs`). It does not say that the nodes
  and the counters are as at the entry: another claim can write them.
- `sinkAt2_rep`: the field `rep`. `sinkAt2_stable`: the field `stable`.
- `sinkAt1_run`: from boundary `1` to a stop or to the `xchgb`, for a warm and for a cold call.
- `claim_sinkAt2`: the `xchgb` is one step into boundary `2`.
- `sinkAt1_seg`: the field `seg` at boundary `1`. The segment ends in the field's second case: the machine is at an
  atomic access to a flag, and the step after it is into boundary `2`.

Not here: the later boundaries, and the final access sets and flags' words. `Rd`, `Wr` and `L` are parameters.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Bus.X64.Coarsen (usize_known)
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-- The first segment after the flags' allocation is the claim's one step. -/
theorem pSegs_one_run (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (first0 : Nat) (c : Claim) (i : Nat)
    (s : DataMem × (Claim → MLoc)) :
    runSteps (((pSegs cx p base uptr N cut Arena fa first0 c i).getD 1 []).map (liftStep c)) s =
      liftStep c (cstep cx p base uptr N cut Arena fa c (first0 + i)) s := by
  have e : (pSegs cx p base uptr N cut Arena fa first0 c i).getD 1 [] =
      [cstep cx p base uptr N cut Arena fa c (first0 + i)] :=
    (pSegs_succ cx p base uptr N cut Arena fa first0 c i 0).trans rfl
  rw [e]
  rfl

/-! ## The boundary -/

/-- The claim's step of task `t`, on the state of all claims, for the job at the window. -/
noncomputable abbrev claimStep [Host] (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat)
    (m0 : MachineData) (pin : JPins) (a : BitVec 64) (c : Claim) (t : Nat) :
    DataMem × (Claim → MLoc) → DataMem × (Claim → MLoc) :=
  liftStep c (cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) c t)

/-- **The call's registers and stack right after its `xchgb` on a clear flag**: `absorb` was at its cut `cXs` with
memory `dc`, for the call entered with memory `d` and a builder `b` of the context's shape. CL holds the old flag `0`.
The call's stack is as in `dc`. Nothing is said of the other bytes of the memory now. -/
def ClaimXs [Host] (rt : Runtime) (Ss : Nat) (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx)
    (ka w i : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ (d dc : DataMem) (σ₀ : RtState) (b : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool),
    (b.leaves = cx.lh ∧ b.cut = cx.sh.c ∧ b.numLeaves = 2 ^ cx.sh.h) ∧
    word d (reg m .rdi) = frameAt m0 1344 ∧
    (∃ m1, Sink.Tail { m with dmem := d } m1 ∧ ∃ g, AtF ka m1 Absorb.fsz σ₀ Ss (Xa m1 b pin.np pin.up pin.ups fp)
      Absorb.cXs (Absorb.PXs rt Ss σ₀ m1 (Xa m1 b pin.np pin.up pin.ups fp) (Xn m1 b pin.np pin.up pin.ups) b fp done
        (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)) g ⟨{ st.data with dmem := dc }, st.pc⟩
      (rtRel σ₀.own)) ∧
    low .W8 (st.data.regs.get64 .rcx) = low .W8 (BitVec.ofNat 64 0) ∧
    ∀ q, scratchRet m Ss q → st.data.dmem.get? q = dc.get? q

/-- **Boundary `2`**: the call for block `i` of claim `c`, entered with the data `m`, is right after its claim's `xchgb`
on a clear flag, in the state `st`. The model is in the state `s`, in which the claim holds the block's task.

- `claimed`: `s` is the claim's step from a state `s₁`. With the block's flag set back to clear, the memory now
  represents `s₁` and has all facts of boundary `0`, for the call's registers at the entry.
- `once`, `rep`: the flags are allocated, and the memory now represents `s`.
- `kept`, `ret`: each byte off `Fresh` that was data memory at the entry is data memory, and the return address is the
  entry's.
- `back`: the call's registers and its stack. -/
structure SinkAt2 [Host] (rt : Runtime) (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat)
    (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop where
  claimed : ∃ s₁, SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i
      { m with dmem := clearFlag (frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) }
      ⟨{ m with dmem := clearFlag (frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) },
        (keepSink m0).entry⟩ s₁ ∧
    s = claimStep cx σ0 T sc lanes m0 pin a c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) s₁
  once : OnceDone (frameAt m0 1344) st.data.dmem
  rep : readPRep cx σ0 T sc lanes m0 pin w st.data.dmem s
  kept : KeptOff (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh m.dmem st.data.dmem
  ret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m)
  back : ClaimXs rt Ss m0 msg pin cx ka w i m st

/-! ## The runtime and the flag's byte -/

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {d d' : DataMem} {b : BitVec 64 × Nat} {A : BitVec 64}

/-- **A change of one byte of a live block keeps the runtime's clauses.** The byte is neither the runtime's nor in one
of its GOT slots. -/
theorem rtAt_flag (h : RtAt rt σ d) (hb : b ∈ σ.live) (hA : InRange b.1 b.2 A)
    (hs : SameOutside d d' (InRange A 1)) (hk : (d'.get? A).isSome) : RtAt rt σ d' := by
  obtain ⟨hinv, hla, hgs⟩ := h
  have hno : ∀ q, InRange A 1 q → ¬ σ.own q := fun q hq ho ↦ by
    rw [eq_of_sub_lt_one hq, eq_add_of_inRange hA] at ho
    exact hla.1 b hb _ hA ho
  refine ⟨rt.inv_frame σ d d' hinv fun q ho ↦ hs q fun hq ↦ hno q hq ho,
    ProverAsm.Runtime.LibcWitness.LiveApart.kept hla fun q hq ↦ ?_,
    ProverAsm.Runtime.LibcWitness.GotSlots.frame hgs fun l hl i hi ↦ hs _ fun hq ↦ ?_⟩
  · by_cases h1 : InRange A 1 q
    · rw [eq_of_sub_lt_one h1]; exact hk
    · rw [hs q h1]; exact hq
  · exact hgs.2.1 b hb l hl i hi (by rw [eq_of_sub_lt_one hq]; exact hA)

omit [Kraken.Labels] in
/-- What the runtime can hand out is still `Fresh` after a change of one byte that stays data memory. -/
theorem rtFresh_flag {j : SinkJob} (hf : RtFresh j σ d) (hs : SameOutside d d' (InRange A 1))
    (hk : (d'.get? A).isSome) : RtFresh j σ d' := by
  intro q hq
  rcases hq with ho | hu | ⟨i, hi, -⟩
  · exact hf q (Or.inl ho)
  · have hne : ¬ InRange A 1 q := fun h ↦ by
      rw [eq_of_sub_lt_one h, Option.isNone_iff_eq_none] at hu
      rw [hu] at hk
      cases hk
    rw [hs q hne] at hu
    exact hf q (Or.inr (Or.inl hu))
  · exact absurd hi (Nat.not_lt_zero i)

/-- A byte of the job's heap is on neither the call's stack nor its rows. -/
theorem sinkCallAt_off {S : Nat} {sink : Sink} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    {first : Nat} {xs : List K} {m : MachineData} (hc : SinkCallAt rt S sink J H σ first xs m) (hb : b ∈ H m.dmem)
    (hA : InRange b.1 b.2 A) : ¬ (scratchRet m S A ∨ InRange (reg m .rdx) (8 * xs.length) A) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrH, hHS⟩ := hc
  rintro (hs | hr)
  · exact hHS b hb A hA hs
  · refine hrH _ hr b hb ?_
    unfold off
    rw [← eq_add_of_inRange hr]
    exact hA

end

/-- The heap of the job is the same after a change of a flag's byte. -/
theorem readHeap_flag {lanes : Nat} {m0 : MachineData} {pin : JPins} {base : BitVec 64} {uptr : Nat → BitVec 64}
    {N cut : Nat} {Arena Free : BitVec 64 → Prop} {d d' : DataMem} {t : Nat}
    (hL : Layout (frameAt m0 1344) base uptr N cut Arena Free)
    (ha : Arena (flagsPtr (frameAt m0 1344) d + BitVec.ofNat 64 t))
    (hs : SameOutside d d' (InRange (flagsPtr (frameAt m0 1344) d + BitVec.ofNat 64 t) 1)) :
    readHeap lanes m0 pin d' = readHeap lanes m0 pin d :=
  congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ (pinRegions lanes m0 pin).tail) (merkleHeap_flag hL ha hs)

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The call's block is at its first step** in the model's state of boundary `0`. -/
theorem SinkAt0.start {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) :
    ∃ d1 y, RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d1
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) (winTask cx pin w) s y ∧
      AtStart (y.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) := by
  obtain ⟨⟨-, d1, y, hRy, -⟩, -⟩ := id h0.rep
  obtain ⟨-, d2, z, hRz, hz, -⟩ := id h0.pre
  exact ⟨d1, y, hRy,
    (atStart_detP (d := s.1) (ls' := s.2) (layout_of_pin h hS hps) hRz hRy (lt_of_atStartP hRz hz)).mp hz⟩

/-- **The field `rep`** at boundary `2`. -/
theorem sinkAt2_rep {ka : Nat} (c : Claim) (i : Nat) (m : MachineData) (st : MachineState)
    (s : DataMem × (Claim → MLoc)) (h2 : SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m st s) :
    readPRep cx σ0 T sc lanes m0 pin w st.data.dmem s :=
  h2.rep

/-! ## The segment -/

/-- **From boundary `1` to the claim's `xchgb`**, or a stop. A warm call runs from the closure's entry
(`claim_warm`), and a cold call from the return of its `Once::call` (`sinkCut_claim`). Both give the same facts, of
the memory of `st`: those of boundary `0`, the flags allocated, the configuration `x` that it represents, and
`absorb`'s precondition for it. -/
theorem sinkAt1_run {kc ka ki Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h1 : SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s)
    {σ₀ : RtState}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) :
    SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i { m with dmem := st.data.dmem }
        ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩ s ∧
      OnceDone (frameAt m0 1344) st.data.dmem ∧
      KeptOff (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh m.dmem st.data.dmem ∧
      word st.data.dmem (rspOf m) = word m.dmem (rspOf m) ∧
      ∃ d0 x, RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
          d0 (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (st.data.dmem, canonLs x.2) x ∧
        AtStart (x.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) ∧
        (∀ m1, Sink.Tail { m with dmem := st.data.dmem } m1 → AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups
          (flagsOf (frameAt m0 1344) st.data.dmem) (flagsDone (frameAt m0 1344) st.data.dmem)
          (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m1) ∧
        Eventually (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe)
          (fun s' ↦ AtStop s' ∨
            (ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) st.data.dmem)
                (flagsDone (frameAt m0 1344) st.data.dmem) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) ka
                { m with dmem := st.data.dmem } s' ∧
              ClaimRep cx σ0 T sc lanes m0 pin w s (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) s')) st := by
  rcases h1 with ⟨h0, ho⟩ | hs
  · -- a warm call, at the closure's entry
    obtain ⟨σ, hpre0⟩ := h0.here.callPre h hS hps hfa
    have hpre1 := sinkCallPre_sees hpre0 (sinkSees_data (m' := { m with dmem := st.data.dmem }) rfl hsees)
    have hpre := sinkCallPre_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hpre1
    have hI := claimImage_of_readP h hRI hpre (live_of_sees hsees)
    obtain ⟨d0, x, hR, hst, hA⟩ := apreW_of_sinkCallP h hS hps hcx hpre hI
    have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
    have hword : word st.data.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hI.env
    obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, hsJ, -⟩ := id hpre
    obtain ⟨hxs, -⟩ := id h0.pre
    have hdm : Mapped st.data.dmem (reg m .rdi) 8 := by rw [hrdi]; exact hI.envm
    have hdnw : NoWrap (reg m .rdi) 8 := by rw [hrdi]; exact noWrap_slot h (by decide) (by decide)
    have hwarm : OnceDone (word st.data.dmem (reg m .rdi)) st.data.dmem := by rw [hword]; exact ho
    have hrun : Eventually (step1Acc (prefixRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe)
        (fun s' ↦ AtStop s' ∨ ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) st.data.dmem)
          (flagsDone (frameAt m0 1344) st.data.dmem) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) ka
          { m with dmem := st.data.dmem } s') ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩ :=
      claim_warm (m := { m with dmem := st.data.dmem }) hpc (hpc.label (j := 0) rfl) hpa hrt.1 hdm hdnw hA hSs hwarm
    have hrun' : Eventually (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe) _
        ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩ :=
      (eventually_accFrame hrun).of_imp fun _ _ h' ↦
        Kraken.Effects.AllAcc.mono (fun q hq ↦ Or.inr (Or.inl hq)) (fun _ hq ↦ hq) h'
    have he : st = ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩ := by
      have e : ∀ d p, st.data = d → st.pc = p → st = ⟨d, p⟩ := fun d p h1 h2 ↦ by subst h1 h2; rfl
      exact e _ _ h0.data h0.pc
    refine ⟨h0.here, ho, h0.kept, word_same fun _ hi ↦
      h0.stack _ (Or.inl (scratchRet_ret (ProverAsm.Runtime.inRange_add hi))), d0, x, hR, hst, hA,
      (congrArg (Eventually _ _) he).mpr (hrun'.monoR fun s' ⟨hs', hk⟩ ↦ hs'.imp_right fun hs' ↦ ⟨hs', ?_⟩)⟩
    exact claimAt_repP (m := { m with dmem := st.data.dmem }) h hS hps hcx hpa hword hxs hsJ hR h0.rep hk hs'
  · obtain ⟨d0, x, hR, hst, -, hA, hrun⟩ := sinkCut_claim hpa hpi h hS hRI hps hcx hfa hSs hs hsees
    exact ⟨hs.entry, hs.once, hs.kept, hs.ret, d0, x, hR, hst, hA,
      hrun.monoR fun _ hs' ↦ hs'.imp_right fun hs' ↦ ⟨hs'.1, hs'.2.1⟩⟩

/-- **The frame at `cXs` holds the call's return address.** -/
theorem cXs_ret {ka : Nat} {σ₀ : RtState} {X : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {m1 : MachineData} {s : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : AtF ka m1 Absorb.fsz σ₀ Ss X Absorb.cXs P g s rel) :
    word s.data.dmem (rspOf m1) = g 16 ∧ g 16 = word m1.dmem (rspOf m1) := by
  have hb0 : (Absorb.cXs.envAt ka g s.data).regions[0]? = some (g 17, Absorb.fsz + 8) := rfl
  have hu := usize_known hA.m hA.m hb0 (off := Absorb.fsz) (v := .var 16) (by decide) (by decide) (fun _ _ ↦ rfl)
  rw [hA.fixed.base] at hu
  refine ⟨?_, hA.fixed.ret⟩
  rw [ProverAsm.Bus.X64.word_of_usizeAt hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- **The claim's `xchgb` is one step into boundary `2`.** The call has the facts of boundary `0` in memory `D`, with
the flags allocated, and its run wrote only its stack up to the state `sx` at the `xchgb` (`hso`). The runtime's state
at `sx` is the one that `absorb`'s facts there name (`OnceAt`), so boundary `0`'s facts hold of the memory of `sx`. The
`xchgb` changes the flag's byte alone, from clear to set. So the memory after it with that flag cleared is the memory of
`sx`. -/
theorem claim_sinkAt2 {ka : Nat} (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {D : DataMem} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i { m with dmem := D }
      ⟨{ m with dmem := D }, (keepSink m0).entry⟩ s)
    (hkept : KeptOff (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh m.dmem D)
    (hret : word D (rspOf m) = word m.dmem (rspOf m)) {σ₀ : RtState}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m D) {d0 : DataMem} {x : MerkleConf}
    (hR : RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (D, canonLs x.2) x)
    (hst : AtStart (x.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)))
    (hA : ∀ m1, Sink.Tail { m with dmem := D } m1 → AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups
      (flagsOf (frameAt m0 1344) D) (flagsDone (frameAt m0 1344) D) (callRow cx m0 msg pin w i)
      (callRows cx m0 msg pin w i) m1) {sx : MachineState}
    (hx : ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) D) (flagsDone (frameAt m0 1344) D)
      (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) ka { m with dmem := D } sx)
    (hrep : ClaimRep cx σ0 T sc lanes m0 pin w s (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) sx)
    (hso : SameOutside D sx.data.dmem (scratchRet m Ss)) :
    step1 Host.exe sx (SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m ·
      (claimStep cx σ0 T sc lanes m0 pin a c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) s)) := by
  -- the call's precondition in the memory `D`, from the runtime state `σ₀`
  obtain ⟨σ, hpre0⟩ := h0.callPre h hS hps hfa
  have hpre1 := sinkCallPre_sees hpre0 (sinkSees_data (m' := { m with dmem := D }) rfl hsees)
  have hpre := sinkCallPre_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hpre1
  have hI := claimImage_of_readP h hRI hpre (live_of_sees hsees)
  have hword : word D (reg m .rdi) = frameAt m0 1344 := by
    rw [show reg m .rdi = frameAt m0 296 from hpre.2.1]; exact hI.env
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, -, -, -, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, -, hHS⟩ :=
    id hpre1
  have hc0 : SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ₀
      (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) { m with dmem := D } :=
    ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hHS⟩
  -- the runtime state `σ2` at the `xchgb`
  obtain ⟨m1, ht, g, hX⟩ := id hx
  obtain ⟨⟨-, -, -, ⟨σ2, _, hσ, hkl, -⟩, -⟩, -⟩ := id hX.p
  have hd1 : m1.dmem = D := ht.1
  have hkr : ∀ q, ¬ σ₀.own q → (D.get? q).isSome → (sx.data.dmem.get? q).isSome := fun q h1 h2 ↦
    hX.kept.getRt h1 (by rw [hd1]; exact h2)
  have hown2 : ∀ q, σ2.own q → σ₀.own q ∨ (D.get? q).isNone := fun q hq ↦ by
    rcases hσ.2.2.2 q hq with h1 | h1 | h1
    · exact Or.inl h1
    · unfold Unm at h1
      rw [hd1] at h1
      exact Or.inr h1
    · exact h1.elim
  -- the call's stack, its rows and the job's bytes are data memory and not the runtime's
  have hmy : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
      readJ m0 lanes pin q → ¬ σ₀.own q ∧ (D.get? q).isSome := fun q hq ↦ by
    refine ⟨hsees.2.2.2 q (hq.imp_right fun hq ↦ hq.imp_right Or.inl), ?_⟩
    rcases hq with hq | hq | hq
    · exact mapped_of_scratchRet hrt.1 hq
    · exact rows_mapped hks hq
    · exact (readHeap_composes (msg := msg) h hS hps hfa).mapped _ _ hInv hq
  have hno : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
      readJ m0 lanes pin q → ¬ σ2.own q := fun q hq ho ↦ by
    obtain ⟨h1, h2⟩ := hmy q hq
    rcases hown2 q ho with h3 | h3
    · exact h1 h3
    · rw [Option.isNone_iff_eq_none.mp h3] at h2; cases h2
  -- the header is off the stack, so the heap is the same
  have hHx : readHeap lanes m0 pin sx.data.dmem = readHeap lanes m0 pin D :=
    congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ (pinRegions lanes m0 pin).tail)
      (merkleHeap_hdr D sx.data.dmem fun q hq ↦ hso q fun hq' ↦ hsJ q hq' (readJ_hdr hq))
  have hHb : ∀ b ∈ readHeap lanes m0 pin sx.data.dmem, b ∈ readHeap lanes m0 pin D := fun b hb ↦ by
    rwa [hHx] at hb
  have hc2 := sinkCallAt_change (M' := sx.data.dmem) hc0
    (fun q hq ↦ hkr q (hmy q (Or.inl hq)).1 (hmy q (Or.inl hq)).2)
    (fun q hq ↦ hso q (ProverAsm.Runtime.Fragment.not_scratchRet_of_offStack (m := { m with dmem := D }) hrt.1 hoff
      hq))
    ⟨hσ.1, hσ.2.1, hσ.2.2.1⟩ (fun b hb ↦ hkl.1 b (hsees.2.1 b (hHb b hb))) hno fun b hb ↦ Or.inl (hHb b hb)
  have hfr : RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ2 sx.data.dmem := by
    have hD : ∀ q, σ₀.own q ∨ (D.get? q).isNone → (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh q :=
      fun q hq ↦ hsees.2.2.1 q (hq.imp_right Or.inl)
    intro q hq
    rcases hq with ho | hu | ⟨j, hj, -⟩
    · exact hD q (hown2 q ho)
    · have h1 := hX.kept.isNoneRt hu
      rw [hd1] at h1
      exact hD q h1
    · exact absurd hj (Nat.not_lt_zero j)
  have h0x : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i { m with dmem := sx.data.dmem }
      ⟨{ m with dmem := sx.data.dmem }, (keepSink m0).entry⟩ s :=
    { pc := rfl
      data := rfl
      stack := fun _ _ ↦ rfl
      kept := fun _ _ hq ↦ hq
      claim := h0.claim
      lo := h0.lo
      hi := h0.hi
      call := ⟨σ2, hc2, hfr⟩
      rep := hrep.1
      bl := h0.bl
      pre := h0.pre
      notDone := h0.notDone
      fits := h0.fits }
  -- the flag's byte
  have hL := layout_of_pin h hS hps
  obtain ⟨d1, y, hRy, hy⟩ := h0.start h hS hps
  have hAx := (samePRep_flags hL hrep.1 hrep.2.1).1.2 _ hrep.2.2.1
  have hclear := hrep.2.2.2.2 _ _ y hRy hy
  obtain ⟨hxs, -⟩ := id h0.pre
  obtain ⟨hr0, hlen⟩ := rowBlock_readP h hcx hR hxs
  have hswap := claim_swap_at hpa hA hSs hword (fun _ hsh hbl ↦ blockLog_of hsh hbl hr0 hlen)
    (done_of_startP h hS hps hR hst) hx
  have hlo := h0.lo
  have hhi := h0.hi
  have hown : callRow cx m0 msg pin w i / 2 ^ cx.sh.b ∈ Ctx.claimBlocks (winTask cx pin w) c :=
    List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨hlo, by omega⟩, (callRow_task h hps hcx w i).symm⟩
  refine step1_mono (Kraken.Effects.AllAcc.all hswap) fun s2 hs2 ↦ ?_
  obtain ⟨hxs2, hrcx2, hone, hk, -⟩ := hs2
  have hclr : clearFlag (frameAt m0 1344) s2.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = sx.data.dmem :=
    clearFlag_undo hL hAx hk hclear
  refine
    { claimed := ⟨s, by rw [hclr]; exact h0x, rfl⟩
      once := (flag_words hL hAx hk).1.mpr hrep.2.1
      rep := claim_swap_rep h hS hps hfa hrep hRy hy hown h0.claim.2.1 hone hk
      kept := fun q hq hm ↦ ?_
      ret := ?_
      back := ⟨D, s2.data.dmem, σ₀, x.1, _, _, repP_shape hR, hword, hxs2, hrcx2, fun _ _ ↦ rfl⟩ }
  · have h1 := hkr q (fun ho ↦ hq (hsees.2.2.1 q (Or.inl ho))) (hkept q hq hm)
    by_cases hq' : InRange (flagsPtr (frameAt m0 1344) sx.data.dmem +
        BitVec.ofNat 64 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) 1 q
    · exact Option.isSome_iff_exists.mpr ⟨1, by rw [eq_of_sub_lt_one hq']; exact hone⟩
    · rw [hk q hq']; exact h1
  · obtain ⟨m2, ht2, g2, hX2⟩ := id hxs2
    obtain ⟨e1, e2⟩ := cXs_ret hX2
    have e3 : rspOf m2 = rspOf m := (Sink.rspOf_tail ht2).trans rfl
    have e4 : m2.dmem = D := ht2.1
    rw [e3] at e1
    rw [e3, e4] at e2
    exact (e1.trans e2).trans hret

/-- **The field `seg` of `SinkCodeSteps` at boundary `1`**, for every call: from `SinkAt1` and `SinkSees`, the machine
gets to a stop or to an atomic access to the block's flag from which one step ends at boundary `2`, the model's state
after segment `1`. The instructions before it read within `callRd` and write only the call's stack. `L` holds the
flags' words (`hLf`). No step is a call that uses the runtime's memory, so the states `pr` from which such a call may
start are free. -/
theorem sinkAt1_seg {kc ka ki Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {σ₀ : RtState} {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop}
    {L : DataMem → List (BitVec 64 × Nat)}
    (hLf : ∀ d, OnceDone (frameAt m0 1344) d → ∀ t < flagsLen (frameAt m0 1344) d,
      (flagsPtr (frameAt m0 1344) d + BitVec.ofNat 64 t, 1) ∈ L d) {c : Claim} {i : Nat} {m : MachineData}
    {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h1 : SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem)
    (hRd : ∀ q, callRd Ss { m with dmem := st.data.dmem } q → Rd q) (hWr : ∀ q, scratchRet m Ss q → Wr q) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 1 []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨
        (1 + 1 < segs.length ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m · s')) ∨
        SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m st₁ s') st := by
  intro segs s'
  have hs' : s' = claimStep cx σ0 T sc lanes m0 pin a c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) s :=
    (pSegs_one_run cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i s).trans
        (congrArg (fun t ↦ claimStep cx σ0 T sc lanes m0 pin a c t s) (callRow_task h hps hcx w i)).symm
  have hlen : 1 + 1 < segs.length := Nat.lt_of_lt_of_eq (show 1 + 1 < 67 by decide)
    (pSegs_length_eq cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).symm
  rw [hs']
  obtain ⟨h0, ho, hkept, hret, d0, x, hR, hst, hA, hrun⟩ :=
    sinkAt1_run hpc hpa hpi h hS hRI hps hcx hfa hSs h1 hsees
  -- each step up to the `xchgb` is one instruction
  have hrun' : Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr) _ _ :=
    (eventually_accFrame hrun).of_imp fun _ _ h' ↦
      Or.inl (Or.inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr h')))
  refine hrun'.monoR fun sx ⟨hs, hk⟩ ↦ hs.imp_right fun ⟨hx, hrep⟩ ↦ Or.inl ⟨hlen, ?_,
    claim_sinkAt2 hpa h hS hRI hps hcx hfa hSs h0 hkept hret hsees hR hst hA hx hrep hk⟩
  obtain ⟨k, op, sz, h2, h3, h4, b, hb, h5⟩ := hrep.2.2.2.1
  rw [List.mem_singleton] at hb
  subst hb
  exact ⟨k, op, sz, h2, h3, h4, _, hLf _ hrep.2.1 _ hrep.2.2.1, h5⟩

/-! ## Another claim's step -/

/-- **The field `stable` of `SinkCodeSteps`** at boundary `2`. Another claim makes steps of the model, and the call
goes on in the memory `M'` there.

- The two claims' steps commute (`claim_other`). So the model's new state is the claim's step from a state `s₁'`, which
  the other claim's step gives from `s₁`.
- `M'` with the block's flag cleared represents `s₁'` (`samePRep_unswap`). It differs from `M'` in one byte of a live
  block, so the runtime's clauses pass between the two memories (`rtAt_flag`).
- So `claimed` is `sinkAt0_stable`, for the memories with the flag cleared.
- `once`, `rep`, `kept`, `ret`, `back`: as at boundary `1`. The call's registers and stack are as before. -/
theorem sinkAt2_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) :
    ∀ {ka : Nat} (c : Claim) (i : Nat) (_ : RtState) (m : MachineData) (st : MachineState)
      (s s' : DataMem × (Claim → MLoc)) (M' : DataMem),
    SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m st s →
    OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s' →
    readPRep cx σ0 T sc lanes m0 pin w M' s' →
    KeptOff (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh st.data.dmem M' →
    (∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q) →
    (∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap lanes m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap lanes m0 pin M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) st.data.dmem q)) ∧
        RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ₁ M' ∧
        ∀ b ∈ readHeap lanes m0 pin M', b ∈ readHeap lanes m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) →
    SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  intro ka c i σ m st s s' M' h2 hstep hM hkept hk hrt
  have hL := layout_of_pin h hS hps
  have hoM' := sinkOnce_stable h hS hps h2.rep h2.once hstep hM
  obtain ⟨s₁, h0, rfl⟩ := h2.claimed
  obtain ⟨d1, y, hRy, hy⟩ := h0.start h hS hps
  obtain ⟨hQ, -⟩ := id h0.rep
  have ht := lt_of_atStartP hRy hy
  -- the block's flag in the two memories
  have hgD := samePRep_flags hL h2.rep h2.once
  have hgM := samePRep_flags hL hM hoM'
  have hmD := samePRep_mapped hL h2.rep h2.once ht
  have hAD := hgD.1.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) (by rw [hgD.2]; exact ht)
  have hAM := hgM.1.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) (by rw [hgM.2]; exact ht)
  have hsD := clearFlag_out (p := frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
  have hsM := clearFlag_out (p := frameAt m0 1344) M' (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
  have hmM : ((clearFlag (frameAt m0 1344) M' (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)).get?
      (flagsPtr (frameAt m0 1344) M' + BitVec.ofNat 64 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b))).isSome := by
    rw [clearFlag_get]; simp
  have hHD : readHeap lanes m0 pin (clearFlag (frameAt m0 1344) st.data.dmem
      (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) = readHeap lanes m0 pin st.data.dmem := readHeap_flag hL hAD hsD
  have hHM : readHeap lanes m0 pin (clearFlag (frameAt m0 1344) M' (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) =
      readHeap lanes m0 pin M' := readHeap_flag hL hAM hsM
  have hbD := readHeap_sub (lanes := lanes) (pin := pin) _ _ (mem_merkleHeap h2.once)
  have hbM := readHeap_sub (lanes := lanes) (pin := pin) _ _ (mem_merkleHeap hoM')
  have hiD : InRange (flagsPtr (frameAt m0 1344) st.data.dmem) (flagsLen (frameAt m0 1344) st.data.dmem)
      (flagsPtr (frameAt m0 1344) st.data.dmem + BitVec.ofNat 64 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) :=
    ProverAsm.Runtime.inRange_add (by rw [hgD.2]; exact ht)
  have hiM : InRange (flagsPtr (frameAt m0 1344) M') (flagsLen (frameAt m0 1344) M')
      (flagsPtr (frameAt m0 1344) M' + BitVec.ofNat 64 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) :=
    ProverAsm.Runtime.inRange_add (by rw [hgM.2]; exact ht)
  -- the flag cleared in the first memory and set back is a change of the same byte
  have hback : ∀ σ₀, RtAt rt σ₀ (clearFlag (frameAt m0 1344) st.data.dmem
      (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) → (∀ b ∈ readHeap lanes m0 pin st.data.dmem, b ∈ σ₀.live) →
      RtAt rt σ₀ st.data.dmem :=
    fun σ₀ hR0 hl0 ↦ rtAt_flag hR0 (hl0 _ hbD) hiD (fun q hq ↦ (hsD q hq).symm) hmD
  -- each flag is off the call's stack and its rows
  obtain ⟨σ₂, hc, -⟩ := id h0.call
  have hoffD : ∀ b ∈ readHeap lanes m0 pin st.data.dmem, ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
      InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q) := fun b hb q hq ↦ by
    rw [← hHD] at hb
    exact sinkCallAt_off (m := { m with dmem := (clearFlag (frameAt m0 1344) st.data.dmem
      (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) }) (H := readHeap lanes m0 pin) hc hb hq
  have hoffM : ¬ (scratchRet m Ss (flagsPtr (frameAt m0 1344) M' +
        BitVec.ofNat 64 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) ∨
      InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) (flagsPtr (frameAt m0 1344) M' +
        BitVec.ofNat 64 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b))) := by
    obtain ⟨⟨-, hinv, hla, -, hgs, -⟩, -, -, -, -, -, -, -, -, hHl, -⟩ := id hc
    have hHl' : ∀ b ∈ readHeap lanes m0 pin (clearFlag (frameAt m0 1344) st.data.dmem
        (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)), b ∈ σ₂.live := hHl
    rw [hHD] at hHl'
    obtain ⟨σ₁, -, -, -, -, hb1⟩ := hrt σ₂ (hback σ₂ ⟨hinv, hla, hgs⟩ hHl') hHl'
    exact (hb1 _ hbM).elim (fun hb ↦ hoffD _ hb _ hiM) fun hn ↦ hn _ hiM
  -- the other claim's steps, from the state before the claim's
  have key : ∃ s₁', OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
        (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
          (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s₁ s₁' ∧
      s' = claimStep cx σ0 T sc lanes m0 pin a c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) s₁' ∧
      MQP cx (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) (winTask cx pin w)
        (2 ^ (cx.sh.h - cx.sh.b - pin.b)) s₁' ∧
      OnceDone (frameAt m0 1344) s₁'.1 ∧
      ∃ d2 x, RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
          d2 (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) (winTask cx pin w) s₁' x ∧
        AtStart (x.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) := by
    have ho1 : OnceDone (frameAt m0 1344) s₁.1 := (samePRep_once (J := readJ m0 lanes pin) readJ_header h0.rep).mp
      ((flag_words hL hAD hsD).1.mpr h2.once)
    have hlo := h0.lo
    have hhi := h0.hi
    rcases hstep with rfl | ⟨c', l, hc', hcc, hl, rfl⟩
    · exact ⟨s₁, Or.inl rfl, rfl, hQ, ho1, d1, y, hRy, hy⟩
    · have hap := hcc.2
      obtain ⟨e1, e2, e3, e4⟩ := claim_others hL (free_of_inv hQ.1) hfa (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _)
        hc'.2.1 (fun e ↦ hcc.1 (congrArg Claim.worker e)) (callRow_task h hps hcx w i) (by omega) l s₁ hl hQ ho1
        ⟨d1, y, hRy, hy⟩
      exact ⟨_, Or.inr ⟨c', l, hc', hcc, hl, rfl⟩, e4, e1, e2, e3⟩
  obtain ⟨s₁', hstep1, rfl, hQ', ho', d2, x, hRx, hxs⟩ := key
  have hrep1 : readPRep cx σ0 T sc lanes m0 pin w (clearFlag (frameAt m0 1344) M'
      (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) s₁' := samePRep_unswap hL hQ' ho' hRx hxs hM
  -- the premises of `stable` for the memories with the flag cleared
  have hkept1 : KeptOff (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh
      (clearFlag (frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b))
      (clearFlag (frameAt m0 1344) M' (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) := fun q hq hm ↦ by
    rw [hsD q fun h' ↦ hq (by rw [eq_of_sub_lt_one h']; exact hAD)] at hm
    rw [hsM q fun h' ↦ hq (by rw [eq_of_sub_lt_one h']; exact hAM)]
    exact hkept q hq hm
  have hk1 : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      (clearFlag (frameAt m0 1344) M' (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)).get? q =
        (clearFlag (frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)).get? q := fun q hq ↦ by
    rw [hsM q fun h' ↦ hoffM (by rw [← eq_of_sub_lt_one h']; exact hq),
      hsD q fun h' ↦ hoffD _ hbD _ hiD (by rw [← eq_of_sub_lt_one h']; exact hq)]
    exact hk q hq
  have hJ : JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (clearFlag (frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) =
        JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) st.data.dmem := by
    funext q
    unfold JobByte
    rw [hHD]
  have hrt1 : ∀ σ₀, RtAt rt σ₀ (clearFlag (frameAt m0 1344) st.data.dmem
        (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) →
      (∀ b ∈ readHeap lanes m0 pin (clearFlag (frameAt m0 1344) st.data.dmem
        (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)), b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ (clearFlag (frameAt m0 1344) M' (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) ∧
        (∀ b ∈ readHeap lanes m0 pin (clearFlag (frameAt m0 1344) M'
          (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)), b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) (clearFlag (frameAt m0 1344) st.data.dmem
            (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q)) ∧
        RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ₁
          (clearFlag (frameAt m0 1344) M' (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) ∧
        ∀ b ∈ readHeap lanes m0 pin (clearFlag (frameAt m0 1344) M' (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)),
          b ∈ readHeap lanes m0 pin (clearFlag (frameAt m0 1344) st.data.dmem
            (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q) := by
    intro σ₀ hR0 hl0
    rw [hHD] at hl0
    obtain ⟨σ₁, b1, b2, b3, b4, b5⟩ := hrt σ₀ (hback σ₀ hR0 hl0) hl0
    rw [hHD, hHM, hJ]
    exact ⟨σ₁, rtAt_flag b1 (b2 _ hbM) hiM hsM hmM, b2, b3, rtFresh_flag b4 hsM hmM, b5⟩
  have hst0 := sinkAt0_stable h hS hps hcx hfa c i σ _ _ s₁ s₁' _ h0 hstep1 hrep1 hkept1 hk1 hrt1
  obtain ⟨d, dc, σ₃, b, fp, done, hb, hw, hc3, hr, hag⟩ := h2.back
  exact
    { claimed := ⟨s₁', hst0.here, rfl⟩
      once := hoM'
      rep := hM
      kept := fun q hq hm ↦ hkept q hq (h2.kept q hq hm)
      ret := (word_same fun _ hi ↦
        hk _ (Or.inl (scratchRet_ret (ProverAsm.Runtime.inRange_add hi)))).trans h2.ret
      back := ⟨d, dc, σ₃, b, fp, done, hb, hw, hc3, hr, fun q hq ↦ (hk q (Or.inl hq)).trans (hag q hq)⟩ }

end

end

#guard_axioms pSegs_one_run
#guard_axioms rtAt_flag
#guard_axioms rtFresh_flag
#guard_axioms sinkCallAt_off
#guard_axioms SinkAt0.start
#guard_axioms sinkAt2_rep
#guard_axioms sinkAt1_run
#guard_axioms cXs_ret
#guard_axioms claim_sinkAt2
#guard_axioms sinkAt1_seg
#guard_axioms sinkAt2_stable

end ProverAsm.Commit.X64.Keep
