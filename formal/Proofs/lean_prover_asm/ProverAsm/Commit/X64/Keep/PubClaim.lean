module

public import ProverAsm.Commit.X64.Keep.PubCut
public import ProverAsm.Commit.X64.Keep.PubFlag
public import ProverAsm.Commit.X64.Keep.PubStable
public import ProverAsm.Runtime.LibcWitness.Common
import ProverAsm.Heavy

/-!
# The claim's segment of a sink call: boundary `2`

Segment `1` of `pSegs` is the claim's step. This module gives boundary `2`, right after the claim's `xchgb` on a clear
flag, and the run from boundary `1` to it.

- `SinkAt2`: `absorb` is at its cut `cXs`. The facts speak of the memory now: with the block's flag set back to clear
  (`clearFlag`), the call's precondition holds of it (`SinkAt0`), and memory represents the model's state before the
  claim's step. The call's registers and stack are as the `xchgb` left them (`ClaimXs`). It does not say that the nodes
  and the counters are as at the entry: another claim can write them.
- `sinkAt2_rep`: the field `rep`. `sinkAt2_stable`: the field `stable`.
- `sinkAt1_run`: from boundary `1` to the `xchgb`, for a warm and for a cold call.
- `claim_sinkAt2`: the `xchgb` is one step into boundary `2`.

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
noncomputable abbrev claimStep [Host] (cx : Ctx)
    (P : Place) (a : BitVec 64) (c : Claim) (t : Nat) :
    DataMem × (Claim → MLoc) → DataMem × (Claim → MLoc) :=
  liftStep c (cstep cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
    P.Arena (fun _ ↦ a) c t)

/-- **The call's registers and stack right after its `xchgb` on a clear flag**: `absorb` was at its cut `cXs` with
memory `dc`, for the call entered with memory `d` and a builder `b` of the context's shape. CL holds the old flag `0`.
The call's stack is as in `dc`. Nothing is said of the other bytes of the memory now. -/
def ClaimXs [Host] (rt : Runtime) (Ss : Nat) (P : Place) (cx : Ctx)
    (ka w i : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ (d dc : DataMem) (σ₀ : RtState) (b : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool),
    (b.leaves = cx.lh ∧ b.cut = cx.sh.c ∧ b.numLeaves = 2 ^ cx.sh.h) ∧
    word d (reg m .rdi) = P.hdr ∧
    (∃ m1, Sink.Tail { m with dmem := d } m1 ∧ ∃ g, AtF ka m1 Absorb.fsz σ₀ Ss (Xa m1 b P.np P.up P.ups fp)
      Absorb.cXs (Absorb.PXs rt Ss σ₀ m1 (Xa m1 b P.np P.up P.ups fp) (Xn m1 b P.np P.up P.ups) b fp done
        (callRow cx P w i) (callRows cx P w i)) g ⟨{ st.data with dmem := dc }, st.pc⟩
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
structure SinkAt2 [Host] (rt : Runtime) (Ss : Nat)
    (P : Place) (cx : Ctx) (a : BitVec 64) (ka w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop where
  claimed : ∃ s₁, SinkAt0 rt Ss P cx a w c i
      { m with dmem := clearFlag P.hdr st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b) }
      ⟨{ m with dmem := clearFlag P.hdr st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b) },
        P.sink.entry⟩ s₁ ∧
    s = claimStep cx P a c (callRow cx P w i / 2 ^ cx.sh.b) s₁
  once : OnceDone P.hdr st.data.dmem
  rep : P.readPRep cx w st.data.dmem s
  kept : KeptOff (P.readJobP cx a).Fresh m.dmem st.data.dmem
  ret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m)
  back : ClaimXs rt Ss P cx ka w i m st

/-! ## The runtime and the flag's byte -/

section
variable [Host] {rt : Runtime} {σ : RtState} {d d' : DataMem} {b : BitVec 64 × Nat} {A : BitVec 64}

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

omit [Host] in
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
theorem readHeap_flag {P : Place} {base : BitVec 64} {uptr : Nat → BitVec 64}
    {N cut : Nat} {Arena Free : BitVec 64 → Prop} {d d' : DataMem} {t : Nat}
    (hL : Layout P.hdr base uptr N cut Arena Free)
    (ha : Arena (flagsPtr P.hdr d + BitVec.ofNat 64 t))
    (hs : SameOutside d d' (InRange (flagsPtr P.hdr d + BitVec.ofNat 64 t) 1)) :
    P.readHeap d' = P.readHeap d :=
  congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ P.regions.tail) (merkleHeap_flag hL ha hs)

section
variable [Host] {rt : Runtime} {S Ss : Nat} {P : Place} {lanes : Nat} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The call's block is at its first step** in the model's state of boundary `0`. -/
theorem SinkAt0.start {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss P cx a w c i m st s)
    (h : P.Ok)
    :
    ∃ d1 y, RepP cx P.hdr P.np P.uptr (2 ^ P.N) P.cut d1
        P.Arena P.Free (winTask cx P w) s y ∧
      AtStart (y.2 (callRow cx P w i / 2 ^ cx.sh.b)) := by
  obtain ⟨⟨-, d1, y, hRy, -⟩, -⟩ := id h0.rep
  obtain ⟨-, d2, z, hRz, hz, -⟩ := id h0.pre
  exact ⟨d1, y, hRy,
    (atStart_detP (d := s.1) (ls' := s.2) h.layout hRz hRy (lt_of_atStartP hRz hz)).mp hz⟩

/-- **The field `rep`** at boundary `2`. -/
theorem sinkAt2_rep {ka : Nat} (c : Claim) (i : Nat) (m : MachineData) (st : MachineState)
    (s : DataMem × (Claim → MLoc)) (h2 : SinkAt2 rt Ss P cx a ka w c i m st s) :
    P.readPRep cx w st.data.dmem s :=
  h2.rep

/-! ## The segment -/

/-- **From boundary `1` to the claim's `xchgb`**. A warm call runs from the closure's entry
(`claim_warm`), and a cold call from the return of its `Once::call` (`sinkCut_claim`). Both give the same facts, of
the memory of `st`: those of boundary `0`, the flags allocated, the configuration `x` that it represents, and
`absorb`'s precondition for it. -/
theorem sinkAt1_run {kc ka ki Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (h : P.Ok) (hRI : P.Image)
    (hcx : P.CtxOk cx lanes)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h1 : SinkAt1 rt Ss Sc P cx a ka ki w c i m st s)
    {σ₀ : RtState}
    (hsees : SinkSees rt Ss (P.readJobP cx a) P.readJ P.readHeap
      (callRows cx P w i) σ₀ m st.data.dmem) :
    SinkAt0 rt Ss P cx a w c i { m with dmem := st.data.dmem }
        ⟨{ m with dmem := st.data.dmem }, P.sink.entry⟩ s ∧
      OnceDone P.hdr st.data.dmem ∧
      KeptOff (P.readJobP cx a).Fresh m.dmem st.data.dmem ∧
      word st.data.dmem (rspOf m) = word m.dmem (rspOf m) ∧
      ∃ d0 x, RepP cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
          d0 P.Arena P.Free 0 (st.data.dmem, canonLs x.2) x ∧
        AtStart (x.2 (callRow cx P w i / 2 ^ cx.sh.b)) ∧
        (∀ m1, Sink.Tail { m with dmem := st.data.dmem } m1 → AbsorbPreW rt Ss lanes σ₀ x.1 P.np P.up P.ups
          (flagsOf P.hdr st.data.dmem) (flagsDone P.hdr st.data.dmem)
          (callRow cx P w i) (callRows cx P w i) m1) ∧
        Eventually (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe)
          (fun s' ↦
            (ClaimAt rt Ss σ₀ x.1 P.np P.up P.ups (flagsOf P.hdr st.data.dmem)
                (flagsDone P.hdr st.data.dmem) (callRow cx P w i) (callRows cx P w i) ka
                { m with dmem := st.data.dmem } s' ∧
              ClaimRep cx P w s (callRow cx P w i / 2 ^ cx.sh.b) s')) st := by
  rcases h1 with ⟨h0, ho⟩ | hs
  · -- a warm call, at the closure's entry
    obtain ⟨σ, hpre0⟩ := h0.here.callPre h hfa
    have hpre1 := sinkCallPre_sees hpre0 (sinkSees_data (m' := { m with dmem := st.data.dmem }) rfl hsees)
    have hpre := sinkCallPre_sub (readHeap_sub) hpre1
    have hI := claimImage_of_readP hRI hpre (live_of_sees hsees)
    obtain ⟨d0, x, hR, hst, hA⟩ := apreW_of_sinkCallP h hcx hpre hI
    have hrdi : reg m .rdi = P.env := hpre.2.1
    have hword : word st.data.dmem (reg m .rdi) = P.hdr := by rw [hrdi]; exact hI.env
    obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, hsJ, -⟩ := id hpre
    obtain ⟨hxs, -⟩ := id h0.pre
    have hdm : Mapped st.data.dmem (reg m .rdi) 8 := by rw [hrdi]; exact hI.envm
    have hdnw : NoWrap (reg m .rdi) 8 := by rw [hrdi]; exact h.envWrap
    have hwarm : OnceDone (word st.data.dmem (reg m .rdi)) st.data.dmem := by rw [hword]; exact ho
    have hrun : Eventually (step1Acc (prefixRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe)
        (fun s' ↦ ClaimAt rt Ss σ₀ x.1 P.np P.up P.ups (flagsOf P.hdr st.data.dmem)
          (flagsDone P.hdr st.data.dmem) (callRow cx P w i) (callRows cx P w i) ka
          { m with dmem := st.data.dmem } s') ⟨{ m with dmem := st.data.dmem }, P.sink.entry⟩ :=
      (claim_warm (m := { m with dmem := st.data.dmem }) hpc (hpc.label (j := 0) rfl) hpa hrt.1 hdm hdnw hA hSs
        hwarm).monoR fun _ hs' ↦ hs'.resolve_left fun hs' ↦ hs'.2 (whole_of_sinkAt0 h hcx h0.here hR)
    have hrun' : Eventually (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe) _
        ⟨{ m with dmem := st.data.dmem }, P.sink.entry⟩ :=
      (eventually_accFrame hrun).of_imp fun _ _ h' ↦
        Kraken.Effects.AllAcc.mono (fun q hq ↦ Or.inr (Or.inl hq)) (fun _ hq ↦ hq) h'
    have he : st = ⟨{ m with dmem := st.data.dmem }, P.sink.entry⟩ := by
      have e : ∀ d p, st.data = d → st.pc = p → st = ⟨d, p⟩ := fun d p h1 h2 ↦ by subst h1 h2; rfl
      exact e _ _ h0.data h0.pc
    refine ⟨h0.here, ho, h0.kept, word_same fun _ hi ↦
      h0.stack _ (Or.inl (scratchRet_ret (ProverAsm.Runtime.inRange_add hi))), d0, x, hR, hst, hA,
      (congrArg (Eventually _ _) he).mpr (hrun'.monoR fun s' ⟨hs', hk⟩ ↦ ⟨hs', ?_⟩)⟩
    exact claimAt_repP (m := { m with dmem := st.data.dmem }) h hcx hpa hword hxs hsJ hR h0.rep hk hs'
  · obtain ⟨d0, x, hR, hst, -, hA, hrun⟩ := sinkCut_claim hpa hpi h hRI hcx hfa hSs hs hsees
    exact ⟨hs.entry, hs.once, hs.kept, hs.ret, d0, x, hR, hst, hA,
      hrun.monoR fun _ hs' ↦ ⟨hs'.1, hs'.2.1⟩⟩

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
    (h : P.Ok) (hRI : P.Image)
    (hcx : P.CtxOk cx lanes)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {D : DataMem} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss P cx a w c i { m with dmem := D }
      ⟨{ m with dmem := D }, P.sink.entry⟩ s)
    (hkept : KeptOff (P.readJobP cx a).Fresh m.dmem D)
    (hret : word D (rspOf m) = word m.dmem (rspOf m)) {σ₀ : RtState}
    (hsees : SinkSees rt Ss (P.readJobP cx a) P.readJ P.readHeap
      (callRows cx P w i) σ₀ m D) {d0 : DataMem} {x : MerkleConf}
    (hR : RepP cx P.hdr P.np P.uptr (2 ^ P.N) P.cut d0
      P.Arena P.Free 0 (D, canonLs x.2) x)
    (hst : AtStart (x.2 (callRow cx P w i / 2 ^ cx.sh.b)))
    (hA : ∀ m1, Sink.Tail { m with dmem := D } m1 → AbsorbPreW rt Ss lanes σ₀ x.1 P.np P.up P.ups
      (flagsOf P.hdr D) (flagsDone P.hdr D) (callRow cx P w i)
      (callRows cx P w i) m1) {sx : MachineState}
    (hx : ClaimAt rt Ss σ₀ x.1 P.np P.up P.ups (flagsOf P.hdr D) (flagsDone P.hdr D)
      (callRow cx P w i) (callRows cx P w i) ka { m with dmem := D } sx)
    (hrep : ClaimRep cx P w s (callRow cx P w i / 2 ^ cx.sh.b) sx)
    (hso : SameOutside D sx.data.dmem (scratchRet m Ss)) :
    _root_.step1 Host.exe sx (SinkAt2 rt Ss P cx a ka w c i m ·
      (claimStep cx P a c (callRow cx P w i / 2 ^ cx.sh.b) s)) := by
  -- the call's precondition in the memory `D`, from the runtime state `σ₀`
  obtain ⟨σ, hpre0⟩ := h0.callPre h hfa
  have hpre1 := sinkCallPre_sees hpre0 (sinkSees_data (m' := { m with dmem := D }) rfl hsees)
  have hpre := sinkCallPre_sub (readHeap_sub) hpre1
  have hI := claimImage_of_readP hRI hpre (live_of_sees hsees)
  have hword : word D (reg m .rdi) = P.hdr := by
    rw [show reg m .rdi = P.env from hpre.2.1]; exact hI.env
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, -, -, -, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, -, hHS⟩ :=
    id hpre1
  have hc0 : SinkCallAt rt Ss P.sink P.readJ P.readHeap σ₀
      (callRow cx P w i) (callRows cx P w i) { m with dmem := D } :=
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
  have hmy : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx P w i).length) q ∨
      P.readJ q → ¬ σ₀.own q ∧ (D.get? q).isSome := fun q hq ↦ by
    refine ⟨hsees.2.2.2 q (hq.imp_right fun hq ↦ hq.imp_right Or.inl), ?_⟩
    rcases hq with hq | hq | hq
    · exact mapped_of_scratchRet hrt.1 hq
    · exact rows_mapped hks hq
    · exact (readHeap_composes h hfa).mapped _ _ hInv hq
  have hno : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx P w i).length) q ∨
      P.readJ q → ¬ σ2.own q := fun q hq ho ↦ by
    obtain ⟨h1, h2⟩ := hmy q hq
    rcases hown2 q ho with h3 | h3
    · exact h1 h3
    · rw [Option.isNone_iff_eq_none.mp h3] at h2; cases h2
  -- the header is off the stack, so the heap is the same
  have hHx : P.readHeap sx.data.dmem = P.readHeap D :=
    congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ P.regions.tail)
      (merkleHeap_hdr D sx.data.dmem fun q hq ↦ hso q fun hq' ↦ hsJ q hq' (readJ_hdr hq))
  have hHb : ∀ b ∈ P.readHeap sx.data.dmem, b ∈ P.readHeap D := fun b hb ↦ by
    rwa [hHx] at hb
  have hc2 := sinkCallAt_change (M' := sx.data.dmem) hc0
    (fun q hq ↦ hkr q (hmy q (Or.inl hq)).1 (hmy q (Or.inl hq)).2)
    (fun q hq ↦ hso q (ProverAsm.Runtime.Fragment.not_scratchRet_of_offStack (m := { m with dmem := D }) hrt.1 hoff
      hq))
    ⟨hσ.1, hσ.2.1, hσ.2.2.1⟩ (fun b hb ↦ hkl.1 b (hsees.2.1 b (hHb b hb))) hno fun b hb ↦ Or.inl (hHb b hb)
  have hfr : RtFresh (P.readJobP cx a) σ2 sx.data.dmem := by
    have hD : ∀ q, σ₀.own q ∨ (D.get? q).isNone → (P.readJobP cx a).Fresh q :=
      fun q hq ↦ hsees.2.2.1 q (hq.imp_right Or.inl)
    intro q hq
    rcases hq with ho | hu | ⟨j, hj, -⟩
    · exact hD q (hown2 q ho)
    · have h1 := hX.kept.isNoneRt hu
      rw [hd1] at h1
      exact hD q h1
    · exact absurd hj (Nat.not_lt_zero j)
  have h0x : SinkAt0 rt Ss P cx a w c i { m with dmem := sx.data.dmem }
      ⟨{ m with dmem := sx.data.dmem }, P.sink.entry⟩ s :=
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
  have hL := h.layout
  obtain ⟨d1, y, hRy, hy⟩ := h0.start h
  have hAx := (samePRep_flags hL hrep.1 hrep.2.1).1.2 _ hrep.2.2.1
  have hclear := hrep.2.2.2.2 _ _ y hRy hy
  obtain ⟨hxs, -⟩ := id h0.pre
  obtain ⟨hr0, hlen⟩ := rowBlock_readP h hcx hR hxs
  have hswap := claim_swap_at hpa hA hSs hword (fun _ hsh hbl ↦ blockLog_of hsh hbl hr0 hlen)
    (done_of_startP h hR hst) hx
  have hlo := h0.lo
  have hhi := h0.hi
  have hown : callRow cx P w i / 2 ^ cx.sh.b ∈ Ctx.claimBlocks (winTask cx P w) c :=
    List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨hlo, by omega⟩, (callRow_task h hcx w i).symm⟩
  refine step1_mono (Kraken.Effects.AllAcc.all hswap) fun s2 hs2 ↦ ?_
  obtain ⟨hxs2, hrcx2, hone, hk, -⟩ := hs2
  have hclr : clearFlag P.hdr s2.data.dmem (callRow cx P w i / 2 ^ cx.sh.b) = sx.data.dmem :=
    clearFlag_undo hL hAx hk hclear
  refine
    { claimed := ⟨s, by rw [hclr]; exact h0x, rfl⟩
      once := (flag_words hL hAx hk).1.mpr hrep.2.1
      rep := claim_swap_rep h hfa hrep hRy hy hown h0.claim.2.1 hone hk
      kept := fun q hq hm ↦ ?_
      ret := ?_
      back := ⟨D, s2.data.dmem, σ₀, x.1, _, _, repP_shape hR, hword, hxs2, hrcx2, fun _ _ ↦ rfl⟩ }
  · have h1 := hkr q (fun ho ↦ hq (hsees.2.2.1 q (Or.inl ho))) (hkept q hq hm)
    by_cases hq' : InRange (flagsPtr P.hdr sx.data.dmem +
        BitVec.ofNat 64 (callRow cx P w i / 2 ^ cx.sh.b)) 1 q
    · exact Option.isSome_iff_exists.mpr ⟨1, by rw [eq_of_sub_lt_one hq']; exact hone⟩
    · rw [hk q hq']; exact h1
  · obtain ⟨m2, ht2, g2, hX2⟩ := id hxs2
    obtain ⟨e1, e2⟩ := cXs_ret hX2
    have e3 : rspOf m2 = rspOf m := (Sink.rspOf_tail ht2).trans rfl
    have e4 : m2.dmem = D := ht2.1
    rw [e3] at e1
    rw [e3, e4] at e2
    exact (e1.trans e2).trans hret

/-! ## Another claim's step -/

/-- **The field `stable` of `SinkCodeSteps`** at boundary `2`. Another claim makes steps of the model, and the call
goes on in the memory `M'` there.

- The two claims' steps commute (`claim_other`). So the model's new state is the claim's step from a state `s₁'`, which
  the other claim's step gives from `s₁`.
- `M'` with the block's flag cleared represents `s₁'` (`samePRep_unswap`). It differs from `M'` in one byte of a live
  block, so the runtime's clauses pass between the two memories (`rtAt_flag`).
- So `claimed` is `sinkAt0_stable`, for the memories with the flag cleared.
- `once`, `rep`, `kept`, `ret`, `back`: as at boundary `1`. The call's registers and stack are as before. -/
theorem sinkAt2_stable (h : P.Ok)
    (hcx : P.CtxOk cx lanes)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i)) :
    ∀ {ka : Nat} (c : Claim) (i : Nat) (_ : RtState) (m : MachineData) (st : MachineState)
      (s s' : DataMem × (Claim → MLoc)) (M' : DataMem),
    SinkAt2 rt Ss P cx a ka w c i m st s →
    OtherSteps P.T (2 ^ (cx.sh.h - cx.sh.b - P.b))
      (pSteps cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
        P.Arena (fun _ ↦ a) (winTask cx P w)) c s s' →
    P.readPRep cx w M' s' →
    KeptOff (P.readJobP cx a).Fresh st.data.dmem M' →
    (∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx P w i).length) q →
      M'.get? q = st.data.dmem.get? q) →
    (∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ P.readHeap st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ P.readHeap M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx P w i).length) q ∨
          JobByte P.readJ P.readHeap st.data.dmem q)) ∧
        RtFresh (P.readJobP cx a) σ₁ M' ∧
        ∀ b ∈ P.readHeap M', b ∈ P.readHeap st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx P w i).length) q)) →
    SinkAt2 rt Ss P cx a ka w c i m ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  intro ka c i σ m st s s' M' h2 hstep hM hkept hk hrt
  have hL := h.layout
  have hoM' := sinkOnce_stable h h2.rep h2.once hstep hM
  obtain ⟨s₁, h0, rfl⟩ := h2.claimed
  obtain ⟨d1, y, hRy, hy⟩ := h0.start h
  obtain ⟨hQ, -⟩ := id h0.rep
  have ht := lt_of_atStartP hRy hy
  -- the block's flag in the two memories
  have hgD := samePRep_flags hL h2.rep h2.once
  have hgM := samePRep_flags hL hM hoM'
  have hmD := samePRep_mapped hL h2.rep h2.once ht
  have hAD := hgD.1.2 (callRow cx P w i / 2 ^ cx.sh.b) (by rw [hgD.2]; exact ht)
  have hAM := hgM.1.2 (callRow cx P w i / 2 ^ cx.sh.b) (by rw [hgM.2]; exact ht)
  have hsD := clearFlag_out (p := P.hdr) st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b)
  have hsM := clearFlag_out (p := P.hdr) M' (callRow cx P w i / 2 ^ cx.sh.b)
  have hmM : ((clearFlag P.hdr M' (callRow cx P w i / 2 ^ cx.sh.b)).get?
      (flagsPtr P.hdr M' + BitVec.ofNat 64 (callRow cx P w i / 2 ^ cx.sh.b))).isSome := by
    rw [clearFlag_get]; simp
  have hHD : P.readHeap (clearFlag P.hdr st.data.dmem
      (callRow cx P w i / 2 ^ cx.sh.b)) = P.readHeap st.data.dmem := readHeap_flag hL hAD hsD
  have hHM : P.readHeap (clearFlag P.hdr M' (callRow cx P w i / 2 ^ cx.sh.b)) =
      P.readHeap M' := readHeap_flag hL hAM hsM
  have hbD := readHeap_sub _ _ (mem_merkleHeap h2.once)
  have hbM := readHeap_sub _ _ (mem_merkleHeap hoM')
  have hiD : InRange (flagsPtr P.hdr st.data.dmem) (flagsLen P.hdr st.data.dmem)
      (flagsPtr P.hdr st.data.dmem + BitVec.ofNat 64 (callRow cx P w i / 2 ^ cx.sh.b)) :=
    ProverAsm.Runtime.inRange_add (by rw [hgD.2]; exact ht)
  have hiM : InRange (flagsPtr P.hdr M') (flagsLen P.hdr M')
      (flagsPtr P.hdr M' + BitVec.ofNat 64 (callRow cx P w i / 2 ^ cx.sh.b)) :=
    ProverAsm.Runtime.inRange_add (by rw [hgM.2]; exact ht)
  -- the flag cleared in the first memory and set back is a change of the same byte
  have hback : ∀ σ₀, RtAt rt σ₀ (clearFlag P.hdr st.data.dmem
      (callRow cx P w i / 2 ^ cx.sh.b)) → (∀ b ∈ P.readHeap st.data.dmem, b ∈ σ₀.live) →
      RtAt rt σ₀ st.data.dmem :=
    fun σ₀ hR0 hl0 ↦ rtAt_flag hR0 (hl0 _ hbD) hiD (fun q hq ↦ (hsD q hq).symm) hmD
  -- each flag is off the call's stack and its rows
  obtain ⟨σ₂, hc, -⟩ := id h0.call
  have hoffD : ∀ b ∈ P.readHeap st.data.dmem, ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
      InRange (reg m .rdx) (8 * (callRows cx P w i).length) q) := fun b hb q hq ↦ by
    rw [← hHD] at hb
    exact sinkCallAt_off (m := { m with dmem := (clearFlag P.hdr st.data.dmem
      (callRow cx P w i / 2 ^ cx.sh.b)) }) (H := P.readHeap) hc hb hq
  have hoffM : ¬ (scratchRet m Ss (flagsPtr P.hdr M' +
        BitVec.ofNat 64 (callRow cx P w i / 2 ^ cx.sh.b)) ∨
      InRange (reg m .rdx) (8 * (callRows cx P w i).length) (flagsPtr P.hdr M' +
        BitVec.ofNat 64 (callRow cx P w i / 2 ^ cx.sh.b))) := by
    obtain ⟨⟨-, hinv, hla, -, hgs, -⟩, -, -, -, -, -, -, -, -, hHl, -⟩ := id hc
    have hHl' : ∀ b ∈ P.readHeap (clearFlag P.hdr st.data.dmem
        (callRow cx P w i / 2 ^ cx.sh.b)), b ∈ σ₂.live := hHl
    rw [hHD] at hHl'
    obtain ⟨σ₁, -, -, -, -, hb1⟩ := hrt σ₂ (hback σ₂ ⟨hinv, hla, hgs⟩ hHl') hHl'
    exact (hb1 _ hbM).elim (fun hb ↦ hoffD _ hb _ hiM) fun hn ↦ hn _ hiM
  -- the other claim's steps, from the state before the claim's
  have key : ∃ s₁', OtherSteps P.T (2 ^ (cx.sh.h - cx.sh.b - P.b))
        (pSteps cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
          P.Arena (fun _ ↦ a) (winTask cx P w)) c s₁ s₁' ∧
      s' = claimStep cx P a c (callRow cx P w i / 2 ^ cx.sh.b) s₁' ∧
      MQP cx P.hdr P.np P.up P.uptr (2 ^ P.N) P.cut
        P.lh P.readTabs P.Arena P.Free (winTask cx P w)
        (2 ^ (cx.sh.h - cx.sh.b - P.b)) s₁' ∧
      OnceDone P.hdr s₁'.1 ∧
      ∃ d2 x, RepP cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
          d2 P.Arena P.Free (winTask cx P w) s₁' x ∧
        AtStart (x.2 (callRow cx P w i / 2 ^ cx.sh.b)) := by
    have ho1 : OnceDone P.hdr s₁.1 := (samePRep_once (J := P.readJ) readJ_header h0.rep).mp
      ((flag_words hL hAD hsD).1.mpr h2.once)
    have hlo := h0.lo
    have hhi := h0.hi
    rcases hstep with rfl | ⟨c', l, hc', hcc, hl, rfl⟩
    · exact ⟨s₁, Or.inl rfl, rfl, hQ, ho1, d1, y, hRy, hy⟩
    · have hap := hcc.2
      obtain ⟨e1, e2, e3, e4⟩ := claim_others hL (free_of_inv hQ.1) hfa (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _)
        hc'.2.1 (fun e ↦ hcc.1 (congrArg Claim.worker e)) (callRow_task h hcx w i) (by omega) l s₁ hl hQ ho1
        ⟨d1, y, hRy, hy⟩
      exact ⟨_, Or.inr ⟨c', l, hc', hcc, hl, rfl⟩, e4, e1, e2, e3⟩
  obtain ⟨s₁', hstep1, rfl, hQ', ho', d2, x, hRx, hxs⟩ := key
  have hrep1 : P.readPRep cx w (clearFlag P.hdr M'
      (callRow cx P w i / 2 ^ cx.sh.b)) s₁' := samePRep_unswap hL hQ' ho' hRx hxs hM
  -- the premises of `stable` for the memories with the flag cleared
  have hkept1 : KeptOff (P.readJobP cx a).Fresh
      (clearFlag P.hdr st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b))
      (clearFlag P.hdr M' (callRow cx P w i / 2 ^ cx.sh.b)) := fun q hq hm ↦ by
    rw [hsD q fun h' ↦ hq (by rw [eq_of_sub_lt_one h']; exact hAD)] at hm
    rw [hsM q fun h' ↦ hq (by rw [eq_of_sub_lt_one h']; exact hAM)]
    exact hkept q hq hm
  have hk1 : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx P w i).length) q →
      (clearFlag P.hdr M' (callRow cx P w i / 2 ^ cx.sh.b)).get? q =
        (clearFlag P.hdr st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b)).get? q := fun q hq ↦ by
    rw [hsM q fun h' ↦ hoffM (by rw [← eq_of_sub_lt_one h']; exact hq),
      hsD q fun h' ↦ hoffD _ hbD _ hiD (by rw [← eq_of_sub_lt_one h']; exact hq)]
    exact hk q hq
  have hJ : JobByte P.readJ P.readHeap
      (clearFlag P.hdr st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b)) =
        JobByte P.readJ P.readHeap st.data.dmem := by
    funext q
    unfold JobByte
    rw [hHD]
  have hrt1 : ∀ σ₀, RtAt rt σ₀ (clearFlag P.hdr st.data.dmem
        (callRow cx P w i / 2 ^ cx.sh.b)) →
      (∀ b ∈ P.readHeap (clearFlag P.hdr st.data.dmem
        (callRow cx P w i / 2 ^ cx.sh.b)), b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ (clearFlag P.hdr M' (callRow cx P w i / 2 ^ cx.sh.b)) ∧
        (∀ b ∈ P.readHeap (clearFlag P.hdr M'
          (callRow cx P w i / 2 ^ cx.sh.b)), b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx P w i).length) q ∨
          JobByte P.readJ P.readHeap (clearFlag P.hdr st.data.dmem
            (callRow cx P w i / 2 ^ cx.sh.b)) q)) ∧
        RtFresh (P.readJobP cx a) σ₁
          (clearFlag P.hdr M' (callRow cx P w i / 2 ^ cx.sh.b)) ∧
        ∀ b ∈ P.readHeap (clearFlag P.hdr M' (callRow cx P w i / 2 ^ cx.sh.b)),
          b ∈ P.readHeap (clearFlag P.hdr st.data.dmem
            (callRow cx P w i / 2 ^ cx.sh.b)) ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx P w i).length) q) := by
    intro σ₀ hR0 hl0
    rw [hHD] at hl0
    obtain ⟨σ₁, b1, b2, b3, b4, b5⟩ := hrt σ₀ (hback σ₀ hR0 hl0) hl0
    rw [hHD, hHM, hJ]
    exact ⟨σ₁, rtAt_flag b1 (b2 _ hbM) hiM hsM hmM, b2, b3, rtFresh_flag b4 hsM hmM, b5⟩
  have hst0 := sinkAt0_stable h hcx hfa c i σ _ _ s₁ s₁' _ h0 hstep1 hrep1 hkept1 hk1 hrt1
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
#guard_axioms sinkAt2_stable

end ProverAsm.Commit.X64.Keep
