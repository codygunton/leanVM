module

public import ProverAsm.Commit.X64.Absorb.OnceIn
public import ProverAsm.Commit.X64.Keep.SegPrefix

/-!
# A sink call's run up to the claim of its block, its accesses confined

From the closure's entry through `c8` (`claim_prefix`) and the flags' `OnceLock`, complete or initialized by this call
(`Absorb.c8_stepIn`), to `absorb`'s cut `c13` or `cO`, or a stop: every step in `SegStepIn`. The block's `xchgb` is not
run.

- `sinkCallPre_sees`: the call's precondition holds at any runtime state `σ₀` that the pool's machine can be in
  (`SinkSees`, the premise of `SinkCodeSteps.seg`), so the calls of the C library can start from it (`rt.at σ₀`).
- `callRd`, `callWr`: what the call reads and writes up to there.
- `claim_first`: the run from `absorb`'s precondition; `claim_first_read`: for a call with the read bytes in its job
  (`readJob`, `readJ`), in `rt.at σ₀`.
- `callWr_in`, `callRd_in`: for that call a write is of the job's bytes, the stack, or a byte of the job's `Fresh` that
  is in no block of its heap in the machine's memory; a read is of these or of two GOT slots. `callWr_off_rows`: no
  write is of a row.

`SinkSees` does not say that the builder's blocks are live in `σ₀`: `hlive` stays a premise, at `σ₀`, with `ReadImage`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The runtime state of a segment -/

/-- **A call's precondition at the runtime state `σ₀` of the pool's machine** (`SinkSees`), from the one at any state.
-/
theorem sinkCallPre_sees [Host] {rt : Runtime} {S : Nat} {Sk : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {σ σ₀ : RtState} {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt S Sk j J H σ k first xs m) (hs : SinkSees rt S j J H xs σ₀ m m.dmem) :
    Sink.SinkCallPre rt S Sk j J H σ₀ k first xs m := by
  obtain ⟨⟨hst, -, -, -, -, hgo⟩, hrdi, hrsi, hrcx, hks, hInv, hP, hD, hF, hdf, hal, hsJ, hJo, -, hoff, -, hrgot, hrJ,
    hrH, -, hHS⟩ := hpre
  obtain ⟨⟨hinv, hla, hgs⟩, hHl, hfr, hown⟩ := hs
  exact ⟨⟨hst, hinv, hla, fun p hp => hown p (.inl hp), hgs, hgo⟩, hrdi, hrsi, hrcx, hks, hInv, hP, hD, hF, hdf, hal,
    hsJ, fun p hj => ⟨hown p (.inr (.inr (.inl hj))), (hJo p hj).2⟩, hHl, hoff,
    fun i hi => hown _ (.inr (.inl (Runtime.inRange_add hi))), hrgot, hrJ, hrH, hfr, hHS⟩

/-! ## The run -/

/-- **What a sink call, entered at `m` with `S` bytes of stack and the runtime at `σ`, writes up to the claim**: its
stack, the `OnceLock` of the builder that its environment names, the runtime's memory and what is not data memory. -/
def callWr (σ : RtState) (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m S q ∨ InRange (off (word m.dmem (reg m .rdi)) 288) 24 q ∨ σ.own q ∨ Unm m q

/-- **What it reads**: what it writes, `prefixRd`, the closure's `call_mut` slot and `calloc`'s GOT slot. -/
def callRd [Kraken.Labels] (σ : RtState) (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  callWr σ S m q ∨ prefixRd S m q ∨ InRange claimOnceSlot.1 8 q ∨ InRange (gotAddr "calloc") 8 q

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}

/-- **The run to the claim, confined**: from the closure's entry `m`, each step within `Rd` and `Wr`, which hold
`callRd` and `callWr`, the machine reaches a stop, or `absorb`'s cut `cO` (this call initialized the flags) or `c13`
(they were there). The runtime's calls start from `σ0`, which `rt` allows. -/
theorem claim_first {Rd Wr : BitVec 64 → Prop} {kc ka ki kf lanes Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf) {m : MachineData}
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hb : rt.budget ≤ Sc) (hσ : rt.pre σ0) (hS : OnceInit.initStack Sc + Absorb.fsz ≤ S)
    (hRd : ∀ q, callRd σ0 S m q → Rd q) (hWr : ∀ q, callWr σ0 S m q → Wr q) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun s ↦ AtStop s ∨ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
      AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cO
          (PO rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s (rtRel σ0.own) ∨
        AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.c13
          (PO rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s (rtRel σ0.own))
      ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  have hS' : Absorb.fsz ≤ S := Nat.le_trans (Nat.le_add_left _ _) hS
  refine (claim_prefix hpc hkc hpa hst hdm hdnw hpre hS' (fun q hq ↦ hRd q (.inr (.inl hq)))
    fun q hq ↦ hWr q (.inl hq)).bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨m1, ht, g, hA⟩
  · exact .done _ (.inl hs)
  -- the sets of `absorb`'s entry `m1` are the call's
  have hsr : ∀ q, scratchRet m1 S q → scratchRet m S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [Sink.rspOf_tail ht] at hq
  have hW : ∀ q, Absorb.firstWr σ0 S m1 q → callWr σ0 S m q := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact .inl (hsr q hq)
    · rw [ht.2.2.1] at hq; exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · unfold Unm at hq; rw [ht.1] at hq; exact .inr (.inr (.inr hq))
  have hR : ∀ q, Absorb.firstRd σ0 S m1 q → callRd σ0 S m q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inl (hW q hq)
    · refine .inr (.inl ?_)
      rcases hq with hq | hq | hq
      · exact .inl (hsr q hq)
      · rw [ht.2.2.1] at hq; exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq))
    · exact .inr (.inr hq)
  exact (Absorb.c8_stepIn hpa (hpre m1 ht) hS' hpi hpf hb hσ hS (fun q hq ↦ hRd q (hR q hq))
    (fun q hq ↦ hWr q (hW q hq)) hA).monoR fun _ h ↦ h.imp_right fun h ↦ ⟨m1, ht, h⟩

variable {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat}
  {pin : JPins}

/-- **The run to the claim for a call of the sink with the read bytes in its job**, the calls of the C library from a
state `σ₀` of the pool's machine (`hsees`), in any sets that hold `callRd` and `callWr` at `σ₀`. `hlive` says that the
builder's blocks are live in `σ₀`, which `SinkSees` does not. -/
theorem claim_first_read {Rd Wr : BitVec 64 → Prop} {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0)
    {σp : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp d)
    {cx : Ctx} (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} {Ss : Nat} (hb : rt.budget ≤ Sc)
    (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {σ σ₀ : RtState} {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hsees : SinkSees rt Ss (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) xs σ₀ m m.dmem)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ₀.live)
    (hRd : ∀ q, callRd σ₀ Ss m q → Rd q) (hWr : ∀ q, callWr σ₀ Ss m q → Wr q) :
    ∃ d0 x, Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧
      let fp := flagsOf (frameAt m0 1344) m.dmem
      let done := flagsDone (frameAt m0 1344) m.dmem
      Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr) (fun s ↦ AtStop s ∨ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
        AtF ka m1 Absorb.fsz σ₀ Ss (Xa m1 x.1 pin.np pin.up pin.ups fp) Absorb.cO
            (PO rt Ss σ₀ m1 (Xa m1 x.1 pin.np pin.up pin.ups fp) (Xn m1 x.1 pin.np pin.up pin.ups) x.1 fp done first xs)
            g s (rtRel σ₀.own) ∨
          AtF ka m1 Absorb.fsz σ₀ Ss (Xa m1 x.1 pin.np pin.up pin.ups fp) Absorb.c13
            (PO rt Ss σ₀ m1 (Xa m1 x.1 pin.np pin.up pin.ups fp) (Xn m1 x.1 pin.np pin.up pin.ups) x.1 fp done first xs)
            g s (rtRel σ₀.own))
        ⟨m, (keepSink m0).entry⟩ := by
  have hpre := sinkCallPre_sees hpre hsees
  have hI := claimImage_of_read h hR hpre hlive
  obtain ⟨d0, x, hRep, hst, hA⟩ := apreW_of_sinkCall h hS hps hcx (sinkCallPre_keep hpre) hI
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  exact ⟨d0, x, hRep, hst, claim_first (rt := rt.at σ₀) hpc (hpc.label (j := 0) rfl) hpa hpi hpf hpre.1.1
    (by rw [hrdi]; exact hI.envm) (by rw [hrdi]; exact noWrap_slot h (by decide) (by decide)) hA hb rfl hSs hRd hWr⟩

/-! ## The sets -/

section
variable {cx : Ctx} {a : BitVec 64} {Ss : Nat} {σ : RtState} {k first : Nat} {xs : List K} {m : MachineData}

/-- **The writes are of the job's bytes, the call's stack, or `Fresh` memory in no block of the job's heap**, in the
machine's memory: the form of `SinkCodeSteps.wrIn`. -/
theorem callWr_in (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hR : ReadImage m0)
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ.live) {q : BitVec 64} (hq : callWr σ Ss m q) :
    readJ m0 lanes pin q ∨ scratchRet m Ss q ∨ ((readJob cx σ0 T sc lanes m0 msg pin a).Fresh q ∧
      ¬ HeapAt (merkleHeap (frameAt m0 1344)) m.dmem q) := by
  have henv := (claimImage_of_read h hR hpre hlive).env
  obtain ⟨⟨-, -, hla, -⟩, hrdi, -, -, -, -, -, -, -, -, -, -, -, hHl, -, -, -, -, -, hfr, -⟩ := hpre
  have hrdi : reg m .rdi = frameAt m0 296 := hrdi
  rcases hq with hq | hq | hq | hq
  · exact .inr (.inl hq)
  · rw [hrdi, henv] at hq
    refine .inl (readJ_of_keepJ (merkleJ_hdr ⟨288 + (q - off (frameAt m0 1344) 288).toNat, ?_, ?_⟩))
    · have hq : (q - off (frameAt m0 1344) 288).toNat < 24 := hq
      unfold mbBytes; omega
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact eq_add_of_inRange hq
  · refine .inr (.inr ⟨hfr q (.inl hq), fun ⟨b, hb, hin⟩ ↦ ?_⟩)
    refine hla.1 b (hHl b hb) _ hin ?_
    rwa [← eq_add_of_inRange hin]
  · refine .inr (.inr ⟨hfr q (.inr (.inl hq)), fun ⟨b, hb, hin⟩ ↦ ?_⟩)
    have hmap := (hla.2.2 b (hHl b hb)).1 _ hin
    rw [← eq_add_of_inRange hin] at hmap
    unfold Unm at hq
    rw [Option.isNone_iff_eq_none.mp hq] at hmap
    cases hmap

/-- **The reads are of the same bytes or of the GOT slots of `memcpy` and `calloc`.** -/
theorem callRd_in (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hR : ReadImage m0)
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ.live) {q : BitVec 64} (hq : callRd σ Ss m q) :
    (readJ m0 lanes pin q ∨ scratchRet m Ss q ∨ ((readJob cx σ0 T sc lanes m0 msg pin a).Fresh q ∧
      ¬ HeapAt (merkleHeap (frameAt m0 1344)) m.dmem q)) ∨
      InRange (gotAddr "memcpy") 8 q ∨ InRange (gotAddr "calloc") 8 q := by
  rcases hq with hq | hq | hq | hq
  · exact .inl (callWr_in h hR hpre hlive hq)
  · rcases prefixRd_in h hR hpre hlive hq with hq | hq | hq
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inl hq)
    · exact .inr (.inl hq)
  · exact .inl (.inl (readJ_of_read (mem_readAddrs (r := claimOnceSlot)
      (List.mem_append_right _ List.mem_cons_self) hq)))
  · exact .inr (.inr hq)

/-- **No write is of a row.** -/
theorem callWr_off_rows (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hR : ReadImage m0)
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ.live) {q : BitVec 64} (hq : callWr σ Ss m q) :
    ¬ InRange (reg m .rdx) (8 * xs.length) q := fun hr ↦ by
  rcases callWr_in h hR hpre hlive hq with hj | hs | -
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrJ, -⟩ := hpre
    refine hrJ _ hr ?_
    unfold off
    rwa [← eq_add_of_inRange hr]
  · exact (prefixWr_off hpre hs).2 hr
  · obtain ⟨hrt, -, -, -, hks, -, -, -, -, -, -, -, -, -, hoff, hrown, -, hrJ, -⟩ := id hpre
    rcases hq with hq | hq | hq | hq
    · exact Absorb.off_not_scratch hrt hoff hr hq
    · refine prefix_off_rows h hR hpre hlive (.inr (.inr (.inl ?_))) hr
      have hq : (q - off (word m.dmem (reg m .rdi)) 288).toNat < 24 := hq
      have e := eq_add_of_inRange (a := off (word m.dmem (reg m .rdi)) 288) (n := 24) hq
      unfold off at e hq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
      rw [e]
      exact Runtime.inRange_add (by omega)
    · refine hrown _ hr ?_
      unfold off
      rwa [← eq_add_of_inRange hr]
    · have hlen : (xs.flatMap K.toBytes).length = 8 * xs.length := by
        clear hks hrown hrJ hoff hpre hr
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
          simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
          omega
      have hv := hks.2 (q - reg m .rdx).toNat (by rw [hlen]; exact hr)
      rw [← eq_add_of_inRange hr] at hv
      unfold Unm at hq
      rw [hv] at hq
      cases hq

end

end

end

#guard_axioms sinkCallPre_sees
#guard_axioms claim_first
#guard_axioms claim_first_read
#guard_axioms callWr_in
#guard_axioms callRd_in
#guard_axioms callWr_off_rows

end ProverAsm.Commit.X64.Keep
