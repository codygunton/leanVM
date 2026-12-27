module

public import ProverAsm.Commit.X64.Absorb.A4
public import ProverAsm.Commit.X64.Keep.ClaimRead
public import Elf.X64.Sym.WalkIn

/-!
# A sink call's run up to `absorb`'s cut `c8`, its accesses confined

The first part of the claim segment, before any call and any atomic access: the closure's tail jump
(`Sink.closure_tailR`), `absorb`'s entry (`Absorb.aentry_stepR`) and its checks of the rows' count (`Absorb.c4_stepR`),
to the input cut of `Absorb.c8_step`, or a stop. Every step is one of `SegStepIn`.

- `prefixRd`: what it reads: the call's stack and return address, the closure's environment word, the builder's
  header and `memcpy`'s GOT slot. It writes the call's stack only (`scratchRet`).
- `claim_prefix`: the run, from `absorb`'s precondition at the tail jump.
- `claim_prefix_read`: the run for a call of the sink with the read bytes in its job (`readJob`, `readJ`), confined
  to any sets that hold `prefixRd` and the call's stack.
- `prefixRd_in`, `prefix_off_rows`, `prefixWr_off`: for that call the reads are of the stack, the job's bytes or the GOT
  slot, none is of a row, and the writes are off the job's bytes, its heap and the rows.

`ClaimImage`'s `live` and `ReadImage` stay premises, as in `claim_seg_read`. No premise says that memory stays mapped.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa P8)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-- **What a sink call, entered at `m` with `S` bytes of stack, reads up to `absorb`'s cut `c8`**: its stack and return
address, the closure's environment word at RDI, the header of the builder there, and `memcpy`'s GOT slot. -/
def prefixRd [Kraken.Labels] (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m S q ∨ InRange (reg m .rdi) 8 q ∨ InRange (word m.dmem (reg m .rdi)) 328 q ∨
    InRange (gotAddr "memcpy") 8 q

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}

/-- **The run to `c8`** (`claim_prefix`), under any step relation that takes the program's steps within `Rd` and `Wr`.
-/
theorem claim_prefixR {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {kc ka lanes : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {m : MachineData}
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1) (hS : Absorb.fsz ≤ S)
    (hRd : ∀ q, prefixRd S m q → Rd q) (hWr : ∀ q, scratchRet m S q → Wr q) :
    Eventually tr (fun s ↦ AtStop s ∨ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
      AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.c8 (P8 rt σ0 m1 (Xa m1 st np up ups fp) st xs) g s
        (rtRel σ0.own))
      ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  have hlab : Kraken.label! absorbLabel = Host.addrOf (ka + 0) := hpa.label (j := 0) rfl
  have hret : ∀ i < 8, rspOf m + BitVec.ofNat 64 i =
      rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) := fun i _ ↦ by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hrs : ∀ i < 8, scratchRet m S (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hret i hi]; exact Runtime.inRange_add (by omega)
  refine (Sink.closure_tailR hlift hpc hkc (fun i hi ↦ by rw [hret i hi]; exact hst.2.2 _ (by omega)) hst.2.1 hdm hdnw
    fun i hi ↦ ⟨hRd _ (.inl (hrs i hi)), hRd _ (.inr (.inl (Runtime.inRange_add hi)))⟩).bindR
    fun ⟨m1, pc⟩ ⟨hpc1, ht⟩ ↦ ?_
  simp only at hpc1
  rw [hpc1, hlab, Nat.add_zero]
  have hsr : ∀ q, scratchRet m1 S q → scratchRet m S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [Sink.rspOf_tail ht] at hq
  have hL : Absorb.LiftL S m1 tr := fun s P h ↦
    hlift s P (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (by
      rcases hq with hq | hq | hq
      · exact .inl (hsr q hq)
      · rw [ht.2.2.1] at hq; exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq)))) (fun q hq ↦ hWr q (hsr q hq)) h)
  refine (Absorb.aentry_stepR hL hpa (hpre m1 ht) hS).bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨g, hA⟩
  · exact .done _ (.inl hs)
  exact (Absorb.c4_stepR hL hpa (hpre m1 ht) hS hA).monoR fun _ h ↦ h.imp_right fun h ↦ ⟨m1, ht, h⟩

/-- **The run to `c8`, confined**: from the closure's entry `m`, each step within `Rd` and `Wr`, which hold `prefixRd`
and the call's stack, the machine reaches a stop, or `absorb`'s cut `c8` with the rows' count and the chunk (`P8`). The
steps are the program's own instructions, so the runtime `rt'` of `SegStepIn` is any. -/
theorem claim_prefix {rt' : Runtime} {Rd Wr : BitVec 64 → Prop} {kc ka lanes : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {m : MachineData}
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1) (hS : Absorb.fsz ≤ S)
    (hRd : ∀ q, prefixRd S m q → Rd q) (hWr : ∀ q, scratchRet m S q → Wr q) :
    Eventually (SegStepIn Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
      AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.c8 (P8 rt σ0 m1 (Xa m1 st np up ups fp) st xs) g s
        (rtRel σ0.own))
      ⟨m, Kraken.label! Sink.closureLabel⟩ :=
  claim_prefixR (fun _ _ h ↦ .inl (.inl (step1Acc_iff.mp h))) hpc hkc hpa hst hdm hdnw hpre hS hRd hWr

variable {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat}
  {pin : JPins}

/-- **The run to `c8` for a call of the sink with the read bytes in its job**, confined to any sets that hold `prefixRd`
and the call's stack: `absorb`'s precondition from the call, `ReadImage` and the builder's blocks live, as
`claim_seg_read` takes it, for the configuration `x` that memory represents. -/
theorem claim_prefix_read {rt' : Runtime} {Rd Wr : BitVec 64 → Prop} {kc ka : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0)
    {σp : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp d)
    {cx : Ctx} (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} {Ss : Nat} (hSs : Absorb.fsz ≤ Ss) {σ : RtState}
    {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ.live)
    (hRd : ∀ q, prefixRd Ss m q → Rd q) (hWr : ∀ q, scratchRet m Ss q → Wr q) :
    ∃ d0 x, Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧
      let fp := flagsOf (frameAt m0 1344) m.dmem
      Eventually (SegStepIn Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
        AtF ka m1 Absorb.fsz σ Ss (Xa m1 x.1 pin.np pin.up pin.ups fp) Absorb.c8
          (P8 rt σ m1 (Xa m1 x.1 pin.np pin.up pin.ups fp) x.1 xs) g s (rtRel σ.own))
        ⟨m, (keepSink m0).entry⟩ := by
  have hI := claimImage_of_read h hR hpre hlive
  obtain ⟨d0, x, hRep, hst, hA⟩ := apreW_of_sinkCall h hS hps hcx (sinkCallPre_keep hpre) hI
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  exact ⟨d0, x, hRep, hst, claim_prefix hpc (hpc.label (j := 0) rfl) hpa hpre.1.1 (by rw [hrdi]; exact hI.envm)
    (by rw [hrdi]; exact noWrap_slot h (by decide) (by decide)) hA hSs hRd hWr⟩

/-! ## The sets -/

section
variable {cx : Ctx} {a : BitVec 64} {Ss : Nat} {σ : RtState} {k first : Nat} {xs : List K} {m : MachineData}

/-- **The reads are of the call's stack, the job's bytes or `memcpy`'s GOT slot.** -/
theorem prefixRd_in (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hR : ReadImage m0)
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ.live) {q : BitVec 64} (hq : prefixRd Ss m q) :
    scratchRet m Ss q ∨ readJ m0 lanes pin q ∨ InRange (gotAddr "memcpy") 8 q := by
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  rcases hq with hq | hq | hq | hq
  · exact .inl hq
  · rw [hrdi] at hq
    exact .inr (.inl (readJ_of_read (mem_readAddrs (r := (frameAt m0 296, 8))
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) hq)))
  · rw [hrdi, (claimImage_of_read h hR hpre hlive).env] at hq
    exact .inr (.inl (readJ_of_keepJ (merkleJ_hdr ⟨_, hq, eq_add_of_inRange hq⟩)))
  · exact .inr (.inr hq)

/-- **No read is of a row.** -/
theorem prefix_off_rows (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hR : ReadImage m0)
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ.live) {q : BitVec 64} (hq : prefixRd Ss m q) :
    ¬ InRange (reg m .rdx) (8 * xs.length) q := fun hr ↦ by
  have hin := prefixRd_in h hR hpre hlive hq
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, hoff, -, hrgot, hrJ, -⟩ := hpre
  rcases hin with hq | hq | hq
  · exact Absorb.off_not_scratch hrt hoff hr hq
  · refine hrJ _ hr ?_
    unfold off
    rwa [← eq_add_of_inRange hr]
  · refine hrgot "memcpy" (by decide) (q - gotAddr "memcpy").toNat hq ?_
    rwa [← eq_add_of_inRange hq]

/-- **The writes, all of the call's stack, are off the job's bytes, its heap and the rows.** -/
theorem prefixWr_off {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Sk : Sink}
    (hpre : Sink.SinkCallPre rt Ss Sk j J H σ k first xs m) {q : BitVec 64} (hq : scratchRet m Ss q) :
    ¬ JobByte J H m.dmem q ∧ ¬ InRange (reg m .rdx) (8 * xs.length) q := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, hsJ, -, -, hoff, -, -, -, -, -, hHS⟩ := hpre
  exact ⟨fun hj ↦ hj.elim (hsJ q hq) fun ⟨b, hb, hin⟩ ↦ hHS b hb q hin hq,
    fun hr ↦ Absorb.off_not_scratch hrt hoff hr hq⟩

end

end

end

#guard_axioms claim_prefix
#guard_axioms claim_prefix_read
#guard_axioms prefixRd_in
#guard_axioms prefix_off_rows
#guard_axioms prefixWr_off

end ProverAsm.Commit.X64.Keep
