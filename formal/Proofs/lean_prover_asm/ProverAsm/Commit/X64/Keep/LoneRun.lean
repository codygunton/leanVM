module

public import ProverAsm.Commit.X64.Keep.LoneInv
public import ProverAsm.Commit.X64.Keep.PubClaim
public import ProverAsm.Commit.X64.Keep.PubStart
public import ProverAsm.Commit.X64.Absorb.OnceLive
public import ProverAsm.Runtime.SegQuiet
import ProverAsm.Heavy

/-!
# The sink's own contract, from the boundaries of its call

`SinkSpec` asks for one call of the sink alone: from each entry with the precondition, the run gets to a stop or to the
return with the job's effect. The boundaries `SinkAt0`, `SinkAt1`, `SinkAt2`, `SinkAt3`, `SinkClimb` and `SinkRet` give
it. No other claim makes a step, so a boundary at the end of a segment is the boundary at the start of the next one.

- `claim_cold_lone`, `sinkAt0_lone`: the first segment by the program's own steps. A cold call runs `Once::call`, from
  its contract and that of `calloc`. This is the only part that changes the runtime's state.
- `lone_seg`: a later segment by the program's own steps. No step of it uses the runtime's memory, and the contracts of
  the C library's memory functions (`MemSpecs`) give its calls (`segQuiet_step1`). It keeps `LoneInv`.
- `LoneAt`, `loneAt_step`: the boundaries of the call as one predicate, and the segment from each to the next.
- `sinkSpec_lone`: the contract. `keepSink_of_lone`: with the windows' part, the premise `KeepSink` of `keep_start`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The first segment -/

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m : MachineData}

/-- **A cold call from the closure's entry to the cut after `Once::call`**, or to a stop, by the program's own steps
(`claim_cold_once` with the call's contract in place of the call as one step). The cut has the facts of the allocation
(`Grown`). -/
theorem claim_cold_lone {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (honce : OnceCallSpec rt (Sc + Once.closureFrame)) (hcal : CallocSpec rt Sc)
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hSc : OnceInit.initStack Sc + Absorb.fsz ≤ S) (hcold : ¬ OnceDone (word m.dmem (reg m .rdi)) m.dmem) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨
      (ClaimCut rt S Sc σ0 st np up ups fp done first xs ka ki m s ∧
        KeptCut (word m.dmem (reg m .rdi)) S σ0 m s.data.dmem ∧
        ∃ σ' b, Grown rt σ0 σ' m s.data.dmem b ∧ merkleHeap (word m.dmem (reg m .rdi)) s.data.dmem = [b]))
      ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  refine (claim_to_once hpc hkc hpa hst hdm hdnw hpre hSc).step1.bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨m1, ht, hsm, ⟨hwarm, -⟩ | ⟨-, n, hl, hpi0, hc, hres⟩⟩
  · exact .done _ (.inl hs)
  · exact (hcold hwarm).elim
  obtain ⟨mi, pc⟩ := s
  subst hl
  have h := hpre m1 ht
  have hsr : ∀ q, scratchRet m1 S q → scratchRet m S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [Sink.rspOf_tail ht] at hq
  have hmi : ∀ q, ¬ scratchRet m S q → mi.dmem.get? q = m.dmem.get? q := fun q hq ↦ hsm q hq
  have hrdi : reg mi .rdi = word m.dmem (reg m .rdi) + BitVec.ofNat 64 mbFlagsPtr := by
    rw [hc.rdi, ht.2.2.1]; rfl
  have hk0 : KeptOff σ0.own m.dmem mi.dmem := by
    have hk := hc.kept
    rwa [ht.1] at hk
  -- what was unmapped at the call of `initialize` was so at the entry, or is the runtime's
  have hum : ∀ q, (mi.dmem.get? q).isNone → σ0.own q ∨ (m.dmem.get? q).isNone := fun q hn ↦ by
    by_cases ho : σ0.own q
    · exact .inl ho
    · cases e : m.dmem.get? q with
      | none => exact .inr rfl
      | some v => exact (isNone_absurd hn (hk0 q ho (by rw [e]; rfl))).elim
  refine (OnceInit.once_init_to (tr := step1 Host.exe) hpi hpi0 fun _ _ h ↦ Kraken.Effects.AllAcc.all h).bindR
    fun s hs ↦ ?_
  rcases hs with ⟨hn, -⟩ | ⟨-, a, hl, hret⟩
  · exact (hn rfl).elim
  refine (OnceInit.once_call_run honce (Once.closure_spec hpf hcal) hpi0 a hl).monoR fun s' hs' ↦ ?_
  refine hs'.symm.imp_right fun hs' ↦ ⟨⟨m1, ht, n, mi, hc, hpi0, .of_ret hpi0 a hret hs', hres⟩, ⟨hcold,
    fun q h1 h2 h3 h4 ↦ ?_⟩, ?_⟩
  · refine (callRet_same hpi0 a hs' (fun hs ↦ h1 (hsr q (Finish.callee_stack (Absorb.apre_rt h) hSc hc.rsp hs).1)) h2
      (by rw [hmi q h1]; exact h3) (by rw [hrdi]; exact h4)).trans (hmi q h1)
  obtain ⟨σ', f, hrt, hno, hlv, hol, hfr, hhole⟩ := OnceInit.callRet_live hpi0 a hs'
  rw [hc.rdi, ht.2.2.1] at hol
  refine ⟨σ', (f, n), ?_, heap_of_onceLock hol⟩
  exact
    { runtime := ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.2.1⟩
      own := fun q hq ↦ by
        rcases hrt.2.2.2.2.1 q hq with ho | hn | hg
        · exact .inl ho
        · exact hum q hn
        · exact (hno q hg hq).elim
      thr := hrt.2.2.2.2.2.2
      live := hlv
      new := hfr.2.2
      fresh := fun q hq ↦ by
        rw [eq_add_of_inRange hq]
        rcases (hfr.1.2.2 _ hq).1 with ho | hn | hf
        · exact .inl ho
        · exact hum _ hn
        · exact hf.elim
      kept := fun q ho hm ↦ hrt.1.2 q (fun h' ↦ h'.elim ho id) (hk0 q ho hm)
      hole := fun q hq hn ↦ hhole q hq (by
        by_cases hs : scratchRet m S q
        · exact (isNone_absurd hn (ProverAsm.Runtime.mapped_of_scratchRet hst hs)).elim
        · rw [hmi q hs]; exact hn) }

end

section
variable [Host] {rt : Runtime} {S Ss Sc Sx S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **From boundary `0` to boundary `1` of a call alone**, or to a stop. A warm call makes no step. -/
theorem sinkAt0_lone {kc ka ki kf : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (honce : OnceCallSpec rt (Sc + Once.closureFrame)) (hcal : CallocSpec rt Sc)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData}
    {s : DataMem × (Claim → MLoc)} {σ : RtState}
    (h0 : SinkAt0 rt Ss σ0 T sc 4 m0 msg pin cx a w c i m ⟨m, (keepSink m0).entry⟩ s)
    (hI : LoneInv rt Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ m m.dmem)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ m m.dmem) :
    Eventually (step1 Host.exe) (fun st₁ ↦ (SinkAt1 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki w c i m st₁
        (segTo cx σ0 T sc 4 m0 pin a w c i 0 s) ∧
      ∃ σ', LoneInv rt Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m st₁.data.dmem) ∨ AtStop st₁)
      ⟨m, (keepSink m0).entry⟩ := by
  by_cases ho : OnceDone (frameAt m0 1344) m.dmem
  · have e : segTo cx σ0 T sc 4 m0 pin a w c i 0 s = s :=
      samePRep_seg0 (J := readJ m0 4 pin) readJ_header h0.rep ho (fun _ ↦ a) (winTask cx pin w) c i
    exact .done _ (.inl ⟨by rw [e]; exact Or.inl ⟨h0, ho⟩, σ, hI⟩)
  obtain ⟨σ1, hp1⟩ := h0.callPre h hS hps hfa
  have hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin)
      (readHeap 4 m0 pin) σ cx.sh.b (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m :=
    sinkCallPre_sees hp1 hsees
  have hpre' := sinkCallPre_sub readHeap_sub hpre
  have hIm := claimImage_of_readP h hRI hpre' (live_of_sees hsees)
  obtain ⟨d0, x, hRep, -, hA⟩ := apreW_of_sinkCallP h hS hps hcx hpre' hIm
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  have hword : word m.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hIm.env
  -- no flags at the entry, so the configuration is one with no flags
  have hpreK : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin)
      (merkleHeap (frameAt m0 1344)) σ cx.sh.b (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m := by
    obtain ⟨g1, g2, g3, g4, g5, g6, ⟨hxs, d1, y, hR, hy, hout⟩, g7⟩ := hpre'
    rcases hR with hR | hR
    · exact ⟨g1, g2, g3, g4, g5, g6, ⟨hxs, d1, y, hR, hy, hout⟩, g7⟩
    · exact absurd (pub_facts (layout_of_pin h hS hps) hR).1 ho
  refine (claim_cold_lone hpc (hpc.label (j := 0) rfl) hpa hpi hpf honce hcal hpre.1.1
    (by rw [hrdi]; exact hIm.envm) (by rw [hrdi]; exact noWrap_slot h (by decide) (by decide)) hA hSs
    (by rw [hword]; exact ho)).monoR fun s1 hs1 ↦ ?_
  rcases hs1 with hs1 | ⟨hc, hk, σ', b, hg, hb⟩
  · exact .inr hs1
  rw [hword] at hk hb
  obtain ⟨-, hM, -⟩ := claimCut_pstep h hS hps hcx hfa ⟨hrdi, hIm.env⟩ hpreK rfl hA h0.rep hc hk c
  refine .inl ⟨sinkAt1_of_cut h hS hRI hps hcx hfa h0 hsees hRep ⟨hc, hk, hM⟩, σ', hI.cold hg ?_ ?_⟩
  · have hn : merkleHeap (frameAt m0 1344) m.dmem = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun b' hb' ↦ ho (mem_merkleHeap_iff.mp hb').1
    show merkleHeap (frameAt m0 1344) s1.data.dmem ++ (pinRegions 4 m0 pin).tail =
      b :: (merkleHeap (frameAt m0 1344) m.dmem ++ (pinRegions 4 m0 pin).tail)
    simp only [hb, hn, List.singleton_append, List.nil_append]
  · intro q h1 h2 h3 h4
    refine hk.2 q h3 h2 h1 fun hq ↦ h4 ?_
    have hlt : (q - (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr)).toNat < 20 := hq
    rw [eq_add_of_inRange hq, add_ofNat_add]
    exact readJ_header _ (by
      have e1 : mbFlagsPtr = 288 := rfl
      have e2 : mbBytes = 328 := rfl
      omega)

/-! ## A later segment -/

/-- **The job's bytes are data memory** in a memory that represents a state of the model. -/
theorem job_mapped (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i)) {M : DataMem}
    {s : DataMem × (Claim → MLoc)} (hrep : readPRep cx σ0 T sc 4 m0 pin w M s) {q : BitVec 64}
    (hq : JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) M q) : (M.get? q).isSome := by
  have hL := layout_of_pin h hS hps
  rw [jobByte_readHeap] at hq
  rcases hq with hq | ⟨b, hb, hin⟩
  · obtain ⟨⟨hi, -⟩, d, hd, -, ha⟩ := hrep
    have hC := readHeap_composes (msg := msg) h hS hps hfa
    have hs : (readJobP cx σ0 T sc 4 m0 msg pin a).Same s.1 d := hC.symm d s.1 hd
    rw [ha _ (Or.inl hq)]
    exact hC.mapped _ _ (hC.invSame _ _ hs hi) hq
  · obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hb
    have hin : InRange (flagsPtr (frameAt m0 1344) M) (flagsLen (frameAt m0 1344) M) q := hin
    have hlt : (q - flagsPtr (frameAt m0 1344) M).toNat < cx.G0 := by
      rw [← (samePRep_flags hL hrep ho).2]; exact hin
    rw [eq_add_of_inRange hin]
    exact samePRep_mapped hL hrep ho hlt

/-- **A segment of the pool's machine, as the program's own run**: from `LoneInv` at its start to a stop, or to its end
`B` with `LoneInv`. The segment writes the call's stack and the nodes' buffer (`arriveWr`), and its atomic step one of
the flags or counters. The runtime's state stays the same. `hB`: at the end the call's stack is data memory and the
memory represents a state of the model. -/
theorem lone_seg (hM : MemSpecs rt.budget) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hS : 8 ≤ S) {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i)) {σ σ' : RtState}
    {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)} {Rd : BitVec 64 → Prop} {n : Prop}
    {B : MachineState → Prop} (hI : LoneInv rt Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m st.data.dmem)
    (hrep : readPRep cx σ0 T sc 4 m0 pin w st.data.dmem s) (hsJ : ∀ q, scratchRet m Ss q → ¬ readJ m0 4 pin q)
    (hB : ∀ st', B st' → (∀ q, scratchRet m Ss q → (st'.data.dmem.get? q).isSome) ∧
      ∃ s', readPRep cx σ0 T sc 4 m0 pin w st'.data.dmem s')
    (hrun : Eventually (SegStepIn Host.exe { rt with pre := fun _ ↦ False } Rd (arriveWr Ss m0 pin m))
      (fun st₁ ↦ AtStop st₁ ∨ (n ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
        step1 Host.exe st₁ B) ∨ B st₁) st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (B st' ∧ LoneInv rt Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m st'.data.dmem) ∨ AtStop st') st := by
  -- a write of the stack and the job's bytes, off the header, to an end of the segment
  have key : ∀ st' : MachineState, B st' →
      (∀ q, ¬ scratchRet m Ss q → ¬ JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q →
        st'.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, Hdr (frameAt m0 1344) q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      LoneInv rt Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m st'.data.dmem := fun st' hb hs hhd ↦ by
    have hh : readHeap 4 m0 pin st'.data.dmem = readHeap 4 m0 pin st.data.dmem :=
      congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ (pinRegions 4 m0 pin).tail) (merkleHeap_hdr _ _ hhd)
    obtain ⟨hstk, s', hr⟩ := hB st' hb
    refine hI.next hs hh fun q hq ↦ hq.elim (hstk q) fun hq ↦ job_mapped (msg := msg) h hS hps hfa hr ?_
    unfold JobByte at hq ⊢
    rwa [hh]
  refine (segQuiet_step1 hM hrun).bindR fun st₁ ⟨hs, hsame⟩ ↦ ?_
  have hs1 : ∀ q, ¬ scratchRet m Ss q → ¬ JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q →
      st₁.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦
    hsame q fun hw ↦ hw.elim h1 fun hn ↦ h2 (.inl (buffer_job hn))
  have hh1 : ∀ q, Hdr (frameAt m0 1344) q → st₁.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hsame q fun hw ↦ hw.elim (hdr_not_stack hsJ hq) fun hn ↦ nodes_not_hdr h hS hps hn hq
  rcases hs with hs | ⟨-, h2, h3⟩ | hs
  · exact .done _ (.inr hs)
  · obtain ⟨x, hx, h4⟩ := atomicAt_word h2 h3
    have hxh : ∀ q, InRange x.1 x.2 q → ¬ Hdr (frameAt m0 1344) q := fun q hq ↦
      sinkL_not_hdr h hS hps (fun _ hq ↦ ctrWords_in hq) hrep hh1 hx hq
    have hxj : ∀ q, InRange x.1 x.2 q → JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q := fun q hq ↦ by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        rw [merkleHeap_hdr st.data.dmem st₁.data.dmem hh1] at hb
        refine .inr ⟨b, readHeap_sub _ _ hb, ?_⟩
        have e : q = b.1 + BitVec.ofNat 64 t := eq_of_sub_lt_one hq
        rw [e]
        exact ProverAsm.Runtime.inRange_add (List.mem_range.mp ht)
      · exact .inl (merkleJ_builder (ctrWords_in ⟨x, hx, hq⟩))
    refine .step _ _ h4 fun st₂ ⟨h5, h6⟩ ↦ .done _ (.inl ⟨h5, key st₂ h5 (fun q a1 a2 ↦ ?_) fun q hq ↦ ?_⟩)
    · exact (h6 q fun hq ↦ a2 (hxj q hq)).trans (hs1 q a1 a2)
    · exact (h6 q fun hx' ↦ hxh q hx' hq).trans (hh1 q hq)
  · exact .done _ (.inl ⟨hs, key st₁ hs hs1 hh1⟩)

/-! ## The boundaries -/

/-- The call's stack is data memory at boundary `2`: at the cleared memory it is, and the flag's byte is data memory. -/
theorem SinkAt2.mapped (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {ka : Nat} {c : Claim}
    {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s)
    (ht : callRow cx m0 msg pin w i / 2 ^ cx.sh.b < cx.G0) {q : BitVec 64} (hq : scratchRet m Ss q) :
    (st.data.dmem.get? q).isSome := by
  obtain ⟨s₁, h0, -⟩ := h2.claimed
  obtain ⟨σ, hc, -⟩ := h0.call
  -- for each memory in place of the entry's, the stack that `StackOk` gives is data memory
  have hmap : ∀ D : DataMem, StackOk { m with dmem := D } Ss → (D.get? q).isSome := fun D hst ↦
    ProverAsm.Runtime.mapped_of_scratchRet (m := { m with dmem := D }) hst hq
  have hm := hmap _ hc.1.1
  rw [clearFlag_get] at hm
  by_cases hf : (q - (flagsPtr (frameAt m0 1344) st.data.dmem +
      BitVec.ofNat 64 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b))).toNat < 1
  · rw [eq_of_sub_lt_one hf]
    exact samePRep_mapped (layout_of_pin h hS hps) h2.rep h2.once ht
  · rwa [ite_eq_right hf] at hm

/-- The call's stack is data memory at a boundary `SinkClimb`. -/
theorem SinkClimb.mapped {ka kq : Nat} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h3 : SinkClimb rt Ss Sx S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s)
    {q : BitVec 64} (hq : scratchRet m Ss q) : (st.data.dmem.get? q).isSome := by
  obtain ⟨σ, hc, -⟩ := h3.call
  exact ProverAsm.Runtime.mapped_of_scratchRet (m := { m with dmem := st.data.dmem }) hc.1.1 hq

/-- **The boundary `b` of the call alone**, entered at `m` with the runtime at `σ`: the pool machine's boundary, and
from the first on `LoneInv` with the runtime's state there. From `3` on the call is in `complete`'s climb, with at
most `66 - b` rounds left, or it returned. -/
def LoneAt (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kq w : Nat) (c : Claim) (i : Nat) (σ : RtState)
    (m : MachineData) (b : Nat) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop :=
  (b = 0 ∧ st = ⟨m, (keepSink m0).entry⟩ ∧ SinkAt0 rt Ss σ0 T sc 4 m0 msg pin cx a w c i m st s) ∨
    ∃ σ', LoneInv rt Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m st.data.dmem ∧
      ((b = 1 ∧ SinkAt1 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki w c i m st s) ∨
        (b = 2 ∧ SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s) ∨
        (3 ≤ b ∧ b ≤ 66 ∧ SinkClimb rt Ss Sx S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s ∧
          ∀ f L F n, s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.node f L F n) → f + b ≤ 66) ∨
        (3 ≤ b ∧ SinkRet rt σ0 T sc m0 msg pin cx a w c i m st s ∧
          word st.data.dmem (rspOf m) = word m.dmem (rspOf m)))

/-- **From boundary `b ≥ 3` in the climb to the next**: the run of both returns if the block's task is done, one round
if it is at a node. -/
theorem loneAt_climb {ka ki kq b : Nat} (hb3 : 3 ≤ b) (hb66 : b ≤ 66) (hM : MemSpecs rt.budget)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSx : Sx + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0)
    (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx) {c : Claim} {i : Nat} {σ σ' : RtState} {m : MachineData}
    {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h3 : SinkClimb rt Ss Sx S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s)
    (hfu : ∀ f L F n, s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.node f L F n) → f + b ≤ 66)
    (hI : LoneInv rt Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m st.data.dmem)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ' m st.data.dmem) (hst : StackOk m Ss)
    (hsJ : ∀ q, scratchRet m Ss q → ¬ readJ m0 4 pin q) :
    Eventually (step1 Host.exe) (fun st' ↦ LoneAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m (b + 1) st'
      (segTo cx σ0 T sc 4 m0 pin a w c i b s) ∨ AtStop st') st := by
  have hF : Absorb.fsz + Complete.fsz ≤ Ss := by omega
  have hct := callRow_task h hps hcx w i
  obtain ⟨pc, hpc, hback⟩ := id h3.loc
  have hcases : pc = .done ∨ ∃ f lv F n, pc = .node f lv F n := by
    obtain ⟨d, dc, σ1, b', fp, done, m1, -, -, -, -, hcase⟩ := hback
    rcases hcase with ⟨C, B, -, ⟨g, -, f, hpc'⟩, -⟩ | ⟨hd, -⟩
    · by_cases hcnt : B.units (g 24).toNat ((g 33).toNat / (g 31).toNat) = (g 31).toNat
      · rw [ite_eq_left hcnt] at hpc'
        exact .inr ⟨_, _, _, _, hpc'⟩
      · rw [ite_eq_right hcnt] at hpc'
        exact .inl hpc'
    · exact .inl hd
  rcases hcases with rfl | ⟨f, lv, F, n, rfl⟩
  · -- the task is done
    have e : segTo cx σ0 T sc 4 m0 pin a w c i b s = s := pSegs_held (by omega) (by rw [← hct]; exact hpc)
    rw [e]
    refine (lone_seg (n := False) (B := fun st' ↦ SinkRet rt σ0 T sc m0 msg pin cx a w c i m st' s ∧
        RetOver (scratch m Ss) { m with dmem := st.data.dmem } st') hM h hS hps hfa hI h3.rep hsJ
      (fun st' hs ↦ ⟨fun q hq ↦ hs.2.2.2.2.2.1 q (h3.mapped hq), s, hs.1.rep⟩)
      ((sinkClimb_exitR (pr := fun _ ↦ False) (Rd := fun _ ↦ True) (Wr := arriveWr Ss m0 pin m) hpa hpq h hS hps hfa hF
        h3 hpc (fun _ _ ↦ trivial) fun _ hq ↦ .inl hq).monoR fun _ hs ↦ .inr (.inr hs))).monoR fun st' hs ↦ ?_
    refine hs.imp_left fun ⟨⟨h4, hr⟩, hI'⟩ ↦ .inr ⟨σ', hI', .inr (.inr (.inr ⟨by omega, h4, ?_⟩))⟩
    have hsame : SameOutside st.data.dmem st'.data.dmem (scratch m Ss) := hr.2.2.2.2.2
    have h1 : Ss ≤ (rspOf m).toNat := hst.1
    have h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hst.2.1
    exact (word_same fun j hj ↦ hsame _ (below_apart (by omega))).trans h3.ret
  -- the task is at a node
  obtain ⟨h1, h2, hrun⟩ := sinkClimb_round (Rd := fun _ ↦ True) (Wr := arriveWr Ss m0 pin m) (pr := fun _ ↦ False)
    (L := sinkL m0 (ctrWords m0 pin)) hpq h hS hRI hps hcx hfa sinkL_ctr h3 hsees hSx hb0 hHM (fun _ _ ↦ trivial)
    (fun _ hq ↦ hq) hpc
  have hfb := hfu f lv F n hpc
  have e : segTo cx σ0 T sc 4 m0 pin a w c i b s = runSteps (List.replicate 2 (liftStep c (cstep cx (frameAt m0 1344)
      pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin)
      (fun _ ↦ a) c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)))) s := by
    rw [hct]
    exact pSegs_round_run cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i s hb3 (by omega)
  refine (lone_seg (n := True) (B := (SinkClimb rt Ss Sx S0 σ0 T sc m0 msg pin cx a ka kq w c i m ·
      (segTo cx σ0 T sc 4 m0 pin a w c i b s))) hM h hS hps hfa hI h3.rep hsJ
    (fun st' hs ↦ ⟨fun q hq ↦ hs.mapped hq, _, hs.rep⟩) (by
      rw [e]
      exact hrun.monoR fun _ hs ↦ hs.imp_right (Or.imp (fun hs ↦ ⟨trivial, hs⟩) And.left))).monoR fun st' hs ↦ ?_
  refine hs.imp_left fun ⟨h4, hI'⟩ ↦ .inr ⟨σ', hI',
    .inr (.inr (.inl ⟨by omega, by omega, h4, fun f' L' F' n' hn ↦ ?_⟩))⟩
  rw [e] at hn
  have h5 := h2 f' L' F' n' hn
  omega

/-- **From each boundary to the next**, or to a stop. -/
theorem loneAt_step {kc ka ki kf kq b : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (honce : OnceCallSpec rt (Sc + Once.closureFrame)) (hcal : CallocSpec rt Sc) (hM : MemSpecs rt.budget)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) (hSx : Sx + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0)
    (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx) {c : Claim} {i : Nat} {σ : RtState}
    {m : MachineData} (ht : callRow cx m0 msg pin w i / 2 ^ cx.sh.b < cx.G0)
    (hI0 : LoneInv rt Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ m m.dmem)
    (hfr : RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ m.dmem)
    (hrows : ∀ q, InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      ¬ σ.own q ∧ (m.dmem.get? q).isSome) (hst : StackOk m Ss)
    (hsJ : ∀ q, scratchRet m Ss q → ¬ readJ m0 4 pin q) (hb : b < 67) {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (hA : LoneAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s) :
    Eventually (step1 Host.exe) (fun st' ↦ LoneAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m (b + 1) st'
      (segTo cx σ0 T sc 4 m0 pin a w c i b s) ∨ AtStop st') st := by
  have hSa : Absorb.fsz ≤ Ss := by omega
  rcases hA with ⟨rfl, rfl, h0⟩ | ⟨σ', hI, hA⟩
  · exact (sinkAt0_lone hpc hpa hpi hpf honce hcal h hS hRI hps hcx hfa hSs h0 hI0 (hI0.sees hfr hrows)).monoR
      fun _ hs ↦ hs.imp_left fun ⟨h1, σ', hI⟩ ↦ .inr ⟨σ', hI, .inl ⟨rfl, h1⟩⟩
  have hsees := hI.sees hfr hrows
  rcases hA with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨hb3, hb66, h3, hfu⟩ | ⟨hb3, h4, hret⟩
  · refine (lone_seg (B := (SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m ·
        (segTo cx σ0 T sc 4 m0 pin a w c i 1 s))) hM h hS hps hfa hI (sinkAt1_rep c i m st s h1) hsJ
      (fun st' hs ↦ ⟨fun q hq ↦ hs.mapped h hS hps ht hq, _, hs.rep⟩)
      (sinkAt1_seg (pr := fun _ ↦ False) (Rd := fun _ ↦ True) (Wr := arriveWr Ss m0 pin m)
        (L := sinkL m0 (ctrWords m0 pin)) hpc hpa hpi h hS hRI hps hcx hfa hSa sinkL_flag h1 hsees
        (fun _ _ ↦ trivial) fun _ hq ↦ .inl hq)).monoR fun st' hs ↦ ?_
    exact hs.imp_left fun ⟨h2, hI'⟩ ↦ .inr ⟨σ', hI', .inr (.inl ⟨rfl, h2⟩)⟩
  · obtain ⟨x, m1, -, -, -, -, hloc, -, -⟩ := sinkAt2_arriveT (pr := fun _ ↦ False) (Rd := fun _ ↦ True)
      (Wr := arriveWr Ss m0 pin m) hpa hpq h hS hRI hps hcx hfa hSa h2 hsees hbl hleaf hSl hSx hb0 hHM hS0
      (fun _ _ ↦ trivial) fun _ hq ↦ hq
    refine (lone_seg (B := (SinkAt3 rt Ss Sx S0 σ0 T sc m0 msg pin cx a ka kq w c i m ·
        (segTo cx σ0 T sc 4 m0 pin a w c i 2 s))) hM h hS hps hfa hI h2.rep hsJ
      (fun st' hs ↦ ⟨fun q hq ↦ (sinkAt3_toClimb hSa hs).mapped hq, _, hs.rep⟩)
      (sinkAt2_seg (pr := fun _ ↦ False) (Rd := fun _ ↦ True) (Wr := arriveWr Ss m0 pin m)
        (L := sinkL m0 (ctrWords m0 pin)) hpa hpq h hS hRI hps hcx hfa hSa sinkL_ctr h2 hsees hbl hleaf hSl hSx hb0
        hHM hS0 (fun _ _ ↦ trivial) fun _ hq ↦ hq)).monoR fun st' hs ↦ ?_
    refine hs.imp_left fun ⟨h3, hI'⟩ ↦ .inr ⟨σ', hI', .inr (.inr (.inl ⟨by decide, by decide,
      sinkAt3_toClimb hSa h3, fun f lv F n hn ↦ ?_⟩))⟩
    have e := round_fuel (f := 63) (Option.some.inj (hloc.symm.trans hn))
    omega
  · exact loneAt_climb hb3 hb66 hM hpa hpq h hS hRI hps hcx hfa hSx hb0 hHM hS0 h3 hfu hI hsees hst hsJ
  · have e : segTo cx σ0 T sc 4 m0 pin a w c i b s = s :=
      pSegs_held (by omega) (by rw [← callRow_task h hps hcx w i]; exact h4.place)
    rw [e]
    exact .done _ (.inl (.inr ⟨σ', hI, .inr (.inr (.inr ⟨by omega, h4, hret⟩))⟩))

/-! ## The contract -/

/-- **The call's row is the first row of a block of a window**: the window `w` and the block `i` of the row `first`. -/
theorem callRow_exists (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    {first : Nat} (hd : 2 ^ cx.sh.b ∣ first) :
    ∃ w i, i < 2 ^ (cx.sh.h - cx.sh.b - pin.b) ∧ first = callRow cx m0 msg pin w i ∧
      winTask cx pin w = 2 ^ (cx.sh.h - cx.sh.b - pin.b) *
        (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - pin.b)) := by
  have hw0 : 0 < 2 ^ (cx.sh.h - cx.sh.b - pin.b) := Nat.two_pow_pos _
  have hwt : winTask cx pin (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - pin.b) + 1) =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) * (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - pin.b)) :=
    congrArg (2 ^ (cx.sh.h - cx.sh.b - pin.b) * ·)
      (Nat.add_sub_cancel (n := first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - pin.b)) (m := 1))
  refine ⟨first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - pin.b) + 1,
    first / 2 ^ cx.sh.b % 2 ^ (cx.sh.h - cx.sh.b - pin.b), Nat.mod_lt _ hw0, ?_, hwt⟩
  have e := callRow_task h hps hcx (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - pin.b) + 1)
    (first / 2 ^ cx.sh.b % 2 ^ (cx.sh.h - cx.sh.b - pin.b))
  have hbb : cx.sh.b + pin.b ≤ cx.sh.h := by rw [hcx.hb, hcx.hh]; exact (b_of_pin h hps).2
  have hwr : 2 ^ (codeLogOf m0 - pin.b) = 2 ^ cx.sh.b * 2 ^ (cx.sh.h - cx.sh.b - pin.b) := by
    rw [← hcx.hh, ← Nat.pow_add]; congr 1; omega
  have hd2 : 2 ^ cx.sh.b ∣ callRow cx m0 msg pin (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - pin.b) + 1)
      (first / 2 ^ cx.sh.b % 2 ^ (cx.sh.h - cx.sh.b - pin.b)) := by
    show 2 ^ cx.sh.b ∣ 2 ^ (codeLogOf m0 - pin.b) * _ + _ * 2 ^ cx.sh.b
    rw [hwr, Nat.mul_assoc]
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
  have e2 : winTask cx pin (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - pin.b) + 1) +
      first / 2 ^ cx.sh.b % 2 ^ (cx.sh.h - cx.sh.b - pin.b) = first / 2 ^ cx.sh.b := by
    rw [hwt]; exact Nat.div_add_mod _ _
  exact (Nat.div_mul_cancel hd).symm.trans
    ((congrArg (· * 2 ^ cx.sh.b) (e.trans e2).symm).trans (Nat.div_mul_cancel hd2))

/-- **The sink's contract from the boundaries of its call.** The premises are the placed code, the facts of the start
and the pin, the contracts of the callees and the stack each needs. `MemSpecs` is for the calls of the C library's
memory functions, `honce` and `hcal` for the allocation of the flags. -/
theorem sinkSpec_lone {kc ka ki kf kq : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (honce : OnceCallSpec rt (Sc + Once.closureFrame)) (hcal : CallocSpec rt Sc) (hM : MemSpecs rt.budget)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) (hSx : Sx + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0)
    (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx) :
    SinkSpec rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin) := by
  refine (Sink.sinkSpec_iff _ _ _ _ _ _).mpr fun σ k first xs m hpre ↦ ?_
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, hP, hD, hF, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hfr,
    hHS⟩ := hpre
  have hL := layout_of_pin h hS hps
  have hC := readHeap_composes (msg := msg) h hS hps hfa
  obtain ⟨hxs, d0, x, hR, hxst, hout⟩ := id hP
  -- the size of the call's block is the plan's
  have hlen : xs.length = 2 ^ cx.sh.b * rwOf m0 := by rw [hxs, hcx.hb]; simp [keepBlk, blockRows]
  have hrw := (log_rw_pos h).2
  obtain rfl : k = cx.sh.b := by
    have h1 : 8 * xs.length = 2 ^ k * mbRows (frameAt m0 1344) m.dmem := hF.1
    rw [inv_rows hInv, show (builder0 4 m0).leaves.rowBytes = 8 * rwOf m0 from rfl, hlen] at h1
    have h2 : 2 ^ k * (8 * rwOf m0) = 2 ^ cx.sh.b * (8 * rwOf m0) := by
      rw [← h1, Nat.mul_left_comm]
    exact Nat.pow_right_injective (Nat.le_refl 2) (Nat.eq_of_mul_eq_mul_right (by omega) h2)
  have ht : first / 2 ^ cx.sh.b < cx.G0 := lt_of_atStartP hR hxst
  -- the call is that of block `i` of the window `w`
  obtain ⟨w, i, hi, hfirst, hwin⟩ := callRow_exists h hps hcx (first := first) hF.2.1
  have hT : 1 ≤ T := by
    obtain ⟨-, -, -, -, hpool, -⟩ := h
    obtain ⟨_, _, -, -, -, -, hT⟩ := hpool.1.1
    exact hT
  have hxs' : xs = callRows cx m0 msg pin w i := by
    rw [hxs, hfirst]
    exact congrArg (fun k ↦ blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) k
      (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (codeLogOf m0 - proveCommitLoc.rate m0)))
      (callRow cx m0 msg pin w i)) hcx.hb.symm
  have htask : first / 2 ^ cx.sh.b = winTask cx pin w + i := by rw [hfirst]; exact callRow_task h hps hcx w i
  have hstart : AtStart (x.2 (winTask cx pin w + i)) := by rw [← htask]; exact hxst
  -- the model's state that the call's memory represents
  have hrep : readPRep cx σ0 T sc 4 m0 pin w m.dmem (m.dmem, windowLs (winTask cx pin w) x.2) := by
    have hr := samePRep_window (Nat.two_pow_pos (cx.sh.h - cx.sh.b - pin.b)) (t := first / 2 ^ cx.sh.b) hInv hR hout
    rw [← hwin] at hr
    exact hr
  have hl0 : windowLs (winTask cx pin w) x.2 (blockClaim i) = l0 (blockClaim i) := windowLs_start hstart
  have hcall : SinkCallAt rt Ss (keepSink m0) (readJ m0 4 pin) (readHeap 4 m0 pin) σ first xs m :=
    ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hHS⟩
  -- the job's effect is the model's, by the general lemma on `merkleJob`: no step is unfolded
  have hj : (readJobP cx σ0 T sc 4 m0 msg pin a).eff = merkleEff cx (frameAt m0 1344) pin.np
      (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) a := merkleJob_eff
  have heff : (runSteps ((pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) (blockClaim i) i).flatten.map
        (liftStep (blockClaim i))) (m.dmem, windowLs (winTask cx pin w) x.2)).1 =
      (readJobP cx σ0 T sc 4 m0 msg pin a).eff first xs m.dmem := by
    rw [hj]
    exact lone_eff hL hfa xs (s := (m.dmem, windowLs (winTask cx pin w) x.2)) hl0 htask
  have hrows : ∀ q, InRange (reg m .rdx) (8 * xs.length) q → ¬ σ.own q ∧ (m.dmem.get? q).isSome := fun q hq ↦ by
    rw [eq_add_of_inRange hq]
    refine ⟨hrown _ hq, ?_⟩
    refine mapped_of_bytes hks.2 _ ?_
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes]
    exact hq
  have hI0 : LoneInv rt Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ m m.dmem :=
    .start hrt hJo (fun q hq ↦ hC.mapped _ q hInv hq) hHl
  have h0 : SinkAt0 rt Ss σ0 T sc 4 m0 msg pin cx a w (blockClaim i) i m ⟨m, (keepSink m0).entry⟩
      (m.dmem, windowLs (winTask cx pin w) x.2) := by
    rw [hfirst, hxs'] at hcall hP hF
    rw [hfirst] at hD
    refine sinkAt0_start (blockClaim i) i σ m _ ⟨Nat.lt_succ_self i, hi, hT⟩ (Nat.le_refl i) (Nat.lt_succ_self i) hcall
      hfr hrep (fun t _ ↦ ?_) hInv hP hD hF
    exact congrFun hl0 t
  rw [hfirst] at ht
  rw [hxs'] at hrows
  -- the run through the segments
  have hrun := Sink.eventually_chain
    (((pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) (blockClaim i) i).map
        (List.map (liftStep (blockClaim i)))).map runSteps)
    (LoneAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w (blockClaim i) i σ m)
    (fun b hb st s hA ↦ by
      have hb' : b < (pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
          (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) (blockClaim i) i).length := by
        simpa using hb
      have hb67 : b < 67 := by rwa [pSegs_length_eq] at hb'
      have hs := loneAt_step hpc hpa hpq hpi hpf honce hcal hM h hS hRI hps hcx hfa hSs hSx hbl hleaf hSl hb0 hHM hS0 ht
        hI0 hfr hrows hrt.1 hsJ hb67 hA
      unfold segTo at hs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some] at hs
      simpa only [List.getElem_map] using hs)
    ⟨m, (keepSink m0).entry⟩ (m.dmem, windowLs (winTask cx pin w) x.2) (.inl ⟨rfl, rfl, h0⟩)
  refine hrun.monoR fun st' hs ↦ hs.imp_left fun hA ↦ ?_
  rw [List.length_map, List.length_map, pSegs_length_eq, ← Sink.runSteps_flatten, ← List.map_flatten] at hA
  rcases hA with ⟨h1, -⟩ | ⟨σ', hI, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h4, hret⟩⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact ⟨h4.pc, h4.rsp, lonePost h hS hps hfa hI hrt.1 hrt.2.2.2.1 hsJ hHS hfr h4.rep heff h4.saved.1 h4.df hret⟩

/-- **The premise of `keep_start` on the sink's code** (`KeepSink`), from the premises of `sinkSpec_lone` at the start,
and the windows' part (`WinRealizedOnce`) for each pin and each gap. -/
theorem keepSink_of_lone {kc ka ki kf kq : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (honce : OnceCallSpec rt (Sc + Once.closureFrame)) (hcal : CallocSpec rt Sc) (hM : MemSpecs rt.budget)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) (hSx : Sx + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0)
    (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx)
    (hwin : ∀ pin σ d, PinStart rt σ0 T pool wp cell 4 sc m0 pin σ d → ∀ cx, KeepCtx cx T 4 m0 msg →
      ∀ a, FlagsGap cx.G0 d.dmem a → (∀ q, InRange a cx.G0 q → InHole q) →
        ∀ w, 0 < w → w ≤ 2 ^ pin.b → WinRealizedOnce InHole rt Ss σ0 T sc 4 m0 msg cx pin a w) :
    KeepSink rt Ss 4 σ0 T pool wp cell sc msg m0 := fun pin σ d hps cx hcx a hg hah ↦
  ⟨sinkSpec_lone hpc hpa hpq hpi hpf honce hcal hM h hS hRI hps hcx (flags_of_pin hps hg) hSs hSx hbl hleaf hSl hb0
    hHM hS0, hwin pin σ d hps cx hcx a hg hah⟩

end

end

#guard_axioms claim_cold_lone
#guard_axioms sinkAt0_lone
#guard_axioms lone_seg
#guard_axioms loneAt_step
#guard_axioms sinkSpec_lone
#guard_axioms keepSink_of_lone

end ProverAsm.Commit.X64.Keep
