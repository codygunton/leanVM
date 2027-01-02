module

public import ProverAsm.Commit.X64.Keep.LoneInv
public import ProverAsm.Commit.X64.Keep.PubClaim
public import ProverAsm.Commit.X64.Keep.SinkGoal
public import ProverAsm.Commit.X64.Absorb.OnceLive
import ProverAsm.Heavy

/-!
# The sink's own contract: the first segment of a call

`SinkSpec` asks for one call of the sink: from each entry with the precondition, the run gets to a stop or to the
return with the job's effect. No other claim makes a step in it. `Keep/SinkCall.lean` proves it. This file has the part
that changes the runtime's state, and facts of the call's memory and of its block.

- `claim_cold_lone`, `sinkAt0_lone`: the first segment by the program's own steps. A cold call runs `Once::call`, from
  its contract and that of `calloc`.
- `job_mapped`, `SinkAt2.mapped`: the job's bytes and the call's stack are data memory.
- `callRow_exists`: the call's row is the first row of a block of a window.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Statement.Keccak
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The first segment -/

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m : MachineData}

/-- **A cold call from the closure's entry to the cut after `Once::call`**, by the program's own steps with the call's
contract in place of the call as one step. The cut has the facts of the allocation (`Grown`). It stops only in `Full`,
as the initializer's closure does (`hcl`). `rt'` is a runtime with a stronger invariant, which the memory of the
entry has. -/
theorem claim_cold_lone {Full : MachineState → Prop} {rt' : Runtime} (hwk : Room.Weaker rt' rt) {kc ka ki Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (honce : OnceCallSpec rt' (Sc + Once.closureFrame))
    (hcl : ∀ n ≤ st.numLeaves, n < 2 ^ 63 → 0 < n → Once.ClosureAt rt' Sc σ0 n Full) (hinv : rt'.Inv σ0 m.dmem)
    (hw : Absorb.Whole st first xs fp) (hst : StackOk m S)
    (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hSc : OnceInit.initStack Sc + Absorb.fsz ≤ S) (hcold : ¬ OnceDone (word m.dmem (reg m .rdi)) m.dmem) :
    Eventually (step1 Host.exe) (fun s ↦ (AtStop s ∧ Full s) ∨
      (ClaimCut rt S Sc σ0 st np up ups fp done first xs ka ki m s ∧
        KeptCut (word m.dmem (reg m .rdi)) S σ0 m s.data.dmem ∧
        ∃ σ' b, Grown rt' σ0 σ' m s.data.dmem b ∧ merkleHeap (word m.dmem (reg m .rdi)) s.data.dmem = [b]))
      ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  refine (claim_to_once hpc hkc hpa hst hdm hdnw hpre hSc).step1.bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨m1, ht, hsm, ⟨hwarm, -⟩ | ⟨-, n, hl, hpi0, hc, hnle, hres⟩⟩
  · exact (hs.2 hw).elim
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
  refine (OnceInit.once_init_to (tr := step1 Host.exe) hpi hpi0 fun _ _ h ↦ Kraken.Effects.AllAcc.step1 h).bindR
    fun s hs ↦ ?_
  rcases hs with ⟨hn, -⟩ | ⟨-, a, hl, hret⟩
  · exact (hn rfl).elim
  -- the state at the call of `initialize` has the stronger invariant too
  have hpi1 : OnceInitPre rt' (OnceInit.initStack Sc) σ0 n none mi := by
    obtain ⟨⟨h1, -, h3⟩, h4⟩ := id hpi0
    exact ⟨⟨h1, rt'.inv_frame _ _ _ hinv fun q hq ↦ hmi q fun hs ↦
      h.1.2.2.2.1 q (by unfold scratchRet at hs ⊢; rwa [Sink.rspOf_tail ht]) hq, h3⟩, h4⟩
  have hz : reg mi .rsi ≠ 0 := by
    rw [hc.rsi]
    obtain ⟨h1, h2, -⟩ := h.1.1
    have h3 : Absorb.fsz = 16528 := rfl
    have h4 : 16528 ≤ (rspOf m1).toNat := by omega
    show rspOf m1 - BitVec.ofNat 64 16528 + BitVec.ofNat 64 24 ≠ 0
    generalize rspOf m1 = r at h2 h4 ⊢
    bv_omega
  obtain ⟨-, ⟨K, hNK, hK62⟩, -⟩ := Absorb.apre_b h
  have hn63 : n < 2 ^ 63 := Nat.lt_of_le_of_lt (hnle.trans (hNK ▸ Nat.pow_le_pow_right (by decide) hK62)) (by decide)
  refine (OnceInit.once_call_run honce (hcl n hnle hn63 hpi0.2.2.2.2.2.2.2.2.1) hz hpi1 a hl).monoR fun s' hs' ↦ ?_
  refine hs'.symm.imp_right fun hsE ↦ ?_
  have hs' : RetOf (OnceInit.CallRet rt Sc n σ0 mi) _ s' := ⟨hsE.1, hsE.2.1, hsE.2.2.weak hwk⟩
  refine ⟨⟨m1, ht, n, mi, hc, hpi0, .of_ret hpi0 a hret hs', hres⟩, ⟨hcold,
    fun q h1 h2 h3 h4 ↦ ?_⟩, ?_⟩
  · refine (callRet_same hpi0 a hs' (fun hs ↦ h1 (hsr q (Finish.callee_stack (Absorb.apre_rt h) hSc hc.rsp hs).1)) h2
      (by rw [hmi q h1]; exact h3) (by rw [hrdi]; exact h4)).trans (hmi q h1)
  obtain ⟨σ', f, hrt, hno, hlv, hol, hfr, hhole⟩ := OnceInit.callRet_live hpi1 a hsE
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
variable [Host] {rt : Runtime} {S Ss Sc Sx S0 : Nat} {P : Place} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **From boundary `0` to boundary `1` of a call alone**. A warm call makes no step, and a cold one stops only in
`Full`. The invariant is that of a runtime `rt'` with a stronger invariant than the start's. -/
theorem sinkAt0_lone {Full : MachineState → Prop} {rt' : Runtime} (hwk : Room.Weaker rt' rt) {kc ka ki : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (honce : OnceCallSpec rt' (Sc + Once.closureFrame))
    (h : P.Ok) (hRI : P.Image) (hcx : P.CtxOk cx 4)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData}
    {s : DataMem × (Claim → MLoc)} {σ : RtState}
    (hcl : ∀ n ≤ 2 ^ P.N, n < 2 ^ 63 → 0 < n → Once.ClosureAt rt' Sc σ n Full)
    (h0 : SinkAt0 rt Ss P cx a w c i m ⟨m, P.sink.entry⟩ s)
    (hI : LoneInv rt' Ss P.readJ P.readHeap σ σ m m.dmem)
    (hsees : SinkSees rt Ss (P.readJobP cx a) P.readJ P.readHeap
      (callRows cx P w i) σ m m.dmem) :
    Eventually (step1 Host.exe) (fun st₁ ↦ (SinkAt1 rt Ss Sc P cx a ka ki w c i m st₁
        (segTo cx P a w c i 0 s) ∧
      ∃ σ', LoneInv rt' Ss P.readJ P.readHeap σ σ' m st₁.data.dmem) ∨ (AtStop st₁ ∧ Full st₁))
      ⟨m, P.sink.entry⟩ := by
  by_cases ho : OnceDone P.hdr m.dmem
  · have e : segTo cx P a w c i 0 s = s :=
      samePRep_seg0 (J := P.readJ) readJ_header h0.rep ho (fun _ ↦ a) (winTask cx P w) c i
    exact .done _ (.inl ⟨by rw [e]; exact Or.inl ⟨h0, ho⟩, σ, hI⟩)
  obtain ⟨σ1, hp1⟩ := h0.callPre h hfa
  have hpre : Sink.SinkCallPre rt Ss P.sink (P.readJobP cx a) P.readJ
      P.readHeap σ cx.sh.b (callRow cx P w i) (callRows cx P w i) m :=
    sinkCallPre_sees hp1 hsees
  have hpre' := sinkCallPre_sub readHeap_sub hpre
  have hIm := claimImage_of_readP hRI hpre' (live_of_sees hsees)
  obtain ⟨d0, x, hRep, -, hA⟩ := apreW_of_sinkCallP h hcx hpre' hIm
  have hrdi : reg m .rdi = P.env := hpre.2.1
  have hword : word m.dmem (reg m .rdi) = P.hdr := by rw [hrdi]; exact hIm.env
  -- no flags at the entry, so the configuration is one with no flags
  have hpreK : Sink.SinkCallPre rt Ss P.sink (P.readJob cx a) P.readJ
      (merkleHeap P.hdr) σ cx.sh.b (callRow cx P w i) (callRows cx P w i) m := by
    obtain ⟨g1, g2, g3, g4, g5, g6, ⟨hxs, d1, y, hR, hy, hout⟩, g7⟩ := hpre'
    rcases hR with hR | hR
    · exact ⟨g1, g2, g3, g4, g5, g6, ⟨hxs, d1, y, hR, hy, hout⟩, g7⟩
    · exact absurd (pub_facts h.layout hR).1 ho
  have hnum : x.1.numLeaves = 2 ^ P.N := (repP_shape hRep).2.2.trans (by rw [hcx.hh])
  refine (claim_cold_lone hwk hpc (hpc.label (j := 0) rfl) hpa hpi honce (fun n hn ↦ hcl n (hnum ▸ hn))
    hI.runtime.1 (whole_of_sinkAt0 h hcx h0 hRep) hpre.1.1
    (by rw [hrdi]; exact hIm.envm) (by rw [hrdi]; exact h.envWrap) hA hSs
    (by rw [hword]; exact ho)).monoR fun s1 hs1 ↦ ?_
  rcases hs1 with hs1 | ⟨hc, hk, σ', b, hg, hb⟩
  · exact .inr hs1
  rw [hword] at hk hb
  obtain ⟨-, hM, -⟩ := claimCut_pstep h hcx hfa ⟨hrdi, hIm.env⟩ hpreK rfl hA h0.rep hc hk c
  refine .inl ⟨sinkAt1_of_cut h hRI hcx hfa h0 hsees hRep ⟨hc, hk, hM⟩, σ', hI.cold hg ?_ ?_⟩
  · have hn : merkleHeap P.hdr m.dmem = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun b' hb' ↦ ho (mem_merkleHeap_iff.mp hb').1
    show merkleHeap P.hdr s1.data.dmem ++ P.regions.tail =
      b :: (merkleHeap P.hdr m.dmem ++ P.regions.tail)
    simp only [hb, hn, List.singleton_append, List.nil_append]
  · intro q h1 h2 h3 h4
    refine hk.2 q h3 h2 h1 fun hq ↦ h4 ?_
    have hlt : (q - (P.hdr + BitVec.ofNat 64 mbFlagsPtr)).toNat < 20 := hq
    rw [eq_add_of_inRange hq, add_ofNat_add]
    exact readJ_header _ (by
      have e1 : mbFlagsPtr = 288 := rfl
      have e2 : mbBytes = 328 := rfl
      omega)

/-! ## A later segment -/

/-- **The job's bytes are data memory** in a memory that represents a state of the model. -/
theorem job_mapped (h : P.Ok)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i)) {M : DataMem}
    {s : DataMem × (Claim → MLoc)} (hrep : P.readPRep cx w M s) {q : BitVec 64}
    (hq : JobByte P.readJ P.readHeap M q) : (M.get? q).isSome := by
  have hL := h.layout
  rw [jobByte_readHeap] at hq
  rcases hq with hq | ⟨b, hb, hin⟩
  · obtain ⟨⟨hi, -⟩, d, hd, -, ha⟩ := hrep
    have hC := readHeap_composes h hfa
    have hs : (P.readJobP cx a).Same s.1 d := hC.symm d s.1 hd
    rw [ha _ (Or.inl hq)]
    exact hC.mapped _ _ (hC.invSame _ _ hs hi) hq
  · obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hb
    have hin : InRange (flagsPtr P.hdr M) (flagsLen P.hdr M) q := hin
    have hlt : (q - flagsPtr P.hdr M).toNat < cx.G0 := by
      rw [← (samePRep_flags hL hrep ho).2]; exact hin
    rw [eq_add_of_inRange hin]
    exact samePRep_mapped hL hrep ho hlt

/-! ## The stack at the boundaries -/

/-- The call's stack is data memory at boundary `2`: at the cleared memory it is, and the flag's byte is data memory. -/
theorem SinkAt2.mapped (h : P.Ok)
    {ka : Nat} {c : Claim}
    {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss P cx a ka w c i m st s)
    (ht : callRow cx P w i / 2 ^ cx.sh.b < cx.G0) {q : BitVec 64} (hq : scratchRet m Ss q) :
    (st.data.dmem.get? q).isSome := by
  obtain ⟨s₁, h0, -⟩ := h2.claimed
  obtain ⟨σ, hc, -⟩ := h0.call
  -- for each memory in place of the entry's, the stack that `StackOk` gives is data memory
  have hmap : ∀ D : DataMem, StackOk { m with dmem := D } Ss → (D.get? q).isSome := fun D hst ↦
    ProverAsm.Runtime.mapped_of_scratchRet (m := { m with dmem := D }) hst hq
  have hm := hmap _ hc.1.1
  rw [clearFlag_get] at hm
  by_cases hf : (q - (flagsPtr P.hdr st.data.dmem +
      BitVec.ofNat 64 (callRow cx P w i / 2 ^ cx.sh.b))).toNat < 1
  · rw [eq_of_sub_lt_one hf]
    exact samePRep_mapped h.layout h2.rep h2.once ht
  · rwa [ite_eq_right hf] at hm

/-! ## The call's block -/

/-- **The call's row is the first row of a block of a window**: the window `w` and the block `i` of the row `first`. -/
theorem callRow_exists (h : P.Ok) (hcx : P.CtxOk cx 4)
    {first : Nat} (hd : 2 ^ cx.sh.b ∣ first) :
    ∃ w i, i < 2 ^ (cx.sh.h - cx.sh.b - P.b) ∧ first = callRow cx P w i ∧
      winTask cx P w = 2 ^ (cx.sh.h - cx.sh.b - P.b) *
        (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - P.b)) := by
  have hw0 : 0 < 2 ^ (cx.sh.h - cx.sh.b - P.b) := Nat.two_pow_pos _
  have hwt : winTask cx P (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - P.b) + 1) =
      2 ^ (cx.sh.h - cx.sh.b - P.b) * (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - P.b)) :=
    congrArg (2 ^ (cx.sh.h - cx.sh.b - P.b) * ·)
      (Nat.add_sub_cancel (n := first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - P.b)) (m := 1))
  refine ⟨first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - P.b) + 1,
    first / 2 ^ cx.sh.b % 2 ^ (cx.sh.h - cx.sh.b - P.b), Nat.mod_lt _ hw0, ?_, hwt⟩
  have e := callRow_task h hcx (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - P.b) + 1)
    (first / 2 ^ cx.sh.b % 2 ^ (cx.sh.h - cx.sh.b - P.b))
  have hbb : cx.sh.b + P.b ≤ cx.sh.h := by rw [hcx.hb, hcx.hh]; exact h.kb
  have hwr : 2 ^ (P.N - P.b) = 2 ^ cx.sh.b * 2 ^ (cx.sh.h - cx.sh.b - P.b) := by
    rw [← hcx.hh, ← Nat.pow_add]; congr 1; omega
  have hd2 : 2 ^ cx.sh.b ∣ callRow cx P (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - P.b) + 1)
      (first / 2 ^ cx.sh.b % 2 ^ (cx.sh.h - cx.sh.b - P.b)) := by
    show 2 ^ cx.sh.b ∣ 2 ^ (P.N - P.b) * _ + _ * 2 ^ cx.sh.b
    rw [hwr, Nat.mul_assoc]
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
  have e2 : winTask cx P (first / 2 ^ cx.sh.b / 2 ^ (cx.sh.h - cx.sh.b - P.b) + 1) +
      first / 2 ^ cx.sh.b % 2 ^ (cx.sh.h - cx.sh.b - P.b) = first / 2 ^ cx.sh.b := by
    rw [hwt]; exact Nat.div_add_mod _ _
  exact (Nat.div_mul_cancel hd).symm.trans
    ((congrArg (· * 2 ^ cx.sh.b) (e.trans e2).symm).trans (Nat.div_mul_cancel hd2))

end

end

#guard_axioms claim_cold_lone
#guard_axioms sinkAt0_lone
#guard_axioms callRow_exists

end ProverAsm.Commit.X64.Keep
