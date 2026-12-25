module

public import ProverAsm.Runtime.FinishDrain
public import ProverX64V3Clmul.Pool.FinishCall.CntAfter
public import ProverX64V3Clmul.Pool.FinishCounts.Trampoline

/-!
# `finish`'s count pass in `segments::run`, from `L608` to `L731` (x86-64)

`counts_site`: from `L608` (`3849`), where the fixups' dispatch ends, under `CntSite`, the
contracts of `__rust_alloc`, the futex wake and `drain`, and the count pass's trampoline placed,
the machine stops or reaches `L731` (`4567`) with every pc's counts serial (`CountsEnd`): word `q`
of pc `j` holds entry `q` of `slotNew` of `L608`'s memory, modulo `2^32`.

The path: the head (`cnt_head`: `IN_TASK` cleared, the buffer allocated and filled), the chain
(`cnt_chain`), then the inline scan (`cnt_inline`) for fewer than `4097` pcs or one thread, or the
publication (`cnt_drain`), `drain` (`finishCounts_site_env` with `finishCountsTrampoline_spec`) and
the join (`counts_join`). No path writes a count but the scan or `drain`'s claims, so each count
holds at the pass's start what it held at `L608` (`slotNew_congr`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

section
variable [Host]

/-- **At `L731`** (`4567`) after the count pass, from `L608`'s memory `d`: RSP the frame, RAX
`IN_TASK`'s address, the direction flag clear, mapped memory kept, and word `q` of pc `j` entry `q`
of its serial counts (`slotNew`) from `d`, modulo `2^32`. -/
def CountsEnd (k : Nat) (R it tot : BitVec 64) (seg : Nat → BitVec 64) (L P : Nat) (d : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4567) ∧ reg st.data .rsp = R ∧ reg st.data .rax = it ∧
    st.data.df = false ∧ Kept d st.data.dmem ∧
    ∀ j < P, ∀ q < L + 1,
      WordAt st.data.dmem (countAddr tot seg j q) 4 ((slotNew tot seg L j d).getD q 0 % 2 ^ 32)

end

end

public section

/-- Pc `j`'s serial counts depend only on its words. -/
theorem slotNew_congr {tot : BitVec 64} {seg : Nat → BitVec 64} {K j : Nat} {d d' : DataMem}
    (h : ∀ q < K + 1, ∀ i < 4, d'.get? (countAddr tot seg j q + BitVec.ofNat 64 i) =
      d.get? (countAddr tot seg j q + BitVec.ofNat 64 i)) :
    slotNew tot seg K j d' = slotNew tot seg K j d := by
  have hw : ∀ q < K + 1, wordOf d' (countAddr tot seg j q) 4 = wordOf d (countAddr tot seg j q) 4 :=
    fun q hq ↦ wordOf_congr fun i hi ↦ h q hq i hi
  have hl : (List.range K).map (fun k ↦ wordOf d' (countAddr tot seg j (k + 1)) 4) =
      (List.range K).map (fun k ↦ wordOf d (countAddr tot seg j (k + 1)) 4) :=
    List.map_congr_left fun k hk ↦ hw (k + 1) (by simp only [List.mem_range] at hk; omega)
  simp only [slotNew, countSlotVals, hw 0 (by omega), hl]

/-- **A count after the pass**, from `CountsBytes`: word `q` of pc `j` its serial value modulo
`2^32`, where its bytes are outside `G`. -/
theorem CountsBytes.word {tot : BitVec 64} {seg : Nat → BitVec 64} {K P : Nat}
    {G : BitVec 64 → Prop} {d d' : DataMem} (h : CountsBytes tot seg K P G d d') {j q : Nat}
    (hj : j < P) (hq : q < K + 1) (hf : ∀ i < 4, ¬ G (countAddr tot seg j q + BitVec.ofNat 64 i)) :
    WordAt d' (countAddr tot seg j q) 4 ((slotNew tot seg K j d).getD q 0 % 2 ^ 32) := by
  refine wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ ?_
  have hk : (countAddr tot seg j q + BitVec.ofNat 64 i - countAddr tot seg j q).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [(h _ (hf i hi)).1 j hj q hq (by simp only [InRange]; rw [hk]; exact hi), hk,
    u32Byte_mod _ _ hi]

theorem kept_tasks {f : Nat → DataMem → DataMem} (hf : ∀ t d, Kept d (f t d)) :
    ∀ (l : List Nat) (d : DataMem), Kept d (l.foldl (fun d t ↦ f t d) d)
  | [], _ => fun _ h ↦ h
  | t :: l, d => fun p hp ↦ by
    rw [List.foldl_cons]
    exact kept_tasks hf l _ p (hf t d p hp)

/-- Byte `i` of pc `j`'s word `q` is pc `j`'s. -/
theorem slotReg_of {tot : BitVec 64} {seg : Nat → BitVec 64} {K j q i : Nat} (hq : q < K + 1)
    (hi : i < 4) : slotReg tot seg K j (countAddr tot seg j q + BitVec.ofNat 64 i) :=
  ⟨q, Nat.zero_le _, by omega, hq,
    show InRange (countAddr tot seg j q) 4 _ from inRange_add (by decide) hi⟩

section
variable [Host] {k : Nat}

/-- **`finish`'s count pass** (`L608` to `L731`): a stop, or every pc's counts serial (`CountsEnd`). -/
theorem counts_site (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S Sw Sd Sa : Nat}
    (halloc : RustAllocSpec rt Sa) (hwake : FutexWakeSpec Sw) {cell : BitVec 64} {off : Nat}
    (hdr : DrainSpecRaceFree rt Sd cell off) {kt : Nat}
    (htr : Placed Execute.FinishClosure2Closure0.code kt) (hS : 56 ≤ Sd)
    {R it base rs tot : BitVec 64} {seg : Nat → BitVec 64} {L P T w0 : Nat} {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines d)
    {st : MachineState} (hcg : CellsGot T tbs off)
    (hpc : st.pc = Host.addrOf (k + 3849)) (hd : st.data.dmem = d)
    (hrsp : reg st.data .rsp = R) (hrax : reg st.data .rax = it) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ CountsEnd k R it tot seg L P d st') st := by
  have hF := h.frame
  -- A count's bytes: mapped at `L608`, not the runtime's, off the stack and `IN_TASK`.
  have hfar : ∀ j < P, ∀ q < L + 1, ∀ i < 4,
      ¬ stk R S (countAddr tot seg j q + BitVec.ofNat 64 i) ∧
        ¬ InRange it 1 (countAddr tot seg j q + BitVec.ofNat 64 i) := fun j hj q hq i hi ↦
    ⟨(h.far _ (.inr (.inr ⟨j, hj, slotReg_of hq hi⟩))).1,
      (h.far _ (.inr (.inr ⟨j, hj, slotReg_of hq hi⟩))).2.1⟩
  refine Eventually.bind (cnt_head hp hdk halloc h hpc hd hrsp hrax hdf) fun s1 h1 ↦ ?_
  rcases h1 with hs | hc
  · exact .done _ (.inl hs)
  refine Eventually.bind (cnt_chain hp h hc) fun s2 ⟨hbr, hdf2, ho⟩ ↦ ?_
  set b := reg s1.data .rax
  have hkd2 : Kept d s2.data.dmem := fun q hq ↦ ho.kept q (hc.kept q hq)
  -- The counts at the chain's end as at `L608`.
  have hcnt2 : ∀ j < P, slotNew tot seg L j s2.data.dmem = slotNew tot seg L j d := fun j hj ↦
    slotNew_congr fun q hq i hi ↦ chain_keep hF h.sa hc ho (h.slotOk hj (slotReg_of hq hi)).1
      (h.slotOk hj (slotReg_of hq hi)).2 (hfar j hj q hq i hi).1 (hfar j hj q hq i hi).2
  rcases hbr with ⟨hpc2, -⟩ | ⟨hpc2, -, hT2⟩
  · -- The inline scan.
    refine (cnt_inline hp h hc hpc2 ho).mono fun s3 ⟨hpc3, hm3, hrsp3, hrax3, hdf3⟩ ↦
      .inr ⟨hpc3, hrsp3, hrax3, hdf3.trans hdf2, fun q hq ↦ ?_, fun j hj q hq ↦ ?_⟩
    · rw [hm3]
      exact kept_tasks (fun t d ↦ FinishCounts.kept_countsTask
        (C := cntLayout R tot b seg L P) h.cnt t d) _ _ q (hkd2 q hq)
    · have hb : CountsBytes tot seg L P (fun _ ↦ False) s2.data.dmem s3.data.dmem :=
        countsBytes_of_tasksRun h.cnt fun p _ ↦ by rw [hm3]
      rw [← hcnt2 j hj]
      exact CountsBytes.word hb hj hq fun _ _ h ↦ h
  · -- The publication, `drain` and the join.
    refine Eventually.bind (cnt_drain hp h hwake hc hpc2 hT2 hdf2 ho) fun s3 ⟨σ', p, wp, _, _, hcd⟩ ↦ ?_
    have hjob := FinishCounts.finishCountsTrampoline_spec (T := T) htr rt tbs off hS
      (cntLayout R tot b seg L P) h.cnt (cnt_scanOk h hc ho).1.nw (vtA cntVt) (fun _ _ ↦ True)
    have hdrain := finishCounts_site_env (C := cntLayout R tot b seg L P) hdr h.cnt hjob hcg
      (σ := σ') (lines := lines) (w0 := w0) s3.data hcd.pre
    have e3 : s3 = ⟨s3.data, Kraken.label! drainLabel⟩ := by rw [← hcd.pc]
    rw [← e3] at hdrain
    refine Eventually.bind hdrain fun s4 h4 ↦ ?_
    rcases h4 with ⟨hpc4, hrsp4, hpost, -⟩ | hs
    swap
    · exact .done _ (.inl hs)
    obtain ⟨m4, pc4⟩ := s4
    simp only at hpc4 hrsp4 hpost
    rw [hpc4, hcd.ret]
    refine (counts_join hp h hcd hT2 hpost hrsp4).mono
      fun s5 ⟨hpc5, hrsp5, hrax5, hdf5, hk5, hs5, _⟩ ↦ .inr ⟨hpc5, hrsp5, hrax5, hdf5,
        fun q hq ↦ hk5 q (hpost.2.1.2 q (hcd.kept q (hkd2 q hq))), fun j hj q hq ↦ ?_⟩
    have hrspm : rspOf s3.data = R - 8#64 := hcd.rsp
    have hw : WordAt m4.dmem (countAddr tot seg j q) 4
        ((slotNew tot seg L j s3.data.dmem).getD q 0 % 2 ^ 32) :=
      hpost.word hj hq fun i hi ↦ not_drainFrame hrspm hcd.rdi
      (hcd.pre.2.2.2.2.1 _ (.inl (.inr ⟨j, hj, slotReg_of hq hi⟩)))
      (hcd.kept _ (hkd2 _ (h.slotOk hj (slotReg_of hq hi)).1))
      (fun hw ↦ (hfar j hj q hq i hi).1 (wakeSt_stk hF h.sd hw))
      fun hc' ↦ hcd.ppCnt _ ⟨hT2, .inl (counter_pool hc')⟩ j hj (slotReg_of hq hi)
    have hcnt3 : slotNew tot seg L j s3.data.dmem = slotNew tot seg L j s2.data.dmem :=
      slotNew_congr fun q hq i hi ↦ hcd.same _ fun hc' ↦ hc'.elim (hfar j hj q hq i hi).1
        fun hc' ↦ hc'.elim (hfar j hj q hq i hi).2
          fun hpm ↦ hcd.ppCnt _ hpm j hj (slotReg_of hq hi)
    rw [hcnt3, hcnt2 j hj] at hw
    exact hw.of_agree fun i hi ↦ hs5 _ fun hin ↦
      hcd.ppCnt _ ⟨hT2, .inl hin⟩ j hj (slotReg_of hq hi)

end

end

end ProverX64V3Clmul.Pool.FinishCall
