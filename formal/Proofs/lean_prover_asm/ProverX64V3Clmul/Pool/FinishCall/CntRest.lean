module

public import ProverAsm.Runtime.FinishDrain
public import ProverX64V3Clmul.Pool.FinishCall.CntEnd
public import ProverX64V3Clmul.Pool.FinishCall.FixCnt

/-!
# `finish`'s count pass with its frame, from `L608` to `L731` (x86-64)

`counts_rest`: `counts_site` with what the rest of `finish` needs at `L731` (`CntOut`): the runtime
reached from `L608`'s (`RtReach`) and in memory with the scratches, memory changed only on the
stack, `IN_TASK`, the pool's memory, the memory the runtime could change at `L608` and the counts,
the frame's words `finOs` kept, the buffer's capacity `L` at `528` and its address at `536`, and with
an output the buffer a live block made of bytes the runtime could change at `L608`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

section
variable [Kraken.Labels]

/-- **The count pass's frame at `L731`**, memory `d'`, from `L608`'s `d`, the runtime at `σ` with
the scratches' lines `lines`, to `σ'` with `lines'`; the buffer at `b`. -/
abbrev CntOutAt (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (R : BitVec 64) (S : Nat)
    (it cell tot : BitVec 64) (seg : Nat → BitVec 64) (L P : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (d d' : DataMem) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (b : BitVec 64) : Prop :=
  RtReach T σ lines d σ' lines' d' ∧ RtAt rt σ' d' ∧
    TlsScratch σ' T tbs off lines' d' ∧
    SameOutside d d' (fun q ↦ FixG R S it T σ lines d q ∨ ∃ j < P, slotReg tot seg L j q) ∧
    FWords finOs R d d' ∧ WordAt d' (R + 528#64) 8 L ∧ WordAt d' (R + 536#64) 8 b.toNat ∧
    (L ≠ 0 → (b, 8 * L) ∈ σ'.live ∧ ∀ i < 8 * L, RtMem σ T lines d (b + BitVec.ofNat 64 i)) ∧
    (2 ≤ T → ∀ p wp, PPool cntVt S R it cell p wp T σ d → PoolAt p wp T d' ∧
      ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) ∧
    (L ≠ 0 → ∀ i < T, (b, 8 * L) ≠ lineBlock (lines' i))

/-- `CntOutAt` for some runtime state, lines and buffer. -/
def CntOut (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (R : BitVec 64) (S : Nat)
    (it cell tot : BitVec 64) (seg : Nat → BitVec 64) (L P : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (d d' : DataMem) : Prop :=
  ∃ σ' lines' b, CntOutAt rt T tbs off R S it cell tot seg L P σ lines d d' σ' lines' b

end

end

public section

theorem finOs_312 {o i : Nat} (ho : o ∈ finOs) (hi : i < 8) : o + i < 312 ∨ 320 ≤ o + i := by
  simp only [finOs, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem finOs_cntOs {o : Nat} (h : o ∈ finOs) : o ∈ cntOs := by
  simp only [finOs, cntOs, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  omega

section
variable [Host] {k : Nat}

/-- **`finish`'s count pass with its frame** (`L608` to `L731`): `counts_site`, and `CntOut`. -/
theorem counts_rest (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S Sw Sd Sa : Nat}
    (halloc : RustAllocSpec rt Sa) (hwake : FutexWakeSpec Sw) {cell : BitVec 64} {off : Nat}
    (hdr : DrainSpecRaceFree rt Sd cell off) {kt : Nat}
    (htr : Placed Execute.FinishClosure2Closure0.code kt) (hS : 56 ≤ Sd)
    {R it base rs tot : BitVec 64} {seg : Nat → BitVec 64} {L P T w0 : Nat} {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines d)
    {st : MachineState} (hcg : CellsGot T tbs off)
    (hpc : st.pc = Host.addrOf (k + 3849)) (hd : st.data.dmem = d)
    (hrsp : reg st.data .rsp = R) (hrax : reg st.data .rax = it) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (CountsEnd k R it tot seg L P d st' ∧
      CntOut rt T tbs off R S it cell tot seg L P σ lines d st'.data.dmem)) st := by
  have hF := h.frame
  have hLA : LiveApart σ d := h.rt.2.1
  have hlv : ∀ i < T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live := fun i hi h0 ↦ (h.tls i hi).2.1 h0
  have hitm : (d.get? it).isSome := by have := h.itm 0 (by decide); rwa [BitVec.add_zero] at this
  have hfar : ∀ j < P, ∀ q < L + 1, ∀ i < 4,
      ¬ stk R S (countAddr tot seg j q + BitVec.ofNat 64 i) ∧
        ¬ InRange it 1 (countAddr tot seg j q + BitVec.ofNat 64 i) := fun j hj q hq i hi ↦
    ⟨(h.far _ (.inr (.inr ⟨j, hj, slotReg_of hq hi⟩))).1,
      (h.far _ (.inr (.inr ⟨j, hj, slotReg_of hq hi⟩))).2.1⟩
  -- A byte that is a count: in `FixG ∨` the counts.
  have hfrS : ∀ o ∈ finOs, ∀ i < 8, stk R S (R + BitVec.ofNat 64 (o + i)) ∧ o + i < 2448 :=
    fun o ho i hi ↦ by
      have : o + i < 2448 := by rcases finOs_cases ho hi with h | h | h <;> omega
      exact ⟨frame_byte_stk hF this, this⟩
  have hnit : ∀ q, stk R S q → ¬ InRange it 1 q := fun q hq hi ↦ h.itLow (eq_of_inRange_one hi ▸ hq)
  refine Eventually.bind (cnt_head hp hdk halloc h hpc hd hrsp hrax hdf) fun s1 h1 ↦ ?_
  rcases h1 with hs | hc
  · exact .done _ (.inl hs)
  refine Eventually.bind (cnt_chain hp h hc) fun s2 ⟨hbr, hdf2, ho⟩ ↦ ?_
  set b := reg s1.data .rax with hb
  have hkd2 : Kept d s2.data.dmem := fun q hq ↦ ho.kept q (hc.kept q hq)
  -- Memory at the chain's end against `L608`'s.
  have hsame2 : SameOutside d s2.data.dmem (fun q ↦ FixG R S it T σ lines d q) := fun q hq ↦ by
    refine chain_keep hF h.sa hc ho ?_ (fun ho' ↦ hq (.inr (.inr (.inr (.inl ho')))))
      (fun h' ↦ hq (.inl h')) (fun h' ↦ hq (.inr (.inl h')))
    cases e : d.get? q with
    | some _ => rfl
    | none => exact absurd (.inr (.inr (.inr (.inr (.inl (by rw [e]; rfl)))))) hq
  -- The frame's words at the chain's end.
  have hfw2 : FWords finOs R d s2.data.dmem := by
    intro o hoo i hi
    obtain ⟨hst, hlt⟩ := hfrS o hoo i hi
    have hhead := (hc.same _ (h.lowOk _ hst).1 (h.lowOk _ hst).2 (hnit _ hst)
      (not_wakeSt_off hF h.sa hlt) (by
        rcases finOs_312 hoo hi with h' | h'
        · exact hF.not_win_lt (lo := 312) (n := 8) (by decide) h'
        · exact hF.not_win (lo := 312) (n := 8) h' hlt)).2
    refine Eq.trans ?_ hhead
    rcases finOs_cases hoo hi with h' | h' | h'
    · exact ho.same _ fun hw ↦ hw.elim (fun hw ↦ hw.elim (hF.not_win_lt (lo := 80) (n := 8) (by decide) h')
        (hF.not_win_lt (lo := 448) (n := 600) (by decide) (by omega))) (hnit _ hst)
    · exact ho.same _ fun hw ↦ hw.elim (fun hw ↦ hw.elim (hF.not_win (lo := 80) (n := 8) h'.1 hlt)
        (hF.not_win_lt (lo := 448) (n := 600) (by decide) h'.2)) (hnit _ hst)
    · exact ho.rm _ (rm_of h'.1 h'.2)
  have hbuf2 : WordAt s2.data.dmem (R + 536#64) 8 b.toNat := by
    have := ho.env.buf
    simp only [cntLayout] at this
    rwa [BitVec.add_assoc, show (528#64 : BitVec 64) + 8#64 = 536#64 from rfl] at this
  -- The runtime after the allocation `σ1`: reached, the buffer its new block.
  have hal : ∀ σ1 d1, AllocOut rt Sa R it σ σ1 b L d d1 →
      RtReach T σ lines d σ1 lines s2.data.dmem ∧
      (L ≠ 0 → (b, 8 * L) ∈ σ1.live ∧ ∀ i < 8 * L, RtMem σ T lines d (b + BitVec.ofNat 64 i)) :=
    fun σ1 d1 ha ↦ ⟨RtReach.of_alloc ha hkd2, fun hL ↦ by
      rcases ha.blk with h0 | ⟨hl, -, hbb⟩
      · exact absurd h0 hL
      · exact ⟨hl, fun i hi ↦ (hbb i hi).1.elim .inl fun h' ↦ .inr (.inl h')⟩⟩
  -- The counts at the chain's end as at `L608`.
  have hcnt2 : ∀ j < P, slotNew tot seg L j s2.data.dmem = slotNew tot seg L j d := fun j hj ↦
    slotNew_congr fun q hq i hi ↦ chain_keep hF h.sa hc ho (h.slotOk hj (slotReg_of hq hi)).1
      (h.slotOk hj (slotReg_of hq hi)).2 (hfar j hj q hq i hi).1 (hfar j hj q hq i hi).2
  obtain ⟨-, -, -, -, -, σ1, d1, ha, hcp⟩ := id hc
  obtain ⟨hr1, hbl1⟩ := hal σ1 d1 ha
  have hrt2 : RtAt rt σ1 s2.data.dmem := chain_rt h ha hcp ho
  -- The workers' cells at the chain's end.
  have htls2 : TlsScratch σ1 T tbs off lines s2.data.dmem := by
    refine TlsScratch.alloc ha h.tls hkd2 fun i hi q hq ↦ ?_
    obtain ⟨hsc, -, -, hown⟩ := h.tls i hi
    have hm := hsc.2.2.2.2.2.2.2.2.1 _ hq
    rw [addr_of_sub'] at hm
    exact chain_keep hF h.sa hc ho hm (hown q hq).1 (fun hs ↦ (h.rtOff q (.inl hs)).2.2 i hi (.inl hq))
      fun hit ↦ (h.rtOff q (.inr (.inl hit))).2.2 i hi (.inl hq)
  -- A count's byte is off the runtime's state.
  have hslotOff : ∀ q, (∃ j < P, slotReg tot seg L j q) → OffRt σ1 T tbs off lines q :=
    fun q ⟨j, hj, hr⟩ ↦ hr1.offRt (h.rtOff q (.inr (.inr (.inr (.inr ⟨j, hj, hr⟩))))) (h.slotOk hj hr).1
  rcases hbr with ⟨hpc2, -⟩ | ⟨hpc2, -, hT2⟩
  · -- The inline scan.
    refine (cnt_inline hp h hc hpc2 ho).mono fun s3 ⟨hpc3, hm3, hrsp3, hrax3, hdf3⟩ ↦ .inr ⟨⟨hpc3, hrsp3,
      hrax3, hdf3.trans hdf2, fun q hq ↦ ?_, fun j hj q hq ↦ ?_⟩, ?_⟩
    · rw [hm3]
      exact kept_tasks (fun t d ↦ FinishCounts.kept_countsTask
        (C := cntLayout R tot b seg L P) h.cnt t d) _ _ q (hkd2 q hq)
    · have hb' : CountsBytes tot seg L P (fun _ ↦ False) s2.data.dmem s3.data.dmem :=
        countsBytes_of_tasksRun h.cnt fun p _ ↦ by rw [hm3]
      rw [← hcnt2 j hj]
      exact CountsBytes.word hb' hj hq fun _ _ h ↦ h
    have hb' : CountsBytes tot seg L P (fun _ ↦ False) s2.data.dmem s3.data.dmem :=
      countsBytes_of_tasksRun h.cnt fun p _ ↦ by rw [hm3]
    have hs3 : SameOutside s2.data.dmem s3.data.dmem (fun q ↦ ∃ j < P, slotReg tot seg L j q) :=
      fun q hq ↦ (hb' q id).2 fun j hj hr ↦ hq ⟨j, hj, hr⟩
    have hk3 : Kept s2.data.dmem s3.data.dmem := fun q hq ↦ by
      rw [hm3]
      exact kept_tasks (fun t d ↦ FinishCounts.kept_countsTask
        (C := cntLayout R tot b seg L P) h.cnt t d) _ _ q hq
    have hfr3 : ∀ q, stk R S q → s3.data.dmem.get? q = s2.data.dmem.get? q := fun q hq ↦
      hs3 q fun ⟨j, hj, hr⟩ ↦ h.frameCnt q hq j hj hr
    have hwk : ∀ {o v : Nat}, o + 8 ≤ 2448 → WordAt s2.data.dmem (R + BitVec.ofNat 64 o) 8 v →
        WordAt s3.data.dmem (R + BitVec.ofNat 64 o) 8 v := fun ho' hw ↦ hw.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add_ofNat]; exact hfr3 _ (frame_byte_stk hF (by omega))
    refine ⟨σ1, lines, b, hr1.trans (RtReach.of_kept hk3) hLA hlv,
      RtAt.of_same hrt2 hk3 hs3 (fun q hq ↦ (hslotOff q hq).1)
        (fun l hl i hi hq ↦ (hslotOff _ hq).2.1 l hl i hi (by simp [InRange])),
      TlsScratch.of_off htls2 hk3 hs3 hslotOff,
      fun q hq ↦ (hs3 q fun h' ↦ hq (.inr h')).trans (hsame2 q fun h' ↦ hq (.inl h')),
      hfw2.trans fun o hoo i hi ↦ hfr3 _ (hfrS o hoo i hi).1, hwk (o := 528) (by decide) ho.cap,
      hwk (o := 536) (by decide) hbuf2, hbl1, fun hT p' wp' hpp' ↦ ?_, fun hL i hi e ↦ ?_⟩
    · -- The pool: the chain and the counts leave its memory and the statics.
      obtain ⟨p0, wp0, hpp0, -, hppFar0⟩ := h.pool hT
      obtain ⟨e1, e2⟩ := poolAt_unique hpp'.pre.pool hpp0.pre.pool
      rw [e1, e2]
      have hpm : ∀ q, PoolMem p0 wp0 T d q → s3.data.dmem.get? q = d.get? q := fun q hq ↦
        (hs3 q fun ⟨j, hj, hr⟩ ↦ hppFar0 q (.inr (.inr ⟨j, hj, hr⟩)) hq).trans
          (chain_keep hF h.sa hc ho (PoolAt.memMapped hpp0.pre.pool hq) (hpp0.pre.own q hq)
            (hpp0.lowPool q hq) fun hi ↦ hpp0.pre.itApart (by rw [← eq_of_inRange_one hi]; exact hq))
      have hst : ∀ q, Statics q → s3.data.dmem.get? q = d.get? q := fun q hq ↦
        (hs3 q fun ⟨j, hj, hr⟩ ↦ h.statCnt q hq j hj hr).trans
          (chain_keep hF h.sa hc ho (statics_mapped h.topo hpp0.pre.pool hq) (h.statOff q hq).1
            (h.statLow q hq) fun hi ↦ h.itStatics (eq_of_inRange_one hi ▸ hq))
      exact ⟨ProverX64V3Clmul.Trace.Append.PoolAt.of_agree hpp0.pre.pool (fun q hq ↦ hk3 q (hkd2 q hq))
        (fun q hq ↦ hpm q ⟨hT, .inl hq⟩) (fun q hq ↦ hpm q ⟨hT, .inr (.inl hq)⟩) hst,
        fun q hq ↦ hpm q ⟨hT, .inr (.inl hq)⟩⟩
    · -- The buffer is no scratch's line: its bytes are off the scratches.
      have hpos : 0 < 8 * L := by omega
      have hoff := ha.bufOff h.tls h.rt.2.1 (q := b) (inRange_first (b := (b, 8 * L)) hpos)
      exact hoff.2.2 i hi (.inr (by rw [← e]; exact inRange_first (b := (b, 8 * L)) hpos))
  · -- The publication, `drain` and the join.
    refine Eventually.bind (cnt_drain hp h hwake hc hpc2 hT2 hdf2 ho)
      fun s3 ⟨σ1', p, wp, ⟨d1', ha'⟩, hpp0, hcd⟩ ↦ ?_
    obtain ⟨hr1', hbl1'⟩ := hal σ1' d1' ha'
    have hjob := FinishCounts.finishCountsTrampoline_spec (T := T) htr rt tbs off hS
      (cntLayout R tot b seg L P) h.cnt (cnt_scanOk h hc ho).1.nw (vtA cntVt) (fun _ _ ↦ True)
    have hdrain := finishCounts_site_env (C := cntLayout R tot b seg L P) hdr h.cnt hjob hcg
      (σ := σ1') (lines := lines) (w0 := w0) s3.data hcd.pre
    have e3 : s3 = ⟨s3.data, Kraken.label! drainLabel⟩ := by rw [← hcd.pc]
    rw [← e3] at hdrain
    refine Eventually.bind hdrain fun s4 h4 ↦ ?_
    rcases h4 with ⟨hpc4, hrsp4, hpost, σ'', lines'', hstep⟩ | hs
    swap
    · exact .done _ (.inl hs)
    obtain ⟨m4, pc4⟩ := s4
    simp only at hpc4 hrsp4 hpost hstep
    rw [hpc4, hcd.ret]
    have hrspm : rspOf s3.data = R - 8#64 := hcd.rsp
    have hk34 : Kept s3.data.dmem m4.dmem := hpost.2.1.2
    -- The runtime from `drain`'s call.
    have rB : RtReach T σ1' lines s3.data.dmem σ'' lines'' m4.dmem := RtReach.of_rtStep hstep hk34
    have hpM : ∀ q, PoolMem p wp T s2.data.dmem q → (s2.data.dmem.get? q).isSome := fun q hq ↦
      PoolAt.memMapped hcd.pp.pre.pool hq
    have hpoolOff : ∀ q, InRange p poolBytes q → OffRt σ'' T tbs off lines'' q := fun q hq ↦
      rB.offRt (hcd.ppOff q ⟨hT2, .inl hq⟩) (hcd.kept q (hpM q ⟨hT2, .inl hq⟩))
    -- A frame byte `drain` keeps.
    have keepF : ∀ {o : Nat}, o < 2448 →
        m4.dmem.get? (R + BitVec.ofNat 64 o) = s3.data.dmem.get? (R + BitVec.ofNat 64 o) := fun {o} ho' ↦ by
      have hs := frame_byte_stk hF ho'
      exact (hpost.1 _ (not_drainFrame hrspm hcd.rdi (hcd.stkOff _ hs).1 (hcd.kept _ (hcd.stkOff _ hs).2)
        (not_wakeSt_off hF h.sd ho') fun hc' ↦ hcd.pp.lowPool _ ⟨hT2, .inl (counter_pool hc')⟩ hs)).2
        (h.frameCnt _ hs)
    -- The pool's memory at the chain's end is `L608`'s.
    have harr2 : ∀ q, InRange wp (workerBytes * T) q → s2.data.dmem.get? q = d.get? q := fun q hq ↦
      chain_keep hF h.sa hc ho (PoolAt.memMapped hpp0.pre.pool ⟨hT2, .inr (.inl hq)⟩)
        (hpp0.pre.own q ⟨hT2, .inr (.inl hq)⟩)
        (hpp0.lowPool q ⟨hT2, .inr (.inl hq)⟩) fun hi ↦
          hpp0.pre.itApart (by rw [← eq_of_inRange_one hi]; exact ⟨hT2, .inr (.inl hq)⟩)
    have hiff : ∀ q, PoolMem p wp T s2.data.dmem q ↔ PoolMem p wp T d q := poolMem_congr harr2
    refine (counts_join hp h hcd hT2 hpost hrsp4).mono
      fun s5 ⟨hpc5, hrsp5, hrax5, hdf5, hk5, hs5, hpa5⟩ ↦ .inr ⟨⟨hpc5, hrsp5, hrax5, hdf5,
        fun q hq ↦ hk5 q (hpost.2.1.2 q (hcd.kept q (hkd2 q hq))), fun j hj q hq ↦ ?_⟩, ?_⟩
    · have hw : WordAt m4.dmem (countAddr tot seg j q) 4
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
    -- The frame at `L731`.
    have hfr5 : ∀ {o : Nat}, o < 2448 →
        s5.data.dmem.get? (R + BitVec.ofNat 64 o) = s3.data.dmem.get? (R + BitVec.ofNat 64 o) :=
      fun {o} ho' ↦ (hs5 _ fun hin ↦ hcd.pp.lowPool _ ⟨hT2, .inl hin⟩ (frame_byte_stk hF ho')).trans (keepF ho')
    have hfw35 : FWords cntOs R s2.data.dmem s5.data.dmem := hcd.fw.trans fun o ho i hi ↦ hfr5 (by
      simp only [cntOs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    -- `σ''`: the buffer still live.
    have hbl5 : L ≠ 0 → (b, 8 * L) ∈ σ''.live ∧ ∀ i < 8 * L, RtMem σ T lines d (b + BitVec.ofNat 64 i) := by
      intro hL
      obtain ⟨hlb, hbm⟩ := hbl1' hL
      refine ⟨rB.keep _ hlb (show 0 < 8 * L by omega) fun i hi e ↦ ?_, hbm⟩
      have hoff := ha'.bufOff h.tls h.rt.2.1 (q := b) (inRange_first (b := (b, 8 * L)) (show 0 < 8 * L by omega))
      refine hoff.2.2 i hi (.inr ?_)
      rw [← e]
      exact inRange_first (b := (b, 8 * L)) (show 0 < 8 * L by omega)
    have hk5' : Kept m4.dmem s5.data.dmem := hk5
    have hmem : ∀ q, ¬ (FixG R S it T σ lines d q ∨ ∃ j < P, slotReg tot seg L j q) →
        s5.data.dmem.get? q = d.get? q := by
      intro q hq
      have hqs : ¬ stk R S q := fun h' ↦ hq (.inl (.inl h'))
      have hqi : ¬ InRange it 1 q := fun h' ↦ hq (.inl (.inr (.inl h')))
      have hqp : ¬ (2 ≤ T ∧ ∃ p wp, PoolAt p wp T d ∧ PoolMem p wp T d q) := fun h' ↦
        hq (.inl (.inr (.inr (.inl h'))))
      have hqr : ¬ RtMem σ T lines d q := fun h' ↦ hq (.inl (.inr (.inr (.inr h'))))
      have hqc : ¬ ∃ j < P, slotReg tot seg L j q := fun h' ↦ hq (.inr h')
      have hnp : ¬ InRange p poolBytes q := fun hin ↦
        hqp ⟨hT2, p, wp, hpp0.pre.pool, hT2, .inl hin⟩
      have hnpm : ¬ PoolMem p wp T s2.data.dmem q := fun hpm ↦
        hqp ⟨hT2, p, wp, hpp0.pre.pool, (hiff q).mp hpm⟩
      have hr0 : RtReach T σ lines d σ1' lines s3.data.dmem := hr1'.trans (RtReach.of_kept hcd.kept) hLA hlv
      rw [hs5 q hnp]
      have hm4 : m4.dmem.get? q = s3.data.dmem.get? q := by
        refine (hpost.1 q ?_).2 fun j hj hr ↦ hqc ⟨j, hj, hr⟩
        rintro (hsc | hc' | hrm)
        · exact hqs (wakeSt_stk hF h.sd (scratch_wakeSt hrspm hsc))
        · rw [hcd.rdi] at hc'; exact hnp (counter_pool hc')
        · exact hqr (hr0.rtMem hrm)
      rw [hm4, hcd.same q fun h' ↦ h'.elim hqs fun h' ↦ h'.elim hqi hnpm]
      exact hsame2 q fun h' ↦ hq (.inl h')
    refine ⟨σ'', lines'', b, ((hr1'.trans (RtReach.of_kept hcd.kept) hLA hlv).trans rB hLA hlv).trans
      (RtReach.of_kept hk5') hLA hlv,
      RtAt.of_same hstep.1 hk5' hs5 (fun q hq ↦ (hpoolOff q hq).1)
        (fun l hl i hi hq ↦ hcd.pp.pre.got l hl i hi ⟨hT2, .inl hq⟩),
      TlsScratch.of_off hstep.2.1 hk5' hs5 hpoolOff, hmem,
      hfw2.trans (hfw35.mono fun o ho ↦ finOs_cntOs ho), hfw35.word (o := 528) (by decide) ho.cap,
      hfw35.word (o := 536) (by decide) hbuf2, hbl5, fun hT p' wp' hpp' ↦ ?_, fun hL i hi e ↦ ?_⟩
    · -- The pool: between two dispatches again, the workers' array kept.
      obtain ⟨p0, wp0, hppX, hppOff0, hppFar0⟩ := h.pool hT
      obtain ⟨e1, e2⟩ := poolAt_unique hpp'.pre.pool hpp0.pre.pool
      obtain ⟨e3, e4⟩ := poolAt_unique hppX.pre.pool hpp0.pre.pool
      rw [e3, e4] at hppOff0 hppFar0
      rw [e1, e2]
      refine ⟨hpa5, fun q hq ↦ ?_⟩
      have hpm : PoolMem p wp T d q := ⟨hT2, .inr (.inl hq)⟩
      have hnp : ¬ InRange p poolBytes q :=
        not_inRange_of_apart hpp0.pre.workers (PoolAt.bytes hpp0.pre.pool).2 (PoolAt.array hpp0.pre.pool).2 hq
      have hr0 : RtReach T σ lines d σ1' lines s3.data.dmem :=
        hr1'.trans (RtReach.of_kept hcd.kept) hLA hlv
      rw [hs5 q hnp]
      have hm4 : m4.dmem.get? q = s3.data.dmem.get? q := by
        refine (hpost.1 q ?_).2 fun j hj hr ↦ hppFar0 q (.inr (.inr ⟨j, hj, hr⟩)) hpm
        rintro (hsc | hc' | hrm)
        · exact hpp0.lowPool q hpm (wakeSt_stk hF h.sd (scratch_wakeSt hrspm hsc))
        · rw [hcd.rdi] at hc'; exact hnp (counter_pool hc')
        · exact not_rtMem (hppOff0 q hpm) (PoolAt.memMapped hpp0.pre.pool hpm) (hr0.rtMem hrm)
      rw [hm4, hcd.arr q hq]
      exact harr2 q hq
    · -- The buffer is no new line: a line comes from the runtime's memory at `drain`'s call.
      have hpos : 0 < 8 * L := by omega
      have hoff := ha'.bufOff h.tls h.rt.2.1 (q := b) (inRange_first (b := (b, 8 * L)) hpos)
      have hin : InRange (lineBlock (lines'' i)).1 (lineBlock (lines'' i)).2 b := by
        rw [← e]; exact inRange_first (b := (b, 8 * L)) hpos
      have hm : (s3.data.dmem.get? b).isSome := by
        have := (hcd.pre.2.2.1.2.1.2.2 _ (hbl1' hL).1).1 0 hpos
        rwa [BitVec.add_zero] at this
      exact not_rtMem hoff hm (rB.newLines i hi b hin)

end

end

end ProverX64V3Clmul.Pool.FinishCall
