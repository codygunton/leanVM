module

public import ProverX64V3Clmul.Ntt.Transform.ValHoSink

/-!
# Across a dispatch of a job that calls the sink, at any of `transform`'s sites

The hand-over's end (`ValHoEnd`, `ValHoSink`) states its lemmas at the hand-over's site `hoK`. The deep pass, when the
plan fuses rows, dispatches a job with the same effect from its own site `dpK`. This file states them for a site `K`
whose frame is `transform`'s (`K.fsz = 640`), from the heap's place at the head only (`Call.SinkHd`). The hand-over's
are the instances at `hoK`; that file belongs to lane A and is unchanged here.

- `Call.sk_notPub`, `Call.sk_pubJH`, `Call.sk_heapHead`, `Call.sk_mJH`: the publication keeps the sink's bytes and the
  heap's blocks, which the head holds as the entry's memory up to `Same` does;
- `Call.sk_dispatchRt`: the dispatch is a call that dispatches;
- `callRun_inv`, `Call.hoEff_inv`: the sink's calls on the window's blocks keep its invariant;
- `Call.sk_doneDrain`: after it, the window's blocks are handed to the sink, and the sink's bytes are those of a memory
  with its invariant;
- `Call.sk_keep`: a byte of `transform`'s arguments off the sink's, the heap's and `Fresh`'s bytes is kept.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host] {c : Call}

omit [Host] in
/-- **The sink's calls keep its invariant**, on distinct aligned blocks each not done, fitting and with its `Pre` at the
start (`callPre_of_steps`' hypotheses). -/
theorem callRun_inv {j : SinkJob} (hst : j.Steps) {k : Nat} (F : Nat → Nat) (X : Nat → List K) :
    ∀ (is : List Nat) (d : DataMem), (is.map F).Nodup → j.Inv d →
      (∀ i ∈ is, 2 ^ k ∣ F i ∧ ¬ j.Done d (F i) ∧ j.Fits k (F i) (X i).length d ∧ j.Pre (F i) (X i) d) →
      j.Inv (callRun j F X is d)
  | [], _, _, hinv, _ => hinv
  | i :: is, d, hnd, hinv, hr => by
    obtain ⟨hk, hnd0, hfit, hpre⟩ := hr i List.mem_cons_self
    obtain ⟨hinv', -, hoth⟩ := hst k (F i) (X i) d hk hinv hpre hnd0 hfit
    have hnd' := List.nodup_cons.mp hnd
    refine callRun_inv hst (k := k) F X is _ hnd'.2 hinv' fun i' hi' ↦ ?_
    obtain ⟨hk', hd', hf', hp'⟩ := hr i' (List.mem_cons_of_mem _ hi')
    have hne : F i' ≠ F i := fun he ↦ hnd'.1 (he ▸ List.mem_map_of_mem hi')
    obtain ⟨a, b, c⟩ := hoth (F i') (X i') hk' hne
    exact ⟨hk', a hd', b _ hf', c hp'⟩

omit [Host] in
/-- **The claims' effects on the window's blocks keep the sink's invariant**, in any order of a tiling of the window's
tasks, from memory ready for the window. -/
theorem Call.hoEff_inv (hst : c.j.Steps) {m : DataMem} (hready : c.preS m)
    (hfit : ∀ i < c.a.windowRows / 2 ^ c.kL, c.j.Fits c.kL (c.blkF i) (2 ^ c.kL * c.a.numNtts) m)
    (hdvd : 2 ^ c.kL ∣ c.a.firstRow) {cs π : List Claim} (ht : Tiles c.T 0 (c.a.windowRows / 2 ^ c.kL) cs)
    (hp : π.Perm cs) : c.j.Inv (runClaims c.hoEff π m) := by
  set X : Nat → List K := fun i ↦ blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.blkF i) with hX
  have hperm := tiles_tasks_perm ht hp
  have hrun : runClaims c.hoEff π m = callRun c.j c.blkF X (π.flatMap tasksOf) m := runClaims_claimEff _ π m
  obtain ⟨hinv, hnd, hpre⟩ := hready
  rw [hrun]
  refine callRun_inv hst (k := c.kL) c.blkF X _ m (nodup_blocks (hperm.nodup_iff.mpr List.nodup_range)) hinv
    fun i hi ↦ ?_
  have hi' : i < c.a.windowRows / 2 ^ c.kL := List.mem_range.mp (hperm.mem_iff.mp hi)
  have hlt := mul_lt_of_lt_div' hi'
  refine ⟨Nat.dvd_add hdvd (Nat.dvd_mul_left _ _), hnd _ (Nat.le_add_right _ _) (by unfold Call.blkF; omega), ?_,
    hpre i hi'⟩
  have hl : (X i).length = 2 ^ c.kL * c.a.numNtts := by simp [hX, blockRows]
  rw [hl]
  exact hfit i hi'

/-- **The heap's place at a dispatch's head** `d`: its blocks off `transform`'s stack, `IN_TASK`, the bytes a dispatch
reads, `transform`'s arguments' regions and the window. -/
structure Call.SinkHd (c : Call) (d : MachineData) : Prop where
  heapOff : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q →
    ¬ scratchRet c.m0 c.S q ∧ q ≠ c.itA ∧ ¬ c.Rd0 q
  heapArg : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q → ¬ c.ArgR q
  heapWin : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q →
    ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q

/-- **The call's memory `m` is the head's `d` after the publication** (`DispEff`'s first part). -/
def Call.PubMem (c : Call) (K : DispSite) (w0 : Nat) (d m : MachineData) : Prop :=
  SameOutside d.dmem m.dmem (PubSet K (c.kctx w0) d) ∧
    (∀ q, ¬ DispW K (c.kctx w0) d q → InRange (c.kctx w0).base K.fsz q → m.dmem.get? q = d.dmem.get? q) ∧
    Kept d.dmem m.dmem

/-- **The run of a job that calls the sink on the window's blocks**, on either path: the claims' effects on the
finished rows (`Call.hoEff`) in some order up to the sink's `Same`, off the call's own bytes. -/
def Call.SinkRun (c : Call) (K : DispSite) (σ : RtState) (l : Nat → BitVec 64 × Nat) (σ' : RtState)
    (l' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  JobValOld c.T (c.a.windowRows / 2 ^ c.kL) c.hoEff c.j.Same
    (fun _ q ↦ K.Stk (c.kctx 0) q ∨ (2 ≤ c.T ∧ (InRange c.pool poolBytes q ∨ LateFree c.σ c.wp c.T c.sc.tbs q))) c.cellsF c.sc.tbs
    c.sc.off c.H σ l σ' l' m m'

/-- **A byte off `transform`'s stack, `IN_TASK` and the pool's memory is none the publication or the join
touch** (`PubSet`). -/
theorem Call.sk_notPub {K : DispSite} {w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 : MachineData}
    (hI : HeadInv K (c.kctx w0) σc lines d0) (hStk : c.KitStk K (c.kctx w0) d0) {q : BitVec 64}
    (hsr : ¬ scratchRet c.m0 c.S q) (hit : q ≠ c.itA) (hpm : ¬ PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q) :
    ¬ PubSet K (c.kctx w0) d0 q := by
  rintro (h1 | h1 | ⟨-, h1⟩ | h1)
  · exact hit h1
  · exact hsr (hStk.ret (hI.fr.frame_stk h1))
  · exact hpm (.inl h1)
  · exact hsr (hStk.ret (hI.fr.out_stack h1).1)

/-- **The publication leaves the sink's bytes and the heap's blocks**, so the heap at the sink's dispatch's call is the
head's (`HeapReads`). -/
theorem Call.sk_pubJH {K : DispSite} (h : Pre c) {w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
    {d0 m : MachineData} (hH : c.SinkHd d0) (hD : DispatchRt c.rt c.σ σc c.pool c.wp c.cell c.T c.sc [] lines c.m0 d0)
    (hI : HeadInv K (c.kctx w0) σc lines d0) (hStk : c.KitStk K (c.kctx w0) d0)
    (hs1 : SameOutside d0.dmem m.dmem (PubSet K (c.kctx w0) d0)) :
    (∀ q, c.J q → m.dmem.get? q = d0.dmem.get? q) ∧
      (∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem q → m.dmem.get? q = d0.dmem.get? q) ∧
      c.H d0.dmem = c.H m.dmem := by
  obtain ⟨-, -, -, -, -, hsJ, hW, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hDRJ, -⟩ := h.pre
  have pm : ∀ q, PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q → c.Rd0 q := fun q h1 ↦ (hD.poolLate h1).work
  have pubJ : ∀ q, c.J q → m.dmem.get? q = d0.dmem.get? q := fun q hJ ↦ by
    have hit : q ≠ c.itA := fun he ↦ hW q ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)), by rw [he]; exact ProverX64V3Clmul.DispKit.inRange_self _⟩ hJ
    exact hs1 q (c.sk_notPub hI hStk (fun h1 ↦ hsJ q h1 hJ) hit fun h1 ↦ hDRJ q ((pm q h1).imp_right .inl) hJ)
  have pubH : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem q → m.dmem.get? q = d0.dmem.get? q :=
    fun q hq ↦ let ⟨n1, n2, n3⟩ := hH.heapOff q hq; hs1 q (c.sk_notPub hI hStk n1 n2 fun h1 ↦ n3 (pm q h1))
  exact ⟨pubJ, pubH, h.heapReads _ _ fun p hp ↦
    (hp.elim (pubJ p) fun ⟨b, hb, hin⟩ ↦ pubH p ⟨b, hb, hin⟩).symm⟩

/-- The heap at the sink's dispatch's call is the head's (`Call.sk_pubJH`). -/
theorem Call.sk_heapHead {K : DispSite} (h : Pre c) {w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
    {d0 m : MachineData} (hH : c.SinkHd d0)
    (hD : DispatchRt c.rt c.σ σc c.pool c.wp c.cell c.T c.sc [] lines c.m0 d0)
    (hI : HeadInv K (c.kctx w0) σc lines d0) (hStk : c.KitStk K (c.kctx w0) d0)
    (hs1 : SameOutside d0.dmem m.dmem (PubSet K (c.kctx w0) d0)) : c.H d0.dmem = c.H m.dmem :=
  (c.sk_pubJH h hH hD hI hStk hs1).2.2

/-- **At the sink's dispatch's call, the sink's bytes and the heap's blocks are as in the head's `DoneAt`'s memory
`e0`** (`Call.ho_model`'s `hm`): the publication leaves them (`Call.sk_notPub`), the head holds `e0`'s there (off
what code that dispatches may write, or in blocks new and kept: `Call.J_offZ`, `Call.heapHead_offZ`; off
`transform`'s writes: `Call.SinkHd`), and the heap is the same (`HeapReads`). -/
theorem Call.sk_mJH {K : DispSite} (h : Pre c) {w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
    {d0 m : MachineData} {e0 : DataMem} (hH : c.SinkHd d0)
    (hD : DispatchRt c.rt c.σ σc c.pool c.wp c.cell c.T c.sc [] lines c.m0 d0)
    (hSO : SameOutside e0 d0.dmem (fun p ↦ (DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 p ∧
      ¬ (NewLive c.σ σc c.T c.sc.lines lines p ∧ ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem p)) ∨
        c.Wr p ∨ p = c.sc.tbs 0 + addrOf inTaskDtpoffLabel))
    (hJH : JobHeap σc c.T c.sc.tbs c.sc.off lines c.H d0.dmem)
    (hI : HeadInv K (c.kctx w0) σc lines d0) (hStk : c.KitStk K (c.kctx w0) d0)
    (hs1 : SameOutside d0.dmem m.dmem (PubSet K (c.kctx w0) d0)) :
    ∀ q, c.J q ∨ ProverAsm.Statement.Commit.X64.HeapAt c.H m.dmem q → m.dmem.get? q = e0.get? q := by
  obtain ⟨-, -, -, -, -, hsJ, hW, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hDRJ, -⟩ := h.pre
  obtain ⟨pubJ, pubH, eH⟩ := c.sk_pubJH h hH hD hI hStk hs1
  -- the head holds `e0`'s bytes there
  have e0J : ∀ q, c.J q → d0.dmem.get? q = e0.get? q := fun q hJ ↦
    hSO q fun h1 ↦ h1.elim (fun h2 ↦ (c.J_offZ h hJ).1 h2.1) fun h2 ↦ h2.elim (c.J_offZ h hJ).2 fun he ↦
      hW q ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        by rw [he]; exact ProverX64V3Clmul.DispKit.inRange_self _⟩ hJ
  have e0H : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem q → d0.dmem.get? q = e0.get? q := by
    intro q hq
    obtain ⟨n1, n2, n3⟩ := hH.heapOff q hq
    refine hSO q fun h1 ↦ ?_
    rcases h1 with ⟨h2, h3⟩ | h2 | h2
    · rcases c.heapHead_offZ h hJH hq n1 n3 with h4 | h4
      · exact h4 h2
      · exact h3 ⟨h4, hq⟩
    · obtain ⟨b, hb, hin⟩ := hq
      rcases h2 with h2 | h2 | h2
      · exact hH.heapArg q ⟨b, hb, hin⟩ (.inr (.inr (.inr (.inr h2))))
      · exact hH.heapWin q ⟨b, hb, hin⟩ h2
      · exact hH.heapArg q ⟨b, hb, hin⟩ (.inr (.inr (.inr (.inl (by rw [h.r8]; exact h2)))))
    · exact n2 h2
  rintro q (hJ | hq)
  · rw [pubJ q hJ, e0J q hJ]
  · obtain ⟨b, hb, hin⟩ := hq
    rw [← eH] at hb
    rw [pubH q ⟨b, hb, hin⟩, e0H q ⟨b, hb, hin⟩]

/-- **The sink's dispatch is a call that dispatches** (`Call.kit_dispatchRt`): its output's bytes are none
the dispatch reads at the entry. The sink's bytes by `TransformPre`, the heap's blocks by `Call.SinkHd`, the cells by
`SharedApart`; a byte of `Fresh` in the output is none of the dispatch's shared bytes (the statics, `WORKER_ID`), and
none of the pool's memory, which is mapped at the entry (`Call.FreshOff`). -/
theorem Call.sk_dispatchRt {K : DispSite} (h : Pre c) (hF : c.FreshOff) {w0 k : Nat} {σc σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat} {bs : List Nat} {d0 : MachineData} {st : MachineState}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    (hH : c.SinkHd d0) (hd : c.DoneAt bs σc lines d0) (hI : HeadInv K (c.kctx w0) σc lines d0)
    (hStk : c.KitStk K (c.kctx w0) d0)
    (hA : AtDoneK K k (c.kctx w0) σc lines (c.hoBf σc lines d0) Val d0 σ' lines' st) :
    DispatchRt c.rt σc σ' c.pool c.wp c.cell c.T ⟨c.sc.tbs, c.sc.off, lines⟩ [] lines' d0 st.data :=
  c.kit_dispatchRt h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hd hI hA hStk fun q hr hb ↦ by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, hDRJ, -⟩ := h.pre
    obtain ⟨-, -, -, hPR0, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, -⟩ := h.pre
    rcases hb with hJ | hheap | ⟨i, hi, hc⟩ | ⟨hfr, -, -, -, hsh⟩
    · exact hDRJ q (.inl hr) hJ
    · exact (hH.heapOff q hheap).2.2 (.inl hr)
    · exact (hSA.2.2.2.1 q (.inl hr)).2.2.2 ⟨_, List.mem_append_left _
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩), hc⟩
    · rcases hr with hpm | h1 | h1 | h1 | h1
      · exact hF q ((hPR0.1.2.1 hpm.1).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hpm) (.inr (.inr (.inl (.inl hpm)))) hfr
      · exact hsh (.inr (.inl (.inl h1)))
      · exact hsh (.inr (.inl (.inr (.inl h1))))
      · exact hsh (.inr (.inr (.inr h1)))
      · exact hsh (.inr (.inl (.inr (.inr h1))))

/-- **Across a dispatch of a job that calls the sink** (the kit's site `K`, its frame `transform`'s): the
dispatches' facts with the window's blocks handed to the sink (`Call.DoneAt.sink`), the model's memory from
`Call.ho_model`, for the claims' effect facts of either branch (`Call.HoEffOk`). Named: the job ready for the window at
the call (`hready`) and the call's run in the common form `Call.SinkRun` (`hpath`), each from the memory the
publication left. The site-generic form of `Call.ho_doneDrain`. -/
theorem Call.sk_doneDrain {K : DispSite} (hf : K.fsz = 640) (h : Pre c) (hS : fsz + 8 ≤ c.S) (hF : c.FreshOff)
    {x : HoEffW} (hx : c.HoEffOk x) (his : InvSame c.j.Same c.j.Inv) {Out : BitVec 64 → Prop}
    (hseq : SinkSeq c.j c.J c.H Out) (hst : c.j.Steps)
    (hdvd : 2 ^ c.kL ∣ c.a.firstRow) (hrows : c.a.windowRows % 2 ^ c.kL = 0)
    (hpos : 0 < c.a.windowRows / 2 ^ c.kL) {w0 k : Nat} {σc σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat} {d0 : MachineData} {st : MachineState}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    (hH : c.SinkHd d0) (hd : c.DoneAt [] σc lines d0) (hJH : c.HeapAt σc lines d0)
    (hI : HeadInv K (c.kctx w0) σc lines d0) (hStk : c.KitStk K (c.kctx w0) d0)
    (hA : AtDoneK K k (c.kctx w0) σc lines (c.hoBf σc lines d0) Val d0 σ' lines' st)
    (hready : ∀ m : MachineData, c.PubMem K w0 d0 m → c.preS m.dmem ∧
      ∀ i < c.a.windowRows / 2 ^ c.kL, c.j.Fits c.kL (c.blkF i) (2 ^ c.kL * c.a.numNtts) m.dmem)
    (hpath : ∀ m m', Val σc lines σ' lines' m m' → c.PubMem K w0 d0 m → c.SinkRun K σc lines σ' lines' m m') :
    ∃ bs, c.DoneAt bs σ' lines' st.data ∧ c.HeapAt σ' lines' st.data ∧
      Blocks c.a.firstRow c.a.windowRows c.kL bs ∧
      ∃ d, c.j.Inv d ∧ ∀ q, c.J q → st.data.dmem.get? q = d.get? q := by
  have hd' := hd
  obtain ⟨e0, hD0, hSame0, hSO0, hK0⟩ := hd'
  obtain ⟨-, -, -, hPR0, -, hsJ, hW, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, hSP, -, -, hIDP, -, -, -, hSA, hDRJ, hAdm, -, -, -, -, hJm, -⟩ := h.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hJoff, -, -⟩ := hAdm
  have hD2 := c.sk_dispatchRt h hF hH hd hI hStk hA
  obtain ⟨m, m', hv, -, hE⟩ := hA.eff
  have hPM : c.PubMem K w0 d0 m := ⟨hE.s1, hE.f1, hE.k1⟩
  obtain ⟨⟨cs, π, dd, ht, hp, hdd, hso⟩, hjh', hOld⟩ := hpath m m' hv hPM
  obtain ⟨hready, hfit⟩ := hready m hPM
  have hId : c.j.Inv dd := his _ _ (hx.hu.symm _ _ hdd) (c.hoEff_inv hst hready hfit hdvd ht hp)
  obtain ⟨e, G, hSe, hGm, hGJ, hSOe, hBlk⟩ := c.ho_model hx hseq hst hSame0.1
    (c.sk_mJH h hH hD0 hSO0 hJH.1 hI hStk hE.s1) hready hfit hdvd hrows hpos ht hp hdd
  -- the kit's stack is `transform`'s stack and return address
  have kst : ∀ {q}, K.Stk (c.kctx 0) q ↔ scratchRet c.m0 c.S q := (Pre.kstk_iff hS hf 0)
  have pm : ∀ q, PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q → c.Rd0 q := fun q h1 ↦ (hD0.poolLate h1).work
  -- bytes none the runtime could change at the call: the stack, the pool's memory, `IN_TASK`
  have rtStk : ∀ q, scratchRet c.m0 c.S q → ¬ RtMem σc c.T lines m.dmem q := fun q hq ↦
    let hs := h.safe_stack hq; c.notRtMem_of hd hE.k1 hs.own hs.mapped hs.scr
  have rtPool : ∀ q, PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q → ¬ RtMem σc c.T lines m.dmem q := fun q hq ↦ by
    obtain ⟨hm, -, hown, -, hsc, -⟩ := h.wm_off (pm q hq)
    exact c.notRtMem_of hd hE.k1 hown hm hsc
  have mI : (c.itA, 1) ∈ c.rs ev tb := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have rtIt : ¬ RtMem σc c.T lines m.dmem c.itA := by
    have hin : InRange c.itA 1 c.itA := by unfold InRange; simp
    obtain ⟨-, hown, -, hscr, -⟩ := h.rs_off hR hSP hSA mI hin
    have hm := hIDP.2.2.2.2.1 0 (by decide)
    rw [show c.sc.tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = c.itA from BitVec.add_zero _] at hm
    exact c.notRtMem_of hd hE.k1 hown hm hscr
  have ownPool : ∀ q, 2 ≤ c.T ∧ (InRange c.pool poolBytes q ∨ LateFree c.σ c.wp c.T c.sc.tbs q) →
      PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q := fun q h1 ↦ c.own_poolLate hI h1
  -- the heap's blocks at the call are the head's
  have eH : c.H d0.dmem = c.H m.dmem := c.sk_heapHead h hH hD0 hI hStk hE.s1
  -- the heap's blocks after the call: none of the call's own bytes, the cells, IN_TASK, the pool's and the threads' memory
  have HM : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H m'.dmem q →
      ¬ scratchRet c.m0 c.S q ∧ ¬ PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q ∧ q ≠ c.itA ∧ ¬ c.cellsF q ∧
        ¬ (RtMem σc c.T lines m.dmem q ∧ ¬ NewLive σc σ' c.T lines lines' q) := by
    rintro q ⟨b, hb, hin⟩
    obtain ⟨hlive', hoff'⟩ := hjh' b hb
    have cells' : ¬ c.cellsF q := fun ⟨i, hi, hc⟩ ↦ (hoff' q hin).2.2 i hi (.inl hc)
    have viaRt : RtMem σc c.T lines m.dmem q → NewLive σc σ' c.T lines lines' q →
        ¬ scratchRet c.m0 c.S q ∧ ¬ PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q ∧ q ≠ c.itA ∧ ¬ c.cellsF q ∧
          ¬ (RtMem σc c.T lines m.dmem q ∧ ¬ NewLive σc σ' c.T lines lines' q) := fun hr hN ↦
      ⟨fun h1 ↦ rtStk q h1 hr, fun h1 ↦ rtPool q h1 hr, fun he ↦ rtIt (he ▸ hr), cells', fun h1 ↦ h1.2 hN⟩
    rcases hOld b hb with hbm | hnot | ⟨i, hi, he, hnl'⟩
    · -- a block of the head's heap
      rw [← eH] at hbm
      obtain ⟨n1, n2, n3⟩ := hH.heapOff q ⟨b, hbm, hin⟩
      obtain ⟨hlive, hoff⟩ := hJH.1 b hbm
      refine ⟨n1, fun h1 ↦ n3 (pm q h1), n2, cells', fun ⟨hr, _⟩ ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      rcases hr with h1 | h1 | ⟨j, hj, h1⟩
      · exact (hoff _ hin).1 h1
      · exact not_isNone_of_isSome (hE.k1 _ ((hD0.1.2.1.2.2 b hlive).1 i hi)) h1
      · exact (hoff _ hin).2.2 j hj (.inr h1)
    · -- a block the call allocated
      exact viaRt (hE.step.2.2.2.2.2.1 b hlive' hnot q hin)
        ⟨b, hlive', .inl hnot, fun k hk he ↦ (hoff' q hin).2.2 k hk (.inr (he ▸ hin)), hin⟩
    · -- an old line the call gave up
      exact viaRt (.inr (.inr ⟨i, hi, he ▸ hin⟩)) ⟨b, hlive', .inr ⟨i, hi, he⟩, hnl', hin⟩
  -- the sink's bytes: none of the call's own bytes, the cells, nor what the runtime could change
  have JS : ∀ q, c.J q → ¬ scratchRet c.m0 c.S q ∧ ¬ PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q ∧ q ≠ c.itA ∧
      ¬ c.cellsF q ∧ ¬ RtMem σc c.T lines m.dmem q := fun q hJ ↦ by
    obtain ⟨hown, -, hsc⟩ := hJoff q hJ
    refine ⟨fun h1 ↦ hsJ q h1 hJ, fun h1 ↦ hDRJ q ((pm q h1).imp_right .inl) hJ, fun he ↦ hW q ⟨_, List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), by rw [he]; unfold InRange; simp⟩ hJ,
      fun ⟨i, hi, hc⟩ ↦ hsc i hi (.inl hc), c.notRtMem_of hd hE.k1 hown (hJm q hJ) fun ⟨r, hr, hin⟩ ↦ ?_⟩
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact hsc i (List.mem_range.mp hi) (.inl hin)
    · exact hsc i (List.mem_range.mp hi) (.inr hin)
  -- off the call's own bytes, the cells and what the runtime could change, `drain`'s memory is the claims'
  have soOff : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q → ¬ c.cellsF q →
      ¬ (RtMem σc c.T lines m.dmem q ∧ ¬ NewLive σc σ' c.T lines lines' q) → m'.dmem.get? q = dd.get? q :=
    fun q h1 h2 h3 h4 ↦ hso q fun h ↦ h.elim (fun h' ↦ h'.elim (fun h5 ↦ h1 (kst.mp h5)) fun h5 ↦ h2 (ownPool q h5))
      fun h' ↦ h'.elim h3 h4
  have eHd : c.H m'.dmem = c.H dd := h.heapReads _ _ fun p hp ↦ by
    rcases hp with hJ | ⟨b, hb, hin⟩
    · obtain ⟨n1, n2, -, n4, n5⟩ := JS p hJ
      exact soOff p n1 n2 n4 fun h ↦ n5 h.1
    · obtain ⟨n1, n2, -, n4, n5⟩ := HM p ⟨b, hb, hin⟩
      exact soOff p n1 n2 n4 n5
  -- `transform`'s view: the end is `m'` off `IN_TASK`, the stack and the pool's memory
  have stm' : ∀ q, q ≠ c.itA → ¬ scratch c.m0 c.S q → ¬ PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q →
      st.data.dmem.get? q = m'.dmem.get? q := by
    intro q hit hs hpm
    by_cases hP : PubSet K (c.kctx w0) d0 q
    · rcases hP with h1 | h1 | ⟨-, h1⟩ | h1
      · exact absurd h1 hit
      · obtain ⟨-, hfr, hdw⟩ := (hStk q (hI.fr.frame_stk h1)).resolve_left hs
        exact hE.f3 q hdw hfr
      · exact absurd (.inl h1) hpm
      · obtain ⟨-, hfr, hdw⟩ := (hStk q (hI.fr.out_stack h1).1).resolve_left hs
        exact hE.f3 q hdw hfr
    · exact hE.s3 q hP
  have md0 : ∀ q, q ≠ c.itA → ¬ scratch c.m0 c.S q → ¬ PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q →
      m.dmem.get? q = d0.dmem.get? q := by
    intro q hit hs hpm
    by_cases hP : PubSet K (c.kctx w0) d0 q
    · rcases hP with h1 | h1 | ⟨-, h1⟩ | h1
      · exact absurd h1 hit
      · obtain ⟨-, hfr, hdw⟩ := (hStk q (hI.fr.frame_stk h1)).resolve_left hs
        exact hE.f1 q hdw hfr
      · exact absurd (.inl h1) hpm
      · obtain ⟨-, hfr, hdw⟩ := (hStk q (hI.fr.out_stack h1).1).resolve_left hs
        exact hE.f1 q hdw hfr
    · exact hE.s1 q hP
  -- the claims keep a byte off `J`, `Fresh` and the cells
  have clKeep : ∀ q, ¬ c.J q → ¬ c.j.Fresh q → ¬ c.cellsF q → dd.get? q = m.dmem.get? q := fun q hJ hFq hc ↦ by
    have hB : ∀ d, ¬ x.B d q := fun d hb ↦ hFq (hx.hB d q hb)
    rw [hx.hu.agree _ _ hdd q (hB _) (hB _) fun hp ↦ (hx.hP q hp).elim hJ fun h' ↦ h'.elim hFq hc]
    exact runClaims_get_off hx.hw (fun cl hw ↦ hJ (hx.hWJ cl q hw)) hB π m.dmem
  -- the head holds `e0`'s bytes off what the dispatches may write
  have d0e0 : ∀ q, ¬ c.Wr q → q ≠ c.itA → (¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨
      (NewLive c.σ σc c.T c.sc.lines lines q ∧ ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem q)) →
        d0.dmem.get? q = e0.get? q := fun q hw hit hq ↦
    hSO0 q fun h1 ↦ h1.elim (fun ⟨h2, h3⟩ ↦ hq.elim (· h2) h3) fun h2 ↦ h2.elim hw hit
  have eqS : c.H m'.dmem = c.H st.data.dmem := h.heapReads _ _ fun p hp ↦ by
      rcases hp with hJ | ⟨b, hb, hin⟩
      · obtain ⟨n1, n2, n3, -, -⟩ := JS p hJ
        exact (stm' p n3 (fun h1 ↦ n1 (scratch_ret h1)) n2).symm
      · obtain ⟨n1, n2, n3, -, -⟩ := HM p ⟨b, hb, hin⟩
        exact (stm' p n3 (fun h1 ↦ n1 (scratch_ret h1)) n2).symm
  have hJH' : JobHeap σ' c.T c.sc.tbs c.sc.off lines' c.H st.data.dmem := fun b hb ↦
    hjh' b (by rw [eqS]; exact hb)
  obtain ⟨hDn, hHp⟩ : c.DoneAt (c.hoBs π) σ' lines' st.data ∧ c.HeapAt σ' lines' st.data := by
    refine Call.DoneAt.sink h hd hD2 hA.same.1 hSe (Blocks.ne_nil hBlk hpos)
      (fun q hit hw hdm hs hpm hc hrt ↦ ?_) hJH' ?_
    · -- a byte the facts state: `e`'s
      have hc' : ¬ c.cellsF q := fun ⟨i, hi, h1⟩ ↦ hc i hi h1
      have rtm : RtMem σc c.T lines m.dmem q → RtMem σc c.T lines d0.dmem q := by
        rintro (h1 | h1 | h1)
        · exact .inl h1
        · exact .inr (.inl (isNone_of_kept hE.k1 h1))
        · exact .inr (.inr h1)
      by_cases hK0 : scratchRet c.m0 c.S q
      · -- `transform`'s return address: kept by the dispatch, the claims and the model
        obtain ⟨-, hfr, hdw⟩ := (hStk q (kst.mpr hK0)).resolve_left hs
        have hsafe := h.safe_stack hK0
        have hmq : m.dmem.get? q = d0.dmem.get? q := hE.f1 q hdw hfr
        have hm'm : m'.dmem.get? q = m.dmem.get? q := hE.s2 q fun h1 ↦ by
          rcases h1 with h1 | h1 | ⟨h2, h1⟩ | h1 | h1 | h1
          · exact hdw (.inr (.inl h1))
          · exact hdw (.inr (.inr (.inr (.inr h1))))
          · exact hpm (.inl ⟨h2, .inl h1⟩)
          · rcases h1 with hJ | hHp | ⟨i, hi, h2⟩ | ⟨-, -, -, h2, -⟩
            · exact hsJ q hK0 hJ
            · exact (hH.heapOff q hHp).1 hK0
            · exact hc i hi h2
            · exact h2 hK0
          · exact rtStk q hK0 h1
          · exact hpm (hd.late' (c.kitCtx_kctx w0) hI h1)
        have hdd' := clKeep q (fun hJ ↦ hsJ q hK0 hJ) (hF q hsafe.mapped (.inl hK0)) hc'
        have hd0e0 := d0e0 q hw hit (.inl fun h1 ↦ by
          rcases h1 with h1 | h1 | h1 | h1 | (⟨j, hj, h1 | h1⟩ | h1 | h1)
          · exact hs h1
          · exact hsafe.own h1
          · exact not_isNone_of_isSome hsafe.mapped h1
          · exact hsafe.pl h1
          · exact hsafe.scr ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, h1⟩
          · exact hsafe.scr ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
              List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
          · exact hsafe.own h1
          · exact not_isNone_of_isSome hsafe.mapped h1)
        rw [hE.f3 q hdw hfr, hm'm, ← hdd']
        exact hSOe q fun hg ↦ hGm q hg (hmq.trans hd0e0)
      · rw [stm' q hit hs hpm, soOff q hK0 hpm hc' fun ⟨h1, h2⟩ ↦ h2 (hrt (rtm h1))]
        by_cases hJHd : c.J q ∨ ProverAsm.Statement.Commit.X64.HeapAt c.H dd q
        · exact hSOe q fun hg ↦ hJHd.elim (hGJ q hg).1 (hGJ q hg).2
        · refine hSOe q fun hg ↦ hGm q hg ?_
          rw [md0 q hit hs hpm]
          refine d0e0 q hw hit ?_
          by_cases hDM : DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q
          · -- a byte of the final heap is in the heap of the claims' memory: excluded here
            rcases hdm with h1 | ⟨-, b, hb, hin⟩
            · exact absurd hDM h1
            · exact absurd (.inr ⟨b, by rw [← eHd, eqS]; exact hb, hin⟩) hJHd
          · exact .inl hDM
    · -- the heap's blocks at the end: off the pool's and the threads' memory
      intro b hb q hin hpm
      rw [← eqS] at hb
      exact (HM q ⟨b, hb, hin⟩).2.1 (hpm.elim (fun hp ↦ (hD2.poolLate (.inl hp)).threads hD0.2.2.2.2.2.2.2) .inr)

  refine ⟨c.hoBs π, hDn, hHp, hBlk, dd, hId, fun q hJ ↦ ?_⟩
  obtain ⟨n1, n2, n3, n4, n5⟩ := JS q hJ
  rw [stm' q n3 (fun h1 ↦ n1 (scratch_ret h1)) n2, soOff q n1 n2 n4 fun h ↦ n5 h.1]

/-- **A byte of `transform`'s arguments kept across the sink's dispatch**: off the sink's bytes, the heap's blocks at
the head and `Fresh`. -/
theorem Call.sk_keep {K : DispSite} {w0 k : Nat} {σc σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat} {bs : List Nat} {d0 : MachineData} {st : MachineState}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    (hd : c.DoneAt bs σc lines d0) (hI : HeadInv K (c.kctx w0) σc lines d0) (hStk : c.KitStk K (c.kctx w0) d0)
    (hA : AtDoneK K k (c.kctx w0) σc lines (c.hoBf σc lines d0) Val d0 σ' lines' st) {q : BitVec 64}
    (hs : c.ArgSafe q) (hJ : ¬ c.J q) (hH : ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem q)
    (hFr : ¬ c.j.Fresh q) : st.data.dmem.get? q = d0.dmem.get? q := by
  have hkc : c.KitCtx (c.kctx w0) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨m, m', -, -, hE⟩ := hA.eff
  obtain ⟨hP, hK⟩ := hs.kit hkc hd hI hStk hE.k1
  rw [hE.s3 q hP, ← hE.s1 q hP]
  refine hE.s2 q fun h1 ↦ ?_
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1
  · exact hK (.inl h1)
  · exact hK (.inr (.inl h1))
  · exact hK (.inr (.inr (.inl h1)))
  · rcases h1 with h2 | h2 | ⟨i, hi, h2⟩ | h2
    · exact hJ h2
    · exact hH h2
    · exact hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h2⟩
    · exact hFr h2.1
  · exact hK (.inr (.inr (.inr (.inl h1))))
  · exact hK (.inr (.inr (.inr (.inr h1))))

end

#guard_axioms Call.sk_doneDrain
#guard_axioms Call.sk_keep

end

end ProverX64V3Clmul.Ntt.Transform
