module

public import ProverAsm.Runtime.FinishDrain
public import ProverX64V3Clmul.Pool.FinishCall.Reach
public import ProverX64V3Clmul.Pool.FinishCall.After
public import ProverX64V3Clmul.Pool.Fixups.Trampoline

/-!
# From `finish`'s cut to its count pass in `segments::run` (x86-64)

`fixups_cnt`: from the cut (`L567`, directive `3625`), under the fixups' dispatch's precondition
(`FixSite`) and the count pass's at the cut's memory (`CntSite`), the machine stops or reaches `L608`
(`3849`) with the count pass's precondition at its memory (`FixEnd`): the runtime reached from the
cut's (`RtReach`), the frame's words `finOs` kept, every segment's words as its fixups leave them
and every other byte as at the cut, outside the stack, `IN_TASK`, the pool's memory and the memory
the runtime could change (`FixG`). Three paths: `drain` and the join (`fixups_join`), the inline call
of the trampoline (`fixupsTrampoline_spec`, then `pub_ret`), and no output.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

section
variable [Kraken.Labels]

/-- What the fixups leave unstated, from the cut's memory `d`: the stack, `IN_TASK`, the pool's
memory (with two threads or more) and the memory the runtime could change. -/
def FixG (R : BitVec 64) (S : Nat) (it : BitVec 64) (T : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  stk R S q ∨ InRange it 1 q ∨ (2 ≤ T ∧ ∃ p wp, PoolAt p wp T d ∧ PoolMem p wp T d q) ∨
    RtMem σ T lines d q

end

section
variable [Host]

/-- **At `L608`** (`3849`), from the cut's memory `d`, the runtime at `σ` with the scratches' lines
`lines`: RSP the frame, RAX `IN_TASK`'s address, the direction flag clear; for some runtime state and
lines, the count pass's precondition (`CntSite`), the runtime reached (`RtReach`), the frame's words
`finOs` kept, the segments' words fixed and every other byte kept outside `FixG`. -/
def FixEnd (k : Nat) (rt : Runtime) (S Sw Sd Sa : Nat) (R it cell base rs tot : BitVec 64)
    (seg : Nat → BitVec 64) (L P T w0 : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (fx : Nat → List (BitVec 64 × Nat)) (d : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 3849) ∧ reg st.data .rsp = R ∧ reg st.data .rax = it ∧
    st.data.df = false ∧ ∃ σ' lines',
      CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ' tbs off lines' st.data.dmem ∧
      RtReach T σ lines d σ' lines' st.data.dmem ∧ FWords finOs R d st.data.dmem ∧
      FixupsBytes fx L (FixG R S it T σ lines d) d st.data.dmem ∧
      (2 ≤ T → ∀ p wp, PPool cntVt S R it cell p wp T σ d → PoolAt p wp T st.data.dmem ∧
        ∀ q, InRange wp (workerBytes * T) q → st.data.dmem.get? q = d.get? q)

end

end

public section

/-- `POOL`'s word and the pool's workers' word fix the pool. -/
theorem poolAt_unique [Kraken.Labels] {p wp p' wp' : BitVec 64} {T : Nat} {d : DataMem}
    (h : PoolAt p wp T d) (h' : PoolAt p' wp' T d) : p = p' ∧ wp = wp' := by
  have e1 : p = p' := BitVec.eq_of_toNat_eq (h.1.2.symm.trans h'.1.2)
  subst e1
  exact ⟨rfl, BitVec.eq_of_toNat_eq (h.2.2.2.2.2.2.2.1.2.symm.trans h'.2.2.2.2.2.2.2.1.2)⟩

/-- A byte off the runtime's state and mapped is not memory the runtime could change. -/
theorem not_rtMem [Kraken.Labels] {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64}
    (ho : OffRt σ T tbs off lines q) (hm : (d.get? q).isSome) : ¬ RtMem σ T lines d q := by
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact ho.1 h1
  · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm; exact absurd hm (by simp)
  · exact ho.2.2 i hi (.inr h1)

/-- **The fixups' words across writes before and after**: changes before at bytes `W1` none of the
segments', and after at bytes `W2`, all in `G'`. -/
theorem FixupsBytes.frame {fx : Nat → List (BitVec 64 × Nat)} {L : Nat} {cell : BitVec 64}
    (hfa : FixupsApart fx L cell) {G G' W1 W2 : BitVec 64 → Prop} {d m m' d' : DataMem}
    (h1 : SameOutside d m W1) (h : FixupsBytes fx L G m m') (h2 : SameOutside m' d' W2)
    (hW1 : ∀ q, W1 q → G' q) (hW2 : ∀ q, W2 q → G' q) (hG : ∀ q, G q → G' q)
    (hseg : ∀ k < L, ∀ q, segReg fx k q → ¬ W1 q) : FixupsBytes fx L G' d d' := by
  intro q hq
  have hq2 := h2 q fun w ↦ hq (hW2 q w)
  obtain ⟨ha, hb⟩ := h q fun g ↦ hq (hG q g)
  refine ⟨fun k hk hr ↦ ?_, fun hn ↦ ?_⟩
  · rw [hq2, ha k hk hr]
    exact (segs_taskRegions hfa).reads k hk m d (fun p hp ↦ h1 p (hseg k hk p hp)) q hr
  · rw [hq2, hb hn]
    exact h1 q fun w ↦ hq (hW1 q w)

section
variable [Host] {k : Nat}

/-- **After the inline call** (`3847`): `IN_TASK`'s address loaded from the frame's word at `64`, to
`L608` (`3849`), memory as before. -/
theorem pub_ret (hp : Placed code k) {S : Nat} {R : BitVec 64} (hF : FrameFit S R) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3847)) (hrsp : reg st.data .rsp = R)
    (hfm : Mapped st.data.dmem (R - 8#64) 2456) {v : Nat} (hw : WordAt st.data.dmem (R + 64#64) 8 v) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3849) ∧
      st'.data.dmem = st.data.dmem ∧ reg st'.data .rsp = R ∧ reg st'.data .rax = BitVec.ofNat 64 v ∧
      st'.data.df = st.data.df) st := by
  let env : Env := Env.ofMachine st.data [(R - 8#64, 2456)] (fun _ ↦ 0) 0
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, rsp8]
  obtain ⟨hs0, hax0, hmem0⟩ := pJ_S
  refine walk_then hp pJ_eq hwf.toWFRo ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
  refine .done _ ⟨hpc', hm'.dmem_eq hwf hmem0, (hm'.regs .rsp _ hs0).trans (rsp8 R),
    (hm'.regs .rax _ hax0).trans ?_, hm'.df⟩
  refine ProverX64V3Clmul.Pool.Fixups.load_eval ?_
  show WordAt st.data.dmem (R - 8#64 + BitVec.ofNat 64 (64 + 8)) 8 v
  rw [frame_addr]; exact hw

/-- **From `finish`'s cut to its count pass** (`L567`, `3625`, to `L608`, `3849`): the fixups'
dispatch under `FixSite`, the count pass's precondition at the cut's memory (`CntSite`), the bytes
the count pass reads none of the segments', `WORKER_ID`'s and the count pass's vtable slot's bytes
off the runtime's state, the statics mapped; a stop, or `FixEnd`. -/
theorem fixups_cnt (hp : Placed code k) {rt : Runtime} {S Sw Sd Sa : Nat}
    (hwake : FutexWakeSpec Sw) {cell : BitVec 64} {off : Nat} (hdr : DrainSpecRaceFree rt Sd cell off)
    {kt : Nat} (htr : Placed Execute.ExecuteRunClosure02.code kt) (hS : 208 ≤ Sd)
    {R it base rs tot : BitVec 64} {seg : Nat → BitVec 64} {L P T w0 : Nat} {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {fx : Nat → List (BitVec 64 × Nat)}
    {sb : BitVec 64 → Prop} {d : DataMem}
    (hf : FixSite rt S Sw Sd R it cell base L T w0 σ tbs off lines fx sb d)
    (hc : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines d)
    (hfa : FixupsApart fx L cell)
    (hseg : ∀ q, InRange base (584 * L) q ∨ InRange (rs + 32#64) 16 q ∨ Statics q ∨ InRange cell 8 q ∨
      InRange cntVtSlot 8 q → ∀ k < L, ¬ segReg fx k q)
    (hcell : ∀ i < 8, OffRt σ T tbs off lines (cell + BitVec.ofNat 64 i))
    (hvt : ∀ i < 8, OffRt σ T tbs off lines (cntVtSlot + BitVec.ofNat 64 i))
    (hstatM : ∀ q, Statics q → (d.get? q).isSome)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625)) (hcg : CellsGot T tbs off)
    (hrsp : rspOf st.data = R)
    (hdf : st.data.df = false) (hd : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      FixEnd k rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines fx d st') st := by
  subst hd
  set d := st.data.dmem with hd
  have hF := hf.frame
  have hLA : LiveApart σ d := hf.rt.2.1
  have hlv : ∀ i < T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live := fun i hi h0 ↦ (hf.tls i hi).2.1 h0
  have hitS : ∀ q, InRange it 1 q → ¬ stk R S q := fun q hq hs ↦ hf.itLow (eq_of_inRange_one hq ▸ hs)
  have hitm : (d.get? it).isSome := by have := hc.itm 0 (by decide); rwa [BitVec.add_zero] at this
  -- The count pass's pool is the fixups'.
  have hpoolEq : ∀ p wp, PoolAt p wp T d → 2 ≤ T → ∀ q, PoolMem p wp T d q →
      ∀ p' wp', PPool cntVt S R it cell p' wp' T σ d → PoolMem p' wp' T d q := by
    intro p wp hpa _ q hq p' wp' hpp
    obtain ⟨rfl, rfl⟩ := poolAt_unique hpa hpp.pre.pool
    exact hq
  -- The bytes the count pass reads are off `FixG`.
  have hW : ∀ q, InRange base (584 * L) q ∨ InRange (rs + 32#64) 16 q ∨ Statics q ∨ InRange cell 8 q ∨
      InRange cntVtSlot 8 q → ¬ FixG R S it T σ lines d q := by
    intro q hq hg
    -- Each is mapped, off the runtime's state, the stack and `IN_TASK`, and no pool memory.
    have key : (d.get? q).isSome ∧ OffRt σ T tbs off lines q ∧ ¬ stk R S q ∧ ¬ InRange it 1 q ∧
        (2 ≤ T → ∀ p wp, PPool cntVt S R it cell p wp T σ d → ¬ PoolMem p wp T d q) := by
      rcases hq with hq | hq | hq | hq | hq
      · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        have hfar := hc.far _ (.inl hq)
        exact ⟨hc.outs i hi, hc.rtOff _ (.inr (.inr (.inl hq))), hfar.1, hfar.2.1,
          fun hT p wp hpp ↦ by
            obtain ⟨p', wp', hpp', -, hfr⟩ := hc.pool hT
            obtain ⟨rfl, rfl⟩ := poolAt_unique hpp.pre.pool hpp'.pre.pool
            exact hfr _ (.inl hq)⟩
      · have hfar := hc.far _ (.inr (.inl hq))
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        refine ⟨?_, hc.rtOff _ (.inr (.inr (.inr (.inl hq)))), hfar.1, hfar.2.1, fun hT p wp hpp ↦ ?_⟩
        · by_cases h8 : i < 8
          · exact hc.rsTot.1 i h8
          · have := hc.rsP.1 (i - 8) (by omega)
            rwa [rs40, show 8 + (i - 8) = i by omega] at this
        · obtain ⟨p', wp', hpp', -, hfr⟩ := hc.pool hT
          obtain ⟨rfl, rfl⟩ := poolAt_unique hpp.pre.pool hpp'.pre.pool
          exact hfr _ (.inr (.inl hq))
      · exact ⟨hstatM q hq, hc.statOff q hq, hc.statLow q hq,
          fun hi ↦ hc.itStatics (eq_of_inRange_one hi ▸ hq), fun _ p wp hpp hpm ↦ hpp.pre.not_statics hpm hq⟩
      · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        exact ⟨hc.cellW.1 i hi, hcell i hi, hc.cellLow i hi,
          fun hin ↦ hc.itCell (eq_of_inRange_one hin ▸ inRange_add (by decide) hi),
          fun _ p wp hpp ↦ hpp.pre.cellApart i hi⟩
      · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        exact ⟨hc.vt.1 i hi, hvt i hi, (hc.vtOff i hi).1, (hc.vtOff i hi).2.1,
          fun _ p wp hpp ↦ hpp.vtPool i hi⟩
    obtain ⟨hm, ho, hs, hi, hpm⟩ := key
    rcases hg with hg | hg | ⟨hT, p, wp, hpa, hg⟩ | hg
    · exact hs hg
    · exact hi hg
    · obtain ⟨p', wp', hpp, -⟩ := hc.pool hT
      exact hpm hT p' wp' hpp (hpoolEq p wp hpa hT q hg p' wp' hpp)
    · exact not_rtMem ho hm hg
  -- The end, from the runtime and memory at `L608`.
  have fin : ∀ (st' : MachineState) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat),
      st'.pc = Host.addrOf (k + 3849) → reg st'.data .rsp = R → reg st'.data .rax = it →
      st'.data.df = false → RtReach T σ lines d σ' lines' st'.data.dmem →
      RtAt rt σ' st'.data.dmem → TlsScratch σ' T tbs off lines' st'.data.dmem →
      FWords finOs R d st'.data.dmem → FixupsBytes fx L (FixG R S it T σ lines d) d st'.data.dmem →
      (2 ≤ T → ∀ p wp, PPool cntVt S R it cell p wp T σ d → PoolAt p wp T st'.data.dmem ∧
        ∀ q, InRange wp (workerBytes * T) q → st'.data.dmem.get? q = d.get? q) →
      FixEnd k rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines fx d st' := by
    intro st' σ' lines' hpc' hrsp' hrax' hdf' hr hrt htls hfw hfb hpool
    refine ⟨hpc', hrsp', hrax', hdf', σ', lines',
      hc.reach hr hrt htls (W := fun q ↦ FixG R S it T σ lines d q ∨ ∃ k < L, segReg fx k q)
        (fun q hq ↦ (hfb q fun g ↦ hq (.inl g)).2 fun k hk hr' ↦ hq (.inr ⟨k, hk, hr'⟩))
        (fun q hq hw ↦ hw.elim (hW q hq) fun ⟨k, hk, hr'⟩ ↦ hseg q hq k hk hr')
        hfw hcell hvt hstatM hpool, hr, hfw, hfb, hpool⟩
  -- The stack and `IN_TASK` off the runtime's state.
  have hownC : ∀ q, stk R S q ∨ InRange it 1 q → ¬ σ.own q := fun q hq ↦
    hq.elim (fun hs ↦ (hf.lowOk q hs).2) fun hi ↦ eq_of_inRange_one hi ▸ hf.pub.itOwn
  have hgotC : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ (stk R S (gotAddr l + BitVec.ofNat 64 i) ∨
      InRange it 1 (gotAddr l + BitVec.ofNat 64 i)) := fun l hl i hi hq ↦
    hq.elim (hf.got l hl i hi) (hf.pub.itGot l hl i hi)
  have hCoff : ∀ q, stk R S q ∨ InRange it 1 q → OffRt σ T tbs off lines q := fun q hq ↦
    hf.rtOff q (hq.elim .inl fun hi ↦ .inr (.inl hi))
  -- A segment's byte: off the stack and `IN_TASK`.
  have hsegF : ∀ k < L, ∀ q, segReg fx k q → ¬ stk R S q ∧ ¬ InRange it 1 q := fun k hk q hr ↦
    hf.far q (.inr (.inr (.inr ⟨k, hk, hr⟩)))
  -- A frame word's byte.
  have hfrS : ∀ o ∈ finOs, ∀ i < 8, stk R S (R + BitVec.ofNat 64 (o + i)) ∧ o + i < 2448 := fun o ho i hi ↦ by
    have : o + i < 2448 := by rcases finOs_cases ho hi with h | h | h <;> omega
    exact ⟨frame_byte_stk hF this, this⟩
  refine Eventually.bind (fixups_site hp hpc hrsp hdf hf hwake) fun st2 h2 ↦ ?_
  rcases h2 with hs | ⟨p, wp, hc2⟩ | hi
  · exact .done _ (.inl hs)
  · -- `drain` and the join.
    have hc2' := hc2
    obtain ⟨hpc2, hret2, hrsp2, hrdi2, -, -, -, hpre2, -, -, hk2, hs2, -, harr2, hT2, hpp, hppOff, hppFar,
      hfw2⟩ := hc2'
    have hrspm : rspOf st2.data = R - 8#64 := hrsp2
    have hjob := ProverX64V3Clmul.Pool.Fixups.fixupsTrampoline_spec (T := T) htr rt tbs off hS
      (fixLayout R base L T sb) fixVtA fx cell
    have hdrain := finishFixups_site_env (F := fixLayout R base L T sb) (T := T) (w0 := w0) (σ := σ)
      (lines := lines) hdr (chunkW_pos L T) hfa hjob hcg st2.data hpre2
    have e2 : st2 = ⟨st2.data, Kraken.label! drainLabel⟩ := by rw [← hpc2]
    rw [← e2] at hdrain
    refine Eventually.bind hdrain fun s3 h3 ↦ ?_
    rcases h3 with ⟨hpc3, hrsp3, hpost, σ', lines', hstep⟩ | hs
    swap
    · exact .done _ (.inl hs)
    obtain ⟨m3, pc3⟩ := s3
    simp only at hpc3 hrsp3 hpost hstep
    rw [hpc3, hret2]
    have hk23 : Kept st2.data.dmem m3.dmem := hpost.2.1.2
    have hpM : ∀ q, PoolMem p wp T d q → (d.get? q).isSome := fun q hq ↦ PoolAt.memMapped hpp.pre.pool hq
    -- A byte `drain` does not change: off its frame and no segment's.
    have keepD : ∀ q, OffRt σ T tbs off lines q → (d.get? q).isSome → ¬ stk R S q →
        ¬ InRange p poolBytes q → (∀ k < L, ¬ segReg fx k q) → m3.dmem.get? q = st2.data.dmem.get? q :=
      fun q hoff hm hns hnp hn ↦ (hpost.1 q (not_drainFrame hrspm hrdi2 hoff (hk2 q hm)
        (fun hw ↦ hns (wakeSt_stk hF hf.sd hw)) fun hc' ↦ hnp (counter_pool hc'))).2 hn
    refine (fixups_join hp hf hc2 hpost hrsp3).mono fun s4 ⟨hpc4, hrsp4, hrax4, hdf4, hk4, hs4, hpa4⟩ ↦ .inr ?_
    have r2 : RtReach T σ lines d σ' lines' m3.dmem :=
      (RtReach.of_kept hk2).trans (RtReach.of_rtStep hstep hk23) hLA hlv
    have hr : RtReach T σ lines d σ' lines' s4.data.dmem := r2.trans (RtReach.of_kept hk4) hLA hlv
    have hpoolOff : ∀ q, InRange p poolBytes q → OffRt σ' T tbs off lines' q := fun q hq ↦
      r2.offRt (hppOff q ⟨hT2, .inl hq⟩) (hpM q ⟨hT2, .inl hq⟩)
    refine fin s4 σ' lines' hpc4 hrsp4 hrax4 hdf4 hr
      (RtAt.of_same hstep.1 hk4 hs4 (fun q hq ↦ (hpoolOff q hq).1)
        fun l hl i hi hq ↦ hpp.pre.got l hl i hi ⟨hT2, .inl hq⟩)
      (TlsScratch.of_off hstep.2.1 hk4 hs4 hpoolOff) ?_ ?_ ?_
    · -- The frame's words.
      refine hfw2.trans (FWords.trans (fun o ho i hi ↦ ?_) (FWords.of_same hs4 fun o ho i hi hin ↦
        hpp.lowPool _ ⟨hT2, .inl hin⟩ (hfrS o ho i hi).1))
      have hst := (hfrS o ho i hi).1
      exact (hpost.1 _ (not_drainFrame hrspm hrdi2 (hf.rtOff _ (.inl hst)) (hk2 _ (hf.lowOk _ hst).1)
        (not_wakeSt_off hF hf.sd (hfrS o ho i hi).2)
        fun hc' ↦ hpp.lowPool _ ⟨hT2, .inl (counter_pool hc')⟩ hst)).2 (hf.frameSeg _ hst)
    · -- The segments' words.
      refine FixupsBytes.frame hfa hs2 hpost.1 hs4 (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
        fun k hk q hr hw ↦ ?_
      · rcases hq with hq | hq | hq
        · exact .inl hq
        · exact .inr (.inl hq)
        · exact .inr (.inr (.inl ⟨hT2, p, wp, hpp.pre.pool, hq⟩))
      · exact .inr (.inr (.inl ⟨hT2, p, wp, hpp.pre.pool, hT2, .inl hq⟩))
      · rcases hq with hq | hq | hq
        · exact .inl (wakeSt_stk hF hf.sd (scratch_wakeSt hrspm hq))
        · rw [hrdi2] at hq
          exact .inr (.inr (.inl ⟨hT2, p, wp, hpp.pre.pool, hT2, .inl (counter_pool hq)⟩))
        · exact .inr (.inr (.inr ((RtReach.of_kept hk2).rtMem hq)))
      · rcases hw with hw | hw | hw
        · exact (hsegF k hk q hr).1 hw
        · exact (hsegF k hk q hr).2 hw
        · exact hppFar q (.inr (.inr (.inr ⟨k, hk, hr⟩))) hw
    · -- The pool between two dispatches again.
      intro _ p' wp' hpp'
      obtain ⟨rfl, rfl⟩ := poolAt_unique hpp.pre.pool hpp'.pre.pool
      refine ⟨hpa4, fun q hq ↦ ?_⟩
      have hpm : PoolMem p wp T d q := ⟨hT2, .inr (.inl hq)⟩
      have hnp : ¬ InRange p poolBytes q :=
        not_inRange_of_apart hpp.pre.workers (PoolAt.bytes hpp.pre.pool).2 (PoolAt.array hpp.pre.pool).2 hq
      rw [hs4 q hnp, keepD q (hppOff q hpm) (hpM q hpm) (hpp.lowPool q hpm) hnp
        fun k hk hr ↦ hppFar q (.inr (.inr (.inr ⟨k, hk, hr⟩))) hpm]
      exact harr2 q hq
  · -- The inline path.
    obtain ⟨hlt, hk2, hs2, hfw2, hdf2, hbr⟩ := hi
    -- The pool and the statics outside the stack and `IN_TASK`.
    have hpoolS : 2 ≤ T → ∀ p wp, PPool cntVt S R it cell p wp T σ d → ∀ q,
        PoolMem p wp T d q ∨ Statics q → ¬ (stk R S q ∨ InRange it 1 q) := by
      rintro hT p wp hpp q (hq | hq) (hs | hi)
      · exact hpp.lowPool q hq hs
      · exact hpp.pre.itApart (eq_of_inRange_one hi ▸ hq)
      · exact hc.statLow q hq hs
      · exact hc.itStatics (eq_of_inRange_one hi ▸ hq)
    rcases hbr with ⟨hpc2, hL0, hrsp2, hrax2⟩ | ⟨hpc2, hL0, hret2, hrsp2, hrdi2, hrsi2, hrdx2, hinv2,
      hrt2, htls2⟩
    · -- No output.
      subst hL0
      refine .done _ (.inr (fin st2 σ lines hpc2 hrsp2 hrax2 hdf2 (RtReach.of_kept hk2)
        (RtAt.of_same hf.rt hk2 hs2 hownC hgotC) (TlsScratch.of_off hf.tls hk2 hs2 hCoff) hfw2
        (fun q hq ↦ ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero _),
          fun _ ↦ hs2 q fun h ↦ hq (h.elim .inl fun h ↦ .inr (.inl h))⟩)
        fun hT p wp hpp ↦ ⟨(hpp.pre.of_agree hT (σ' := σ) (fun q hq ↦ hs2 q (hpoolS hT p wp hpp q hq))
          hpp.pre.own).pool, fun q hq ↦ hs2 q (hpoolS hT p wp hpp q (.inl ⟨hT, .inr (.inl hq)⟩))⟩))
    · -- The inline call of the trampoline.
      set w := chunkW L T
      set n := nTasksOf L T
      have hw0 : 0 < w := chunkW_pos L T
      have hn0 : 0 < n := Nat.div_pos (by have := chunkW_le L T; omega) hw0
      have hL63 := hf.head.L63
      have hn64 : n < 2 ^ 64 := by
        have := Nat.div_le_self (L + w - 1) w
        have := chunkW_le L T
        show (L + w - 1) / w < 2 ^ 64
        omega
      have hrspm : rspOf st2.data = R - 8#64 := hrsp2
      have hjob := ProverX64V3Clmul.Pool.Fixups.fixupsTrampoline_spec (T := T) htr rt tbs off
        (S := Sd + drainFrame) (by unfold drainFrame; omega) (fixLayout R base L T sb) fixVtA fx cell
      let c : Claim := ⟨0, n, w0⟩
      have hfb := hF.fb
      have hfl := hF.lo
      have hpre : ClaimPre (Sd + drainFrame) (finishFixupsJob (R + 704#64) fixVtA w L) cell
          (FixupsInv fx (fixLayout R base L T sb)) ((fixLayout R base L T sb).J fx) (fun _ _ ↦ True) c
          st2.data := by
        refine ⟨hrdi2, by rw [hrsi2]; rfl, by rw [hrdx2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn64,
          ⟨by rw [hrspm, hfb]; have := hf.sd; omega, by rw [hrspm, hfb]; omega, fun i hi ↦ ?_⟩,
          by rw [hrspm, hfb]; have := hf.align; omega, (fixupsOff hf hrspm).2,
          hf.pub.cellW.of_agree fun i hi ↦ hs2 _ ?_, hinv2, trivial, hdf2⟩
        · rw [hrspm]
          have hw : wakeSt R (Sd + drainFrame) (R - 8#64 - BitVec.ofNat 64 (Sd + drainFrame) +
              BitVec.ofNat 64 i) := inRange_add (by have := hf.sd; have := R.isLt; unfold drainFrame at *; omega) hi
          exact hk2 _ (hf.lowOk _ (wakeSt_stk hF hf.sd hw)).1
        · rintro (hs | hin)
          · exact hf.cellLow i hi hs
          · exact hf.pub.itCell (eq_of_inRange_one hin ▸ inRange_add (by decide) hi)
      have hj := hjob hcg c ⟨hn0, Nat.le_refl _, hf.pub.w0⟩ σ lines st2.data
        ⟨hpre, ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩, hrt2, htls2, (fixupsOff hf hrspm).1⟩
      have e2 : st2 = ⟨st2.data, Kraken.label! finishFixupsTrampoline⟩ := by rw [← hpc2]
      dsimp only [finishFixupsJob] at hj
      rw [← e2] at hj
      refine Eventually.bind hj fun s3 h3 ↦ ?_
      rcases h3 with ⟨hpc3, hrsp3, σ', lines', hcp, hstep, -⟩ | hs
      swap
      · exact .done _ (.inl hs)
      obtain ⟨m3, pc3⟩ := s3
      simp only at hpc3 hrsp3 hcp hstep
      obtain ⟨hfb3, ⟨-, hk23⟩, hdf3⟩ := finishFixups_inline hw0 hfa hcp
      -- A byte the trampoline does not change: off its frame and no segment's.
      have keepT : ∀ q, OffRt σ T tbs off lines q → (d.get? q).isSome → ¬ wakeSt R (Sd + drainFrame) q →
          (∀ k < L, ¬ segReg fx k q) → m3.dmem.get? q = st2.data.dmem.get? q := by
        intro q hoff hm hns hn
        refine (hfb3 q ?_).2 hn
        rintro (hsc | ⟨hrm, -⟩)
        · exact hns (scratch_wakeSt hrspm hsc)
        · exact not_rtMem hoff hm ((RtReach.of_kept hk2).rtMem hrm)
      have hrsp3' : reg m3 .rsp = R := by
        show rspOf m3 = R
        rw [hrsp3, hrspm, BitVec.sub_add_cancel]
      have hfw3 : FWords finOs R d m3.dmem := hfw2.trans fun o ho i hi ↦ by
        have hst := (hfrS o ho i hi).1
        exact keepT _ (hf.rtOff _ (.inl hst)) (hf.lowOk _ hst).1 (not_wakeSt_off hF hf.sd (hfrS o ho i hi).2)
          (hf.frameSeg _ hst)
      have hfm3 : Mapped m3.dmem (R - 8#64) 2456 := fun i hi ↦
        hk23 _ (hk2 _ (hf.lowOk _ (hF.frame_stk hi)).1)
      rw [hpc3, hret2]
      refine (pub_ret hp hF rfl hrsp3' hfm3 (hfw3.word (o := 64) (by decide) hf.head.wIt)).mono
        fun s4 ⟨hpc4, hd4, hrsp4, hrax4, hdf4⟩ ↦ .inr ?_
      have r2 : RtReach T σ lines d σ' lines' m3.dmem :=
        (RtReach.of_kept hk2).trans (RtReach.of_rtStep hstep hk23) hLA hlv
      have hrax : reg s4.data .rax = it := hrax4.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      -- The pool and the statics, kept by the inline call.
      have hpk : 2 ≤ T → ∀ p wp, PPool cntVt S R it cell p wp T σ d → ∀ q,
          PoolMem p wp T d q ∨ Statics q → m3.dmem.get? q = d.get? q := by
        intro hT p wp hpp q hq
        obtain ⟨pf, wpf, hppf, -, hfarf⟩ := hf.pool hT
        obtain ⟨rfl, rfl⟩ := poolAt_unique hpp.pre.pool hppf.pre.pool
        obtain ⟨p', wp', hpp', hoff', -⟩ := hc.pool hT
        obtain ⟨rfl, rfl⟩ := poolAt_unique hpp.pre.pool hpp'.pre.pool
        rw [keepT q ?_ ?_ ?_ ?_]
        · exact hs2 q (hpoolS hT p wp hpp q hq)
        · rcases hq with hq | hq
          · exact hoff' q hq
          · exact hc.statOff q hq
        · rcases hq with hq | hq
          · exact PoolAt.memMapped hpp.pre.pool hq
          · exact hstatM q hq
        · exact fun hw ↦ hpoolS hT p wp hpp q hq (.inl (wakeSt_stk hF hf.sd hw))
        · intro k hk hr
          rcases hq with hq | hq
          · exact hfarf q (.inr (.inr (.inr ⟨k, hk, hr⟩))) hq
          · exact hseg q (.inr (.inr (.inl hq))) k hk hr
      refine fin s4 σ' lines' hpc4 hrsp4 hrax (hdf4.trans hdf3) (by rw [hd4]; exact r2)
        (by rw [hd4]; exact hstep.1) (by rw [hd4]; exact hstep.2.1) (by rw [hd4]; exact hfw3) ?_ ?_
      · rw [hd4]
        refine FixupsBytes.frame hfa hs2 hfb3 (W2 := fun _ ↦ False) (fun _ _ ↦ rfl)
          (fun q hq ↦ hq.elim .inl fun h ↦ .inr (.inl h)) (fun _ h ↦ h.elim) (fun q hq ↦ ?_)
          fun k hk q hr hw ↦ hw.elim (hsegF k hk q hr).1 (hsegF k hk q hr).2
        rcases hq with hsc | ⟨hrm, -⟩
        · exact .inl (wakeSt_stk hF hf.sd (scratch_wakeSt hrspm hsc))
        · exact .inr (.inr (.inr ((RtReach.of_kept hk2).rtMem hrm)))
      · intro hT p wp hpp
        rw [hd4]
        exact ⟨(hpp.pre.of_agree hT (σ' := σ) (hpk hT p wp hpp) hpp.pre.own).pool,
          fun q hq ↦ hpk hT p wp hpp q (.inl ⟨hT, .inr (.inl hq)⟩)⟩

end

end

end ProverX64V3Clmul.Pool.FinishCall
