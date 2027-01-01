module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.FirstCall
public import ProverAsm.Bus.X64.Products.Slots.Tramp.Epi
public import ProverAsm.Runtime.FirstDispatch

/-!
# A slot trampoline's contract

`slot_jobSpec`: a `drain_into_slots` trampoline (`TrampCode`), placed in the program, meets
`SlotJobSpec` for its closure's tasks, given the closure's contract (`SlotTaskSpec`) and its outputs
(`OutsOk`). A claim's run: the entry and `__tls_get_addr` (`entry_run`), the worker's chunk (`b1_run`),
the slot taken (`b23_run`), the first task (`head_set` or `head_clear`), the loop (`loop_run`), the
epilogue (`epi_run`). Memory outside the slot is the claim's tasks' outputs on the memory at the
claim's start but for the scratch stack and what `__tls_get_addr` changed (the runtime's memory,
what was unmapped); `__tls_get_addr` keeps the live blocks, so no block is new (`NewLive`), and the
workers' scratches are untouched.
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime
open ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open LeanVM.Parameters

public section

theorem length_outBytes (xs : List E) : (outBytes xs).length = 8 + 24 * xs.length := by
  rw [outBytes, List.length_append, SlotView.length_flatMap_toBytes]
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

/-- The bytes the claim puts in its slot are the epilogue's. -/
theorem slotBytes_eq {y : SlotView} {val : Nat → List E} {c : Claim} {d dT : DataMem}
    (h : y.vals d (y.slot c.worker) = y.vals dT (y.slot c.worker)) :
    y.slotBytes val c d = outBytes (acc y val c dT c.stop) := by
  unfold SlotView.slotBytes outBytes acc accAt
  rw [h]

variable [Host]

/-- **The state in which `__tls_get_addr` returns** to the trampoline. -/
structure AtB1 (tc : TrampCode) (k S : Nat) (y : SlotView) (tb : BitVec 64) (O : BitVec 64 → Prop) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + tc.o 1)
  rsp : rspOf st.data = fb (3 * tc.m3) m + 8#64
  rbx : reg st.data .rbx = reg m .rdx
  r15 : reg st.data .r15 = reg m .rsi
  r14 : reg st.data .r14 = y.data
  r12 : reg st.data .r12 = y.v
  rax : reg st.data .rax = tb
  mem : MemOk (3 * tc.m3) S O m st.data.dmem
  df : st.data.df = false

/-- **The claim's return** `st`, its memory against the memory `dT` that `__tls_get_addr` left: the slot with the tasks' values added, the tasks'
outputs, and the stack. -/
structure ClaimRet (tc : TrampCode) (S : Nat) (y : SlotView) (val : Nat → List E) (out : Nat → DataMem → DataMem) (c : Claim) (m : MachineData)
    (dT : DataMem) (st : MachineState) : Prop where
  pc : st.pc = retOf m
  rsp : rspOf st.data = rspOf m + 8#64
  sv : ∀ r, calleeSaved r = true → reg st.data r = reg m r
  slot : ∀ i < 8 + 32 * (3 * tc.m3), st.data.dmem.get? (y.slot c.worker + BitVec.ofNat 64 i) = some ((outBytes (acc y val c dT c.stop)).getD i 0)
  rest : ∀ p, ¬ y.SlotB c.worker p → ¬ Low m S p → st.data.dmem.get? p = (eT out c dT c.stop).get? p
  kept : Kept dT st.data.dmem
  df : st.data.df = false

/-- **The claim from `__tls_get_addr`'s return to its own**: the worker's chunk (`b1_run`), the slot taken (`b23_run`), the first task (`head_set` or
`head_clear`), the loop (`loop_run`), the epilogue (`epi_run`). -/
theorem claim_run {C : WConf} {tc : TrampCode} {k : Nat} (hp : Placed tc.code k) {Stp : MachineState → Prop} {rt : Runtime} {S S' : Nat} {cell tb : BitVec 64}
    (hcell : tb + addrOf dtpoff = cell) {y : SlotView} (hstride : y.stride = tc.stride) {tasks : Nat} {P : DataMem → Prop} {inputs W W₀ O : BitVec 64 → Prop}
    {val : Nat → List E} {out : Nat → DataMem → DataMem} {outs : Nat → List (BitVec 64 × Nat)} {Q : Nat → DataMem → Prop} {c : Claim} {m : MachineData}
    [FrW C S y c m] [OutW C outs c] [OutIn W outs c] (hcl : SlotTaskSpec C Stp rt S' tc.cl y tasks P inputs val outs Q) (hok : OutsOk y tasks W₀ val out outs Q)
    (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W O c m) (hg : GotIn O m.dmem) {st1 : MachineState} (h1 : AtB1 tc k S y tb O m st1)
    (hdd1 : rt.DataOk (ClaimW y c.worker S W m) st1.data.dmem) :
    Eventually C.tr (fun st ↦ ClaimRet tc S y val out c m st1.data.dmem st ∨ Stp st) st1 := by
  obtain ⟨hpc1, hsp1, hbx1, hr151, hr141, hr121, hrax1, hT1, hdf1⟩ := h1
  have hrt := hg
  have hc := hx.claim
  have hrdx := hx.rdx
  have hrsi := hx.rsi
  have hrdx' : reg m .rdx = BitVec.ofNat 64 c.stop := by rw [← hrdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrsi' : reg m .rsi = BitVec.ofNat 64 c.start := by rw [← hrsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine Eventually.bindR (b1_run hp hx hx.cellNW hcell hT1 hpc1 hsp1 hr121 hrax1)
    fun st2 ⟨hpc2, hmem2, hsp2, hr122, hrax2, hkeep2, hdf2⟩ ↦ ?_
  have hT : MemOk (3 * tc.m3) S O m st2.data.dmem := by rw [hmem2]; exact hT1
  set dT := st2.data.dmem with hdT
  have hdd : rt.DataOk (ClaimW y c.worker S W m) dT := by rw [hmem2]; exact hdd1
  have hbx2 : reg st2.data .rbx = BitVec.ofNat 64 c.stop := by rw [hkeep2 .rbx (by simp), hbx1, hrdx']
  have hr152 : reg st2.data .r15 = BitVec.ofNat 64 c.start := by rw [hkeep2 .r15 (by simp), hr151, hrsi']
  have hr142 : reg st2.data .r14 = y.data := by rw [hkeep2 .r14 (by simp), hr141]
  have hdfB : st2.data.df = false := hdf2.trans hdf1
  have hstop : c.stop < 2 ^ 64 := by rw [← hrdx]; exact (reg m .rdx).isLt
  have hstart : c.start < 2 ^ 64 := by have := hc.1; omega
  have hbxN : (reg st2.data .rbx).toNat = c.stop := by
    rw [hbx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop]
  have hr15N : (reg st2.data .r15).toNat = c.start := by
    rw [hr152, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstart]
  -- To the epilogue: the first task by the slot's tag bit, then the loop.
  have hafter : ∀ st4, (FirstAt tc S y val out c m dT st4 ∧
      (st4.pc = Host.addrOf (k + tc.o 9) ∧ c.start + 1 < c.stop ∨
        (st4.pc = Host.addrOf (k + tc.o 6) ∨ st4.pc = Host.addrOf (k + tc.o 12)) ∧
          c.start + 1 = c.stop)) ∨ Stp st4 →
      Eventually C.tr (fun st ↦ EpiAt tc k S y val out c m dT st ∨ Stp st) st4 := by
    rintro st4 (⟨hF, ⟨hpc4, hlt⟩ | ⟨hpc4 | hpc4, heq⟩⟩ | hs)
    · exact Eventually.bindR (first_b9 hp hx hok hT hF hpc4 hlt) fun st5 h5 ↦
        loop_run hp hcl hok hx hrt hT hdd _ _ st5 rfl h5
    · exact Eventually.monoR (first_b6 hp hx hok hT hF hpc4 heq) fun _ h ↦ .inl h
    · exact .done _ (.inl (hF.epi hpc4 heq))
    · exact .done _ (.inr hs)
  have hepi : Eventually C.tr (fun st ↦ EpiAt tc k S y val out c m dT st ∨ Stp st) st2 := by
    by_cases htag : wordOf dT (y.slot c.worker) 8 % 2 = 1
    · refine Eventually.bindR (b23_run hp hx hstride hT (Host.addrOf (k + tc.o 4 + (tc.b 4).length)).toBitVec
        hpc2 hsp2 hr122 hr142 hrax2 hbxN hr15N) fun st3 ⟨hm3, hpc3⟩ ↦ ?_
      rw [ite_eq_left_of_eq_true _ _ (eq_true htag)] at hpc3
      refine Eventually.bindR (head_set hp hcl hok hx hrt hT hdd hstride hrax2 hbx2 hr152 htag hm3 hpc3
        (hm3.df.trans hdfB)) fun st4 h4 ↦ hafter st4 ?_
      rcases h4 with ⟨hF, h | ⟨hpc, he⟩⟩ | hs
      · exact .inl ⟨hF, .inl h⟩
      · exact .inl ⟨hF, .inr ⟨.inl hpc, he⟩⟩
      · exact .inr hs
    · refine Eventually.bindR (b23_run hp hx hstride hT (Host.addrOf (k + tc.o 7 + (tc.b 7).length)).toBitVec
        hpc2 hsp2 hr122 hr142 hrax2 hbxN hr15N) fun st3 ⟨hm3, hpc3⟩ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h htag] at hpc3
      refine Eventually.bindR (head_clear hp hcl hok hx hrt hT hdd hstride hrax2 hbx2 hr152 htag hm3 hpc3
        (hm3.df.trans hdfB)) fun st4 h4 ↦ hafter st4 ?_
      rcases h4 with ⟨hF, h | ⟨hpc, he⟩⟩ | hs
      · exact .inl ⟨hF, .inl h⟩
      · exact .inl ⟨hF, .inr ⟨.inr hpc, he⟩⟩
      · exact .inr hs
  refine Eventually.bindR hepi fun stE hE ↦ hE.elim (fun h2 ↦ ?_) fun hs ↦ .done _ (.inr hs)
  refine Eventually.monoR (epi_run hp hx hok hT h2) fun st' ⟨hpc', hsp', hsv', hsl', hso', hk', hdf'⟩ ↦ .inl ?_
  rw [← hmem2]
  exact ⟨hpc', hsp', hsv', hsl', fun p hs hl ↦ (hso' p hs).trans (h2.mid.1 p fun h ↦ h.elim hl hs),
    fun q hq ↦ hk' q (h2.mid.2 q (eT_kept hok.loc _ q hq)), hdf'⟩

/-- **A slot trampoline's contract** (`SlotJobSpec`): `tc` placed at `k` and the job's trampoline;
under `__tls_get_addr`'s contract on the dispatcher's block `tb` (`WORKER_ID` at `tb + @DTPOFF`, the
word `cell`, which does not wrap around), its procedure linkage table entry a jump through its GOT
slot (`PltJmp`); the slots `tc`'s (`stride`, `k` values of `4/3 n` words); the closure's contract on
the tasks with `S'` bytes of stack, `S' + fr n ≤ S`, and its outputs as `OutsOk` says. -/
theorem slot_jobSpec {tc : TrampCode} {k : Nat} (hp : Placed tc.code k) {i : Fin 6}
    (hentry : trampoline i = tc.entry) {Stp : MachineState → Prop} {rt : Runtime} {S S' dtp : Nat} {cell tb : BitVec 64}
    (htls : TlsGetAddrSpec rt S' tb) (hplt : PltJmp "__tls_get_addr")
    (hcell : tb + addrOf dtpoff = cell) (hcellNW : cell.toNat + 8 ≤ 2 ^ 64)
    (hS : S' + fr (3 * tc.m3) ≤ S) {y : SlotView} (hstride : y.stride = tc.stride)
    (hk : 3 * y.k = 4 * (3 * tc.m3)) {vt : BitVec 64} {tasks : Nat} {P : DataMem → Prop}
    {inputs W : BitVec 64 → Prop} {val : Nat → List E} {out : Nat → DataMem → DataMem}
    {outs : Nat → List (BitVec 64 × Nat)} {Q : Nat → DataMem → Prop}
    (hcl : SlotTaskSpec .seq Stp rt S' tc.cl y tasks P inputs val outs Q) (hok : OutsOk y tasks W val out outs Q) :
    SlotJobSpec Stp rt S dtp cell i y vt tasks P inputs val out W := by
  rintro tbs - c hc σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, hal, hJ, hcw, ⟨hinv, hro, hreads, hap, hwsl, hmp⟩, -, hdf⟩,
    -, hrt, hts, hoff⟩
  have hup : ∀ {p}, JS y c.worker cell inputs W p → y.J cell p ∨ RodataBytes p ∨ inputs p ∨ W p := fun h ↦
    h.imp_left fun h ↦ h.imp_left (SlotView.slotB_in hinv.2.2.2.1 hc.2.2)
  have : OutIn W outs c := ⟨fun i _ h p hp ↦ hok.inW i (lt_of_lt_of_le h hc.2.1) p hp⟩
  have hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ.own c m :=
    { hS, hk, cellNW := hcellNW, hn := by have := tc.m3_pos; omega, st := hst, al := hal, inv := ⟨hinv.1, fun i hi ↦ ProverX64V3Clmul.Runtime.Mapped.get_of_inRange hinv.2.1 (SlotView.slotB_in hinv.2.2.2.1 hc.2.2 (inRange_add_lt hi (by
        have := hinv.2.2.1; have := hinv.2.2.2.1; have := Nat.le_mul_of_pos_right y.stride (Nat.zero_lt_of_lt hc.2.2); omega))), hinv.2.2⟩, ro := hro,
      reads := hreads, ap := hap, wsl := hwsl, mp := hmp, claim := hc, cw := hcw, J := fun p hp h ↦ hJ p hp (hup h),
      offRt := fun p hp ↦ (hoff p (hp.imp_left hup)).1,
      offGot := fun p hp ↦ (hoff p (hp.imp_left fun h ↦ h.elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr (.inr (.inr h)))).2.1, rdi := hrdi, rsi := hrsi, rdx := hrdx,
      df := hdf }
  have hent : Kraken.label! (trampoline i) = Host.addrOf (k + tc.o 0) := by
    rw [hentry]; exact hp.label tc.entry_at
  change Eventually _ _ ({ data := m, pc := Kraken.label! (trampoline i) } : MachineState)
  rw [hent]
  refine Eventually.bind (entry_run hp htls hplt hx hrt) fun st1 ⟨hpc1, hsp1, hbx1, hr151, hr141, hr121,
    hrax1, hT1, hH1, hdf1, σ', hinv', hlive', hgot', hthr, hkl, hown'⟩ ↦ ?_
  have hT := hT1
  set dT := st1.data.dmem with hdT
  have hdd : rt.DataOk (ClaimW y c.worker S W m) dT := Runtime.DataOk.of_inv hinv' fun p hp ho ↦ by
    have hjs : scratchRet m S p ∨ JS y c.worker cell inputs W p :=
      hp.imp id fun h ↦ h.elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr (.inr (.inr h))
    rcases hown' p ho with h | h
    · exact hx.offRt p hjs.symm h
    · refine absurd h ?_
      rw [Option.isNone_iff_eq_none]
      intro hn
      rcases hjs with h | h
      · have hi := hst.2.2 (p - (rspOf m - BitVec.ofNat 64 S)).toNat h
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel, hn] at hi
        exact absurd hi (by decide)
      · have hi := hx.JS_mapped h
        rw [hn] at hi
        exact absurd hi (by decide)
  have : FrW .seq S y c m := ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  have : OutW .seq outs c := ⟨fun _ _ _ _ _ ↦ trivial⟩
  have hgi : GotIn σ.own m.dmem := ⟨fun l hl ↦ hrt.2.2.1 l ((show ["memcpy", "memset"].Sublist runtimeSyms by decide).subset hl),
    hrt.2.2.2.2.sublist (by decide)⟩
  refine Eventually.bind (claim_run (C := .seq) hp hcell hstride hcl hok hx hgi (st1 := st1)
    ⟨hpc1, hsp1, hbx1, hr151, hr141, hr121, hrax1, hT1, hdf1⟩ hdd) fun st' h' ↦ h'.elim (fun hR ↦ ?_) fun hs ↦ .done _ (.inr hs)
  obtain ⟨hpc', hsp', hsv', hsl', hout, hkT, hdf'⟩ := hR
  refine .done _ (.inl ⟨hpc', hsp', σ', lines, ⟨⟨_, rfl, ?_⟩, ⟨hsv', ?_⟩, hdf', ?_⟩, ?_, fun _ h ↦ (nomatch h)⟩)
  all_goals
    have hloc := hok.loc
    have hsl := hx.slot_lt
    have hk24 : 8 + 24 * y.k = 8 + 32 * (3 * tc.m3) := hx.slotB_len
    have hJdT : ∀ p, JS y c.worker cell inputs W p → dT.get? p = m.dmem.get? p := fun p hp ↦ hx.JS_dT hT hp
    have hWJS : ∀ j, j < c.stop → ∀ p, InRegions (outs j) p → JS y c.worker cell inputs W p := fun j hj p h ↦
      .inr (.inr (.inr (hok.inW j (lt_of_lt_of_le hj hc.2.1) p h)))
    have hkeptT : KeptOff σ.own m.dmem st'.data.dmem := fun q hno hq ↦
      hkT q (hT.kept q hno hq)
    have hnoNew : ∀ p, ¬ NewLive σ σ' y.T lines lines p := fun p ⟨b, hb, hnew, hnl, _⟩ ↦
      hnew.elim (fun h ↦ h (hkl ▸ hb)) (fun ⟨j, hj, he⟩ ↦ hnl j hj he)
    have hlowS : ∀ p, Low m S p → scratch m S p := fun p h ↦ by
      rw [low_iff hx] at h; rw [scratch_iff hx.st]; omega
    have hlowR : ∀ p, Low m S p → scratchRet m S p := fun p h ↦ by
      rw [low_iff hx] at h; rw [scratchRet_iff hx.st]; omega
  · -- The claim's effect.
    intro p hp
    have hns : ¬ scratch m S p := fun h ↦ hp (.inl h)
    have hno : ¬ σ.own p := fun h ↦ hp (.inr ⟨.inl h, hnoNew p⟩)
    have hmp : (m.dmem.get? p).isSome := by
      cases hq : m.dmem.get? p
      · exact absurd ⟨.inr (.inl (by rw [hq]; rfl)), hnoNew p⟩ (fun h ↦ hp (.inr h))
      · rfl
    have hvals : y.vals (loopEff out c m.dmem) (y.slot c.worker) = y.vals dT (y.slot c.worker) :=
      SlotView.vals_congr fun q hq ↦ by
        rw [loopEff_same hloc c m.dmem fun ⟨j, _, hj, hw⟩ ↦ hwsl q (hok.inW j (lt_of_lt_of_le hj hc.2.1) q hw)
          (hx.slotB_slots hq), hJdT q (hx.slotB_JS hq)]
    by_cases hs : y.SlotB c.worker p
    · have hpi : p = y.slot c.worker + BitVec.ofNat 64 (p - y.slot c.worker).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hlt : (p - y.slot c.worker).toNat < 8 + 32 * (3 * tc.m3) := by
        have := hs; unfold SlotView.SlotB InRange at this; omega
      rw [SlotView.get?_slotEff (by omega), slotBytes_eq hvals, length_outBytes,
        length_accAt hok.len _ (SlotView.length_vals _ _), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hpi,
        hsl' _ hlt, ← hpi]
    · rw [SlotView.slotEff_same (by omega) _ _ _ hs, hout p hs fun h ↦ hns (hlowS p h), eT_stop]
      by_cases hj : JS y c.worker cell inputs W p
      · exact loopEff_agree hloc c (hJdT p hj)
      · have hnw : ¬ ∃ j, c.start ≤ j ∧ j < c.stop ∧ InRegions (outs j) p := fun ⟨j, _, hj', hw⟩ ↦
          hj (hWJS j hj' p hw)
        rw [loopEff_same hloc c dT hnw, loopEff_same hloc c m.dmem hnw]
        exact hT.same p hns hno hmp
  · exact fun q hno hq ↦ hkeptT q (fun h ↦ hno (.inl h)) hq
  · -- The hole: the entry and `__tls_get_addr` leave it alone (`entry_run`); then the claim writes
    -- only its stack, its slot and its tasks' outputs, data memory.
    refine hH1.trans (HoleKept.of_sameOutside (m := st1.data)
      (R := fun p ↦ Low m S p ∨ y.SlotB c.worker p ∨ ∃ j, c.start ≤ j ∧ j < c.stop ∧ InRegions (outs j) p)
      (fun p hp ↦ ?_) fun p h ↦ hT.kept p ?_ ?_)
    · rw [hout p (fun h ↦ hp (.inr (.inl h))) (fun h ↦ hp (.inl h))]
      exact eT_same hloc fun j h1 h2 hw ↦ hp (.inr (.inr ⟨j, h1, h2, hw⟩))
    · rcases h with h | h | ⟨j, _, hj, hw⟩
      · exact hx.offRt p (.inr (hlowR p h))
      · exact hx.offRt p (.inl (hx.slotB_JS h))
      · exact hx.offRt p (.inl (hWJS j hj p hw))
    · rcases h with h | h | ⟨j, _, hj, hw⟩
      · have := (low_iff hx).mp h
        have hi := hst.2.2 (p - (rspOf m - BitVec.ofNat 64 S)).toNat (by
          rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := hst.1; omega)
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hi
      · exact hx.JS_mapped (hx.slotB_JS h)
      · exact hx.JS_mapped (hWJS j hj p hw)
  · -- The runtime's state: `σ'` after `__tls_get_addr`, the scratches' lines unchanged.
    let Ch : BitVec 64 → Prop := fun p ↦ Low m S p ∨ y.SlotB c.worker p ∨
      ∃ j, c.start ≤ j ∧ j < c.stop ∧ InRegions (outs j) p
    have hCoff : ∀ p, Ch p → ¬ σ.own p ∧ GotApart p 1 ∧ (m.dmem.get? p).isSome := by
      rintro p (h | h | ⟨j, _, hj, hw⟩)
      · refine ⟨hx.offRt p (.inr (hlowR p h)), hx.offGot p (.inr (hlowR p h)), ?_⟩
        have := (low_iff hx).mp h
        have hi := hst.2.2 (p - (rspOf m - BitVec.ofNat 64 S)).toNat (by
          rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := hst.1; omega)
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hi
      · exact ⟨hx.offRt p (.inl (hx.slotB_JS h)), hx.offGot p (.inl (.inl (hx.slotB_slots h))),
          hx.JS_mapped (hx.slotB_JS h)⟩
      · have hjs := hWJS j hj p hw
        exact ⟨hx.offRt p (.inl hjs), hx.offGot p (.inl (.inr (hok.inW j (lt_of_lt_of_le hj hc.2.1) p hw))), hx.JS_mapped hjs⟩
    have hso : SameOutside dT st'.data.dmem Ch := fun p hp ↦ by
      rw [hout p (fun h ↦ hp (.inr (.inl h))) (fun h ↦ hp (.inl h))]
      exact eT_same hloc fun j h1 h2 hw ↦ hp (.inr (.inr ⟨j, h1, h2, hw⟩))
    have hown : ∀ p, σ'.own p → ¬ Ch p := fun p ho hC ↦ by
      obtain ⟨hno, -, hm⟩ := hCoff p hC
      rcases hown' p ho with h | h
      · exact hno h
      · rw [Option.isNone_iff_eq_none] at h; rw [h] at hm; exact absurd hm (by decide)
    have hin1 : ∀ x : BitVec 64, InRange x 1 x := fun x ↦ by simp [InRange]
    refine ⟨⟨rt.inv_frame σ' dT _ hinv' fun p hp ↦ hso p (hown p hp),
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hlive' hkT,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgot' hso fun l hl j hj h ↦
        (hCoff _ h).2.1 l hl j hj (hin1 _)⟩,
      fun j hj ↦ ?_, fun j hj p hp ↦ .inr (.inr ⟨j, hj, hp⟩), fun b hb _ ↦ by rw [hkl]; exact hb,
      fun p hp ↦ (hown' p hp).elim .inl fun h ↦ .inr (.inl h), fun b hb hn ↦ absurd (hkl ▸ hb) hn, hthr⟩
    obtain ⟨hsa, hlv, hdis, hcown, htls, htw, hnl⟩ := hts j hj
    have hsoM : SameOutside m.dmem st'.data.dmem (fun p ↦ scratch m S p ∨ σ.own p ∨
        (m.dmem.get? p).isNone ∨ Ch p) := fun p hp ↦ by
      rw [hso p fun h ↦ hp (.inr (.inr (.inr h)))]
      refine hT.same p (fun h ↦ hp (.inl h)) (fun h ↦ hp (.inr (.inl h))) ?_
      cases hq : m.dmem.get? p
      · exact absurd (by rw [hq]; rfl) fun h ↦ hp (.inr (.inr (.inl h)))
      · rfl
    have hscrOwn : ∀ q, InScratch (scratchCell (tbs j) dtp) (lines j) q → ¬ σ.own q := fun q hq ↦ by
      rcases hq with hq | hq
      · exact (hcown q hq).1
      · have hpos : 0 < (lines j).2 := by
          by_contra hz
          rw [Nat.not_lt, Nat.le_zero] at hz
          simp [InRange, lineBlock, hz] at hq
        have e : q = (lineBlock (lines j)).1 + BitVec.ofNat 64 (q - (lineBlock (lines j)).1).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        rw [e]
        exact hrt.2.1.1 _ (hlv hpos) _ hq
    refine ⟨ScratchAt.of_inScratch hsa (fun q hq hm ↦ hkeptT q (hscrOwn q hq) hm) hsoM fun q hq hm h ↦ ?_,
      fun h ↦ by rw [hkl]; exact hlv h, hdis, fun q hq ↦ ⟨fun h ↦ ?_, (hcown q hq).2⟩, by rw [hthr.1]; exact htls,
      fun p hp ↦ ?_, fun p hp b hb ↦ hnl p hp b (by rwa [hkl] at hb)⟩
    · have hq' : InScratch (scratchCell (tbs j) dtp) (lines j) (scratchCell (tbs j) dtp + BitVec.ofNat 64 q) :=
        .inl (inRange_self_add hq (by decide))
      rcases h with h | h | h | h
      · exact (hoff _ (.inr (by rw [scratchRet_iff hx.st]; rw [scratch_iff hx.st] at h; omega))).2.2 j hj hq'
      · exact (hcown _ (inRange_self_add hq (by decide))).1 h
      · simp_all
      · rcases h with h | h | ⟨j', _, hj', hw⟩
        · exact (hoff _ (.inr (hlowR _ h))).2.2 j hj hq'
        · exact (hoff _ (.inl (hup (hx.slotB_JS h)))).2.2 j hj hq'
        · exact (hoff _ (.inl (hup (hWJS j' hj' _ hw)))).2.2 j hj hq'
    · rcases hown' q h with h | h
      · exact (hcown q hq).1 h
      · have := hsa.2.2.2.2.2.2.2.2.1 (q - scratchCell (tbs j) dtp).toNat hq
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
        simp_all
    · obtain ⟨hm, hno, hap⟩ := htw p hp
      refine ⟨hkeptT p hno hm, fun h ↦ ?_, hap⟩
      rcases hown' p h with h | h
      · exact hno h
      · rw [Option.isNone_iff_eq_none] at h; rw [h] at hm; exact absurd hm (by decide)

end

end ProverAsm.Bus.X64.Products.Tramp
