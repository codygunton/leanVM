module

public import ProverAsm.Whir.Rec.Commit.Copy
public import ProverAsm.Whir.Rec.Kit.GrindBack
public import ProverX64V3Clmul.Mle.FillTab.Bridge
public import ProverX64V3Clmul.Mle.PackedEq.Call
public import ProverX64V3Clmul.Mle.EqTab.Contract
import ProverAsm.Heavy

/-!
# `eq_table` inside the recursive prover: its dispatch

- `eqDisp_parts`: at a cut, what `fill_eq_table`'s dispatch asks of the pool, the threads and the read-only data (`DispParts`), with the regions lent to the call.
- `dispatchRt_new`: a dispatch that also hands out the blocks `extra`, as `DispatchRt`.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt DispParts mleDisp mleDisp_it vtLabel line_mem)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.EqEval (spillWord)
open ProverX64V3Clmul.Mle.FillTab (AreaRo)
open ProverX64V3Clmul.KeccakGkr (Frame not_isNone_of_isSome)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The tables that `eq_table` and its callees read. -/
def eqTabs : List (Label × List UInt8) :=
  [(".LCPI758_0", shuffleA ++ shuffleA), (".LCPI758_1", shuffleA), (".LCPI759_0", shuffleA ++ shuffleA), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", [1, 0, 0].flatMap LeanVM.Protocol.KeccakHash.wordBytes)]

/-- The read-only data that `eq_table` and its dispatch read. -/
def eqRo [Kraken.Labels] : List (BitVec 64 × Nat) := tableRegions eqTabs ++ vtableRegions (dispatchVtables fillEqVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]

end

public section

theorem eqTabs_sub : ∀ t ∈ eqTabs, t ∈ recTables ++ calleeTables := by heavy_decide

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {rs : List (BitVec 64 × Nat)}

theorem eqRo_sub : ∀ r ∈ (eqRo : List (BitVec 64 × Nat)), r ∈ (readOnly : List (BitVec 64 × Nat)) := fun r hr ↦ by
  unfold eqRo at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, eqTabs_sub t ht, rfl⟩))
    · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ ?_))
      unfold vtableRegions dispatchVtables at hr ⊢
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨w, List.mem_append_right _ hw, rfl⟩, rfl⟩
  · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))))
    unfold tlsIndexRegions at hr ⊢
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    exact .inl hr

theorem eqRo_pos : ∀ r ∈ (eqRo : List (BitVec 64 × Nat)), 0 < r.2 := fun r hr ↦ by
  unfold eqRo at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      have h : ∀ t ∈ eqTabs, 0 < t.2.length := by decide +kernel
      exact h t ht
    · unfold vtableRegions dispatchVtables at hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact Nat.succ_pos _
  · unfold tlsIndexRegions at hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact Nat.succ_pos _

/-- **`fill_eq_table`'s dispatch at a cut.** -/
theorem eqDisp_parts (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S) (hL : Lent S Sr a.ps own m0 m rs) (h0 : ∀ r ∈ rs, 0 < r.2)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) :
    DispParts rt Sr σ' T pool wp cell { sc with lines := lines' } (rs ++ [(tb + addrOf inTaskDtpoffLabel, 1)]) eqRo (eqRo ++ [(TranscriptTier.panicCountAddr, 8)]) m ∧ TablesAt m Sr eqTabs := by
  have H := home_of hE hI htb
  have hS : 48 ≤ S := Nat.le_trans (by decide : 48 ≤ recFrame + 8) (by omega)
  have h8 : 8 ≤ recFrame + 8 := by omega
  have R : RoAt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 eqRo := (ro_of hE hI).sub eqRo_sub
  have hcp : CalleesPre S σ T pool wp tb cell recTables _ m0 := hE.pre.2.2.2.2.1
  obtain ⟨-, -, htab, -, -, -, hvt, htm, htw, -, -⟩ := hcp
  obtain ⟨t1, t2, t3, t4, t5⟩ := hk.task_now H (fun hx ↦ hI.inTaskOff (.inl hx)) h8 hSr
  have hit1 : ∀ q, InRange (tb + addrOf inTaskDtpoffLabel) 1 q → q = tb + addrOf inTaskDtpoffLabel := fun q ↦ ProverX64V3Clmul.Mle.FillTab.eq_of_inRange_one
  have hitw : NoWrap (tb + addrOf inTaskDtpoffLabel) 1 := (tb + addrOf inTaskDtpoffLabel).isLt
  have hz : ∀ r ∈ rs, ¬ r.2 = 0 := fun r hr ↦ Nat.ne_of_gt (h0 r hr)
  have hro := hL.regionsRo H hk hS h8 hSr (fun r hr h ↦ absurd h (hz r hr)) hp R eqRo_pos fun r hr h ↦ absurd h (hz r hr)
  have hnT : ¬ InRegions (eqRo : List (BitVec 64 × Nat)) (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ (R.free _ hx).2.2.2 rfl
  have hnL : ¬ InRegions rs (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ (hL.now H hk hS hx).2.2.2.2.1 rfl
  have hsa := hL.sharedApart H hk hS h8 hSr R
  have hrtab : ∀ t ∈ eqTabs, (((Kraken.label! t.1).toBitVec, t.2.length) : BitVec 64 × Nat) ∈ (eqRo : List (BitVec 64 × Nat)) := fun t ht ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
  have htabs : TablesAt m Sr eqTabs := (R.sub fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact hrtab t ht).tablesAt H hk h8 hSr fun t ht ↦ htab t (eqTabs_sub t ht)
  have htlsM : ((addrOf inTaskTlsIndexLabel, 16) : BitVec 64 × Nat) ∈ (eqRo : List (BitVec 64 × Nat)) := List.mem_append_right _ (by simp [tlsIndexRegions])
  have hvtM : ((addrOf vtLabel, vtableCall + 8) : BitVec 64 × Nat) ∈ (eqRo : List (BitVec 64 × Nat)) := List.mem_append_left _ (List.mem_append_right _ ProverX64V3Clmul.Mle.FillTab.vtMem_fillEq)
  have hcM : ((addrOf fillConst, 32) : BitVec 64 × Nat) ∈ (eqRo : List (BitVec 64 × Nat)) := hrtab (".LCPI759_0", shuffleA ++ shuffleA) (by simp [eqTabs])
  have hv0 := hvt (vtLabel, fillTrampoline) (List.mem_append_right _ (by simp [fillEqVtables, vtLabel, fillTrampoline, fillEqVtableLabel]))
  have hw : ProverAsm.Runtime.WordAt m.dmem (addrOf fillConst) 32 fillConstWord ∧ (addrOf fillConst).toNat % 32 = 0 := by
    have h1 := ProverX64V3Clmul.Mle.MleEval.tableWord htabs (show (".LCPI759_0", shuffleA ++ shuffleA) ∈ eqTabs by simp [eqTabs])
    have e1 : ProverX64V3Clmul.Mle.MleEval.bytesVal (shuffleA ++ shuffleA) = fillConstWord := by decide +kernel
    have e2 : (shuffleA ++ shuffleA).length = 32 := by decide
    rw [e1, e2] at h1
    exact ⟨h1.1, by have := h1.2.1; rwa [show tableAlign ".LCPI759_0" = 32 by decide] at this⟩
  have hX : Scratches.tbs { sc with lines := lines' } 0 = tb := htb
  refine ⟨{
    rt := hk.rtPre H h8 hSr
    ready := hk.ready
    regions := ⟨⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, fun r hr r' hr' ↦ ?_⟩⟩, hro.2.1, fun t ht r hr ↦ ?_⟩
    scratchPre := fun q hq ⟨r, hr, hin⟩ ↦ ?_
    shared := ⟨hsa.1, hsa.2.1, hsa.2.2.1, fun q hq ↦ ?_, fun hT q hq ↦ ?_, hsa.2.2.2.2.2⟩
    rodata := fun r hr ↦ (List.mem_append.mp hr).elim (R.rodataSafe H hk r) (hk.panicSafe H r)
    offStack := fun q hq ↦ hk.scr_stack H h8 hSr hq
    panicNw := (hE.pre.2.2.2.2.1.1).1.1
    inTask := by rw [hX]; exact hk.inTask
    itMem := by rw [hX]; exact List.mem_append_right _ List.mem_cons_self
    tlsMem := ⟨htlsM, List.mem_append_left _ htlsM⟩
    tlsWord := R.word H hk (r := (addrOf inTaskTlsIndexLabel, 16)) (o := 8) htlsM (Nat.le_refl 16) htw
    tlsMapped := fun i hi ↦ (R.now H hk ⟨_, htlsM, inRange_lt' hi⟩).2.1
    vtMem := ⟨hvtM, List.mem_append_left _ hvtM⟩
    vt := ⟨R.word H hk (r := (addrOf vtLabel, vtableCall + 8)) hvtM (Nat.le_refl _) hv0.1, hv0.2⟩
    constMem := ⟨hcM, List.mem_append_left _ hcM⟩
    const := hw }, htabs⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact hro.1.1 r hr
    · obtain rfl := List.mem_singleton.mp hr
      refine ⟨offStack_of H hk h8 hSr hitw (fun q hq ↦ hit1 q hq ▸ t3) fun h ↦ absurd h Nat.one_ne_zero, fun i hi ↦ ?_, hI.inTaskGot⟩
      have : off (tb + addrOf inTaskDtpoffLabel) i = tb + addrOf inTaskDtpoffLabel := hit1 _ (inRange_lt' hi)
      rw [this]
      exact t2
  · obtain rfl := List.mem_singleton.mp hr'
    exact Fragment.apart_of_disjoint (h0 r hr) Nat.one_pos (hL r hr).1 hitw fun q h1 h2 ↦ hnL ⟨r, hr, hit1 q h2 ▸ h1⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact hro.2.2 t ht r hr
    · obtain rfl := List.mem_singleton.mp hr
      exact Fragment.apart_of_disjoint (eqRo_pos t ht) Nat.one_pos (R.off t ht).1.1 hitw fun q h1 h2 ↦ hnT ⟨t, ht, hit1 q h2 ▸ h1⟩
  · have h1 := hL.scratchPre H hk hS R q hq
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact h1 ⟨r, List.mem_append_left _ hr, hin⟩
      · obtain rfl := List.mem_singleton.mp hr
        exact t4 (hit1 q hin ▸ hq)
    · exact h1 ⟨r, List.mem_append_right _ hr, hin⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hsa.2.2.2.1 q hq
    refine ⟨h1, h2, h3, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h4 ⟨r, List.mem_append_left _ hr, hin⟩
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact h4 ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩
        · obtain rfl := List.mem_singleton.mp hr
          exact t5 (hit1 q hin ▸ hq)
      · exact h4 ⟨r, List.mem_append_right _ (List.mem_append_right _ hr), hin⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hsa.2.2.2.2.1 hT q hq
    refine ⟨h1, h2, h3, h4, fun r hr hin ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact h5 r (List.mem_append_left _ hr) hin
      · obtain rfl := List.mem_singleton.mp hr
        rw [hit1 q hin] at hq
        exact absurd hq hI.inTaskRo
    · exact hr

/-- **The constants of `fill_eq_doubling`.** -/
theorem eqTabs_consts {ts ro : List (BitVec 64 × Nat)} (h : DispParts rt Sr σ T pool wp cell sc rs ts ro m) (hts : ∀ t ∈ tableRegions eqTabs, t ∈ ts) (ht : TablesAt m Sr eqTabs) :
    WordAt m.dmem (addrOf oneConst) 16 1 ∧ AreaRo Sr σ (mleDisp T pool wp cell sc σ.thr) sc.lines m (addrOf oneConst) 16 ∧
      WordAt m.dmem (addrOf spill32) 32 spill32Word ∧ (addrOf spill32).toNat % 32 = 0 ∧ AreaRo Sr σ (mleDisp T pool wp cell sc σ.thr) sc.lines m (addrOf spill32) 32 ∧
      WordAt m.dmem (addrOf spill16) 16 spillWord ∧ (addrOf spill16).toNat % 16 = 0 ∧ AreaRo Sr σ (mleDisp T pool wp cell sc σ.thr) sc.lines m (addrOf spill16) 16 := by
  have m1 : (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", [1, 0, 0].flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∈ eqTabs := by simp [eqTabs]
  have m2 : (".LCPI758_0", shuffleA ++ shuffleA) ∈ eqTabs := by simp [eqTabs]
  have m3 : (".LCPI758_1", shuffleA) ∈ eqTabs := by simp [eqTabs]
  have l1 : ([1, 0, 0].flatMap LeanVM.Protocol.KeccakHash.wordBytes).length = 24 := by decide
  have l2 : (shuffleA ++ shuffleA).length = 32 := by decide
  have l3 : shuffleA.length = 16 := by decide
  have w2 := ProverX64V3Clmul.Mle.MleEval.tableWord ht m2
  have w3 := ProverX64V3Clmul.Mle.MleEval.tableWord ht m3
  rw [show ProverX64V3Clmul.Mle.MleEval.bytesVal (shuffleA ++ shuffleA) = spill32Word by decide +kernel, l2, show tableAlign ".LCPI758_0" = 32 by decide] at w2
  rw [show ProverX64V3Clmul.Mle.MleEval.bytesVal shuffleA = spillWord by decide +kernel, l3, show tableAlign ".LCPI758_1" = 16 by decide] at w3
  have r1 : ((addrOf oneConst, 24) : BitVec 64 × Nat) ∈ ts := hts _ (List.mem_map.mpr ⟨_, m1, by simp only [l1]; rfl⟩)
  have r2 : ((addrOf spill32, 32) : BitVec 64 × Nat) ∈ ts := hts _ (List.mem_map.mpr ⟨_, m2, by simp only [l2]; rfl⟩)
  have r3 : ((addrOf spill16, 16) : BitVec 64 × Nat) ∈ ts := hts _ (List.mem_map.mpr ⟨_, m3, by simp only [l3]; rfl⟩)
  have a1 : Mapped m.dmem (addrOf oneConst) 24 := l1 ▸ (ht _ m1).2.1
  refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, h.areaRo r1 (show 16 ≤ 24 by decide) fun i hi ↦ a1 i (by omega), w2.1, w2.2.1, h.areaRo r2 le_rfl (l2 ▸ (ht _ m2).2.1), w3.1, w3.2.1, h.areaRo r3 le_rfl (l3 ▸ (ht _ m3).2.1)⟩
  have hb : ∀ i (h : i < 16), ([1, 0, 0].flatMap LeanVM.Protocol.KeccakHash.wordBytes)[i]'(Nat.lt_trans h (by decide)) = UInt8.ofNat (1 / 256 ^ i) := by clear * -; decide
  rw [show addrOf oneConst = (Kraken.label! ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51").toBitVec from rfl, (ht _ m1).1.1 i (by rw [l1]; omega), hb i hi]

/-- **A dispatch that also hands out the blocks `extra`**, whose bytes the runtime could change: the runtime and the pool after it, and the memory it wrote. -/
theorem dispatchRt_new {ts ro extra : List (BitVec 64 × Nat)} (h : DispParts rt Sr σ T pool wp cell sc rs ts ro m) {σ' : RtState} {W Wf G : BitVec 64 → Prop} {m' : MachineData}
    (hW : ∀ q, W q → InRegions rs q) (hit : ∀ q, InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q → W q) (hf : Frame rt σ σ' Wf G m m')
    (hWf : ∀ q, Wf q → scratch m Sr q ∨ W q ∨ (mleDisp T pool wp cell sc σ.thr).W sc.lines m.dmem q)
    (hG : ∀ q, G q → ∃ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) (hlive : ∀ b ∈ σ.live, b ∉ sc.blocks T → b ∈ σ'.live)
    (hD : DispAt (mleDisp T pool wp cell sc σ.thr) σ' lines' m'.dmem) (hsi : 2 ≤ T → CallSince T pool wp [] σ sc.lines m.dmem σ' lines' m'.dmem)
    (hlines : ∀ i < T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q → RtMem σ T sc.lines m.dmem q) (hnew : NewLiveIn σ σ' T sc.lines lines' extra)
    (hex : ∀ b ∈ extra, ∀ q, InRange b.1 b.2 q → RtMem σ T sc.lines m.dmem q) :
    DispatchRt rt σ σ' pool wp cell T sc [] lines' m m' ∧ SameOutside m.dmem m'.dmem fun q ↦ DispatchMem Sr σ pool wp T sc m q ∨ W q := by
  have hX := mleDisp_it T pool wp cell sc σ.thr
  obtain ⟨-, hinv, hla, hso, hown, hgot, hthr⟩ := hf
  have hD0 := h.dispAt
  have hkeep : ∀ q, Statics q → m'.dmem.get? q = m.dmem.get? q := fun q hs ↦ hso q fun hc ↦ by
    have hq := DispParts.statics_reads (pool := pool) (wp := wp) (cell := cell) (T := T) (d := m.dmem) hs
    have hr := h.reads hq
    rcases hc with hc | hc | hc | hc
    · exact hr.2.1 hc
    · rcases hWf q hc with hc | hc | hc
      · exact hr.1 (ProverX64V3Clmul.Mle.FillTab.scratchRet_of_scratch hc)
      · obtain ⟨r, hrm, hin⟩ := hW q hc
        exact h.reads_not_rs hq hrm hin
      · exact (hD0.apart q hc).1 hs
    · obtain ⟨i, hi, hl⟩ := hG q hc
      exact h.reads_not_sc hq (line_mem sc hi) hl
    · exact not_isNone_of_isSome (hD0.mapped q (.inr (.inl (.inl hs)))) hc
  have hpl : 2 ≤ T → PoolLive σ' pool wp T m'.dmem := fun hT ↦
    (since_facts hT h.entryOk (hsi hT) fun b hb hne _ ↦ hlive b hb fun hbs ↦ by
      simp only [Scratches.blocks, List.mem_map, List.mem_range] at hbs
      obtain ⟨i, hi, he⟩ := hbs
      exact hne i hi he.symm).live
  have hids : WorkerIdsSet T wp sc.tbs m'.dmem := by
    by_cases hT : 2 ≤ T
    · have e : ∀ i < T, σ.tls i = sc.tbs i := fun i hi ↦ (h.ready.1.2.2.2.1 i hi).2.2.2.2.1
      exact ((hsi hT).ids (h.ready.2.2.2.2.congr_tbs fun i hi ↦ (e i hi).symm)).congr_tbs e
    · exact fun i h0 hi ↦ absurd hi (by omega)
  refine ⟨⟨⟨hinv, hla, hgot⟩, fun b hb hs _ ↦ hlive b hb hs,
      ⟨⟨hD.pub.topo, fun hT ↦ by have hp := hD.pool hT; rw [hX] at hp; exact hp, hD.pub.cellW, hD.tls, h.ready.1.2.2.2.2.1, h.ready.1.2.2.2.2.2.1, hpl,
        fun i hi ↦ by
          rw [hkeep _ (.inr (.inl (ProverX64V3Clmul.Mle.FillTab.inRange_add_of_lt hi)))]
          exact h.ready.1.2.2.2.2.2.2.2.1 i hi,
        h.ready.1.2.2.2.2.2.2.2.2.of_agree fun i hi ↦ hkeep _ (.inr (.inr (ProverX64V3Clmul.Mle.FillTab.inRange_add_of_lt hi)))⟩, h.ready.2.1,
        fun hT q hq ↦ h.ready.2.2.1 hT q (ProverAsm.Runtime.lateMem_threads hthr hq),
        fun hT ↦ ⟨fun hq ↦ (h.ready.2.2.2.1 hT).1 (ProverAsm.Runtime.lateMem_threads hthr hq), fun i h0 hi ↦ by rw [hthr.1]; exact (h.ready.2.2.2.1 hT).2.1 i h0 hi,
          fun q hr ↦ have H := (h.ready.2.2.2.1 hT).2.2 q hr
            ⟨fun hq ↦ (poolMem_since hT (hsi hT) hq).elim H.1 fun hs ↦ H.2 (.inl hs), fun hq ↦ H.2 (ProverAsm.Runtime.lateMem_threads hthr hq)⟩⟩, hids⟩,
      fun q hq ↦ ProverAsm.Runtime.poolMem_thr hq.1 (hsi hq.1) hq, fun i hi q hq ↦ .inl (hlines i hi q hq), fun b hb hnb q hq ↦ ?_, fun q hq ↦ ?_, hthr⟩, fun p hp ↦ hso p fun hc ↦ hp ?_⟩
  · rcases hnew b hb (.inl hnb) with he | ⟨i, hi, rfl⟩
    · exact .inl (hex b he q hq)
    · exact .inl (hlines i hi q hq)
  · rcases hown q hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · obtain ⟨i, hi, hl⟩ := hG q hq
      exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hl⟩)
  · rcases hc with hc | hc | hc | hc
    · exact .inl (.inr (.inl hc))
    · rcases hWf p hc with hc | hc | hc
      · exact .inl (.inl hc)
      · exact .inr hc
      · unfold Disp.W at hc
        rw [hX] at hc
        rcases hc with ⟨hT, hpm | hl⟩ | hc | ⟨i, hi, hl⟩
        · exact .inl (.inr (.inr (.inr (.inl (.inl hpm)))))
        · exact .inl (.inr (.inr (.inr (.inl (.inr ⟨hT, hl⟩)))))
        · exact .inr (hit p hc)
        · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hl⟩)))))
    · obtain ⟨i, hi, hl⟩ := hG p hc
      exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hl⟩)))))
    · exact .inl (.inr (.inr (.inl hc)))

end

end

end ProverAsm.Whir.Rec.Commit
