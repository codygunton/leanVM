module

public import ProverAsm.Contract.Prove.ColdStatics
public import ProverAsm.Contract.Prove.ColdPool
public import ProverAsm.Contract.Prove.ColdTopology
public import ProverX64V3Clmul.Runtime.DispKit.ColdHead
public import ProverX64V3Clmul.Runtime.DispKit.InitStep
public import ProverX64V3Clmul.Runtime.DispKit.TopoInit
public import ProverAsm.Contract.Prove.ReadyVocabPart
import ProverAsm.Heavy

/-!
# The shared memory after a dispatch's setups (x86-64)

A dispatch of a process with no pool calls the setups of `TOPOLOGY` and `POOL`. The kit states the memory after each of
them against the dispatch's head
(`TopoHead`, `SetupHead`). Here are these steps for the pinned prover's shared memory (`VocabSt`).

- `TopoHead.move`, `SetupHead.move`: what the two do to the runtime and to memory (`RtMove`);
- `SetupHead.setUp`: the pool that `POOL`'s setup leaves (`SetUp`), at the setup's own two states;
- **`TopoHead.vocab`**, **`SetupHead.vocab`**: the shared memory after each.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove (RtMove Source)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

@[expose] public section

/-- **What the path through a setup writes** of the program's bytes: the call's stack and frame, `IN_TASK`, and the
statics `G`. -/
def SetupW [Kraken.Labels] (K : DispSite) (c : DispCtx) (G : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
    K.Stk c q ∨ q = c.X.it ∨ G q

/-- What `TOPOLOGY`'s setup writes of the statics. -/
def TopoG [Kraken.Labels] (tb : BitVec 64) (q : BitVec 64) : Prop := InRange (addrOf topologyLabel) topoSize q ∨
    InStatics (topoStatics tb) q

end

public section

variable [Kraken.Labels] {I : Image} {K : DispSite} {c : DispCtx} {σ σ' : RtState} {tb cell p wp : BitVec 64}
    {off T : Nat} {line : BitVec 64 × Nat}
  {d0 d1 : MachineData}

omit [Kraken.Labels] in
/-- The head's writes are `IN_TASK` and the frame. -/
theorem headW_stk (hf : FrameOk K c) (hsl : slotsOk K = true) {q : BitVec 64} (h : HeadW K c q) : q = c.X.it ∨
    K.Stk c q := by
  rcases h with h | h | ⟨s, hs, h⟩
  · exact .inl h
  · exact .inr (hf.frame_stk (low_frame hf h))
  · have hb := of_decide_eq_true (List.all_eq_true.mp hsl s hs)
    refine .inr (hf.frame_stk ?_)
    obtain ⟨i, hi, rfl⟩ := range_exists h
    rw [add_add_ofNat]
    exact inRange_of_lt _ (by omega)

/-- **`TOPOLOGY`'s setup, for the runtime and memory.** -/
theorem TopoHead.move (hsl : slotsOk K = true) (hf : FrameOk K c) (h : TopoHead K c σ line (InStatics (topoStatics tb))
    d0 σ' T d1) :
    RtMove (SetupW K c (TopoG tb)) (fun _ ↦ False) σ d0 σ' d1 := by
  obtain ⟨S, m, m', -, -, -, hk, -, ⟨-, -, -, -, -, -, hn, -, -⟩, -⟩ := h.post
  refine ⟨fun q hq ↦ h.kept q fun ho ↦ hq (.inl ho), fun q hq ↦ h.same q fun hx ↦ hq ?_, fun q hq ↦
      (h.own q hq).imp_right .inl,
    fun b hb hl q hq ↦ (hn b hb hl q hq).imp_right fun hx ↦ .inl (isNone_of_kept hk hx), fun b hb _ ↦
        h.live b hb, h.hole⟩
  rcases hx with ⟨hx, -⟩ | hx | hx | hx | hx
  · exact .inr ((headW_stk hf hsl hx).elim (fun hx ↦ .inr (.inl hx)) .inl)
  · exact .inr (.inl (hf.out_stack hx).1)
  · exact .inr (.inr (.inr hx))
  · exact .inl (.inl hx)
  · exact .inl (.inr (.inl hx))

/-- **`POOL`'s setup, for the runtime and memory.** `hstk`: the call's stack and `IN_TASK` are data memory. -/
theorem SetupHead.move (hsl : slotsOk K = true) (hf : FrameOk K c) (hstk : ∀ q, K.Stk c q ∨ q = c.X.it →
    (d0.dmem.get? q).isSome)
    (h : SetupHead K c σ line d0 σ' p wp d1) :
    RtMove (SetupW K c (PoolWrites (σ.tls 0) c.X.T)) (fun _ ↦ False) σ d0 σ' d1 := by
  obtain ⟨S, m, m', -, -, -, hk, hso, ⟨-, -, -, -, -, -, -, -, -, -, -, -, hh, hn⟩, hd⟩ := h.post
  refine ⟨fun q hq ↦ h.kept q fun ho ↦ hq (.inl ho), fun q hq ↦ h.same q fun hx ↦ hq ?_, fun q hq ↦
      (h.own q hq).imp_right .inl,
    fun b hb hl q hq ↦ (hn b hb hl q hq).imp_right fun hx ↦ .inl (isNone_of_kept hk hx), fun b hb _ ↦
        h.live b hb, fun q hq hx ↦ ?_⟩
  · rcases hx with ⟨hx, -⟩ | hx | hx | hx | hx
    · exact .inr ((headW_stk hf hsl hx).elim (fun hx ↦ .inr (.inl hx)) .inl)
    · exact .inr (.inl (hf.out_stack hx).1)
    · exact .inr (.inr (.inr hx))
    · exact .inl (.inl hx)
    · exact .inl (.inr (.inl hx))
  · have h1 := (HoleKept.of_sameOutside hso hstk).trans hh q hq hx
    by_cases e : q = c.X.it
    · exact absurd hx (not_isNone_of_isSome (e ▸ hstk _ (.inr rfl)))
    · rw [hd q e]
      exact h1

/-- **The pool that the setup leaves**, at the setup's own two states: memory at its call is the head's but for the
stack and `IN_TASK`, and at the end of the path it is the setup's but for `IN_TASK`. -/
theorem SetupHead.setUp {rt : Runtime} (hrt : c.rt = rt) (ca : ColdAt I rt σ tb off line d0) (hl : ImageLink I tb)
    (hI : setupImage.Sub I)
    (hc : HeadCold I K c σ tb off line d0) (h2 : 2 ≤ c.X.T) (ht : TopologyAt c.X.T d0.dmem) (h : SetupHead K c σ line d0
    σ' p wp d1) :
    ∃ S m m', Kept d0.dmem m.dmem ∧ ColdAt I rt σ tb off line m ∧ SetUp I rt S σ σ' tb off line c.X.T p wp m m' ∧
      PoolInitPost rt S off σ c.X.T m m' σ' p wp ∧ ∀ q, q ≠ c.X.it → d1.dmem.get? q = m'.dmem.get? q := by
  subst hrt
  obtain ⟨S, m, m', hS, hr, hdf, hk, hso, hq, hd⟩ := h.post
  obtain ⟨cm, htop⟩ := hc.at_call ca hl hI hk hso
  rw [hc.offE] at hq
  exact ⟨S, m, m', hk, cm, .of_post cm hl (hc.stack hS hk hr hdf) hI h2 (ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht
      fun i hi ↦
    htop _ (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hi (by decide)))) hq, hq, hd⟩

/-! ## The shared memory -/

omit [Kraken.Labels] in
private theorem table_obj : Obj.static (gPowTablesLabel, 56) ∉ setupObjs := by decide +kernel

variable {σs : RtState} {ms : MachineData} {M : BitVec 64 → Prop} {t : Option GPowHdr}

/-- The tables are off what a setup writes: they are apart from the statics that it names, and the stack and `IN_TASK`
are none of the tables' bytes. -/
private theorem tables_off {J : Image} (hl : ImageLink J tb) (hI : setupImage.Sub J)
    (htab : Obj.In J (.static (gPowTablesLabel, 56)))
    (h : VocabSt tb cell off σs ms σ d0.dmem M t) (hc : HeadCold J K c σ tb off line d0)
    (hstk : ∀ q, K.Stk c q → ¬ vocabMem tb M t q) {G : BitVec 64 → Prop}
    (hG : ∀ q, G q → ∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q)
    (hlive : ∀ q, (∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q) →
      ¬ TableMem t q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hgp : ∀ b ∈ gPowBlocks d0.dmem, b ∈ σ.live)
    {q : BitVec 64} (hq : TableMem t q ∨ InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d0.dmem) q) :
    ¬ SetupW K c G q := by
  have obj : ¬ ∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q := fun hx ↦ by
    rcases hq with hq | hq | ⟨b, hb, hq⟩
    · exact (hlive q hx).1 hq
    · obtain ⟨o, ho, hin⟩ := hx
      exact obj_disjoint hl htab (setupObj_in hI ho) (fun e ↦ table_obj (e ▸ ho)) hq hin
    · exact (hlive q hx).2 b (hgp b hb) hq
  rintro (hx | rfl | hx)
  · refine hstk q hx ?_
    rcases hq with hq | hq | hq
    · exact .inr hq
    · exact .inl (.inr (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel) hq))
    · exact .inl (.inl (h.ready.tablesMem q hq))
  · exact obj ⟨.cell (inTaskDtpoffLabel, 1), by decide +kernel, hc.itSelf⟩
  · exact obj (hG q hx)

/-- What `TOPOLOGY`'s setup writes is of the setups' objects. -/
theorem topoG_obj {q : BitVec 64} (h : TopoG tb q) : ∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q := by
  rcases h with h | h
  · exact ⟨.static (topologyLabel, 24), by decide +kernel, h⟩
  · rw [topoStatics_eq] at h
    obtain ⟨o, ho, hin⟩ := inStatics_objs h
    exact ⟨o, (show topoObjs ⊆ setupObjs by decide +kernel) ho, hin⟩

/-- What `POOL`'s setup writes is of the setups' objects, and not `TOPOLOGY`. -/
theorem poolW_obj {q : BitVec 64} (h : PoolWrites tb T q) : ∃ o ∈ setupObjs, o ≠ .static (topologyLabel, 24) ∧
    InRange (o.at tb).1 (o.at tb).2 q := by
  rcases h with h | ⟨-, h⟩
  · exact ⟨.static (poolLabel, 16), by decide +kernel, by decide +kernel, h⟩
  · rw [spawnStatics_eq] at h
    obtain ⟨o, ho, hin⟩ := inStatics_objs h
    exact ⟨o, (show spawnObjs ⊆ setupObjs by decide +kernel) ho, fun e ↦
        (show Obj.static (topologyLabel, 24) ∉ spawnObjs by decide +kernel) (e ▸ ho), hin⟩

/-- What the image's objects are at the head: in no live block, and none of `TABLE`'s. -/
private theorem obj_live {J : Image} {rt : Runtime} (ca : ColdAt J rt σ tb off line d0) (hI : setupImage.Sub J)
    (hT : ∀ q, (∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q) → ¬ TableMem t q)
    {q : BitVec 64} (h : ∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q) : ¬ TableMem t q ∧ ∀ b ∈ σ.live,
    ¬ InRange b.1 b.2 q := by
  obtain ⟨o, ho, hin⟩ := h
  have hr := Obj.region (tb := tb) (setupObj_in hI ho)
  exact ⟨hT q ⟨o, ho, hin⟩, ((ca.image _ hr).2 q hin).2⟩

/-- **The shared memory after `TOPOLOGY`'s setup.** `hstk`: the call's stack is none of it; `hT`: the setups' objects
are off `TABLE`. -/
theorem TopoHead.vocab {rt : Runtime} (hsl : slotsOk K = true) (hl : ImageLink I tb) (hI : setupImage.Sub I)
    (hs : HasStatics I) (hv : VocabSt tb cell off σs ms σ d0.dmem M t) (ca : ColdAt I rt σ tb off line d0)
    (hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → M q ∧ ¬ InRegions (gPowBlocks d0.dmem) q)
    (hc : HeadCold I K c σ tb off line d0) (hstk : ∀ q, K.Stk c q → ¬ vocabMem tb M t q)
    (hT : ∀ q, (∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q) → ¬ TableMem t q) (hgp : ∀ b ∈ gPowBlocks d0.dmem, b
    ∈ σ.live)
    (h : TopoHead K c σ line (InStatics (topoStatics tb)) d0 σ' T d1) (ca1 : ColdAt I rt σ' tb off line d1) :
    (∃ t', VocabSt tb cell off σs ms σ' d1.dmem (fun q ↦ M q ∨ False ∨ NewBytes σ σ' q) t' ∧ ∀ q, TableMem t' q ↔
    TableMem t q) ∧
      gPowBlocks d1.dmem = gPowBlocks d0.dmem := by
  have htab : Obj.In I (.static (gPowTablesLabel, 56)) := hs.statics _ (by decide +kernel)
  have mv := h.move (tb := tb) hsl hc.fr
  have hW := fun q ↦ tables_off (q := q) hl hI htab hv hc hstk (fun _ ↦ topoG_obj) (fun _ ↦ obj_live ca hI hT) hgp
  have hgp' : gPowBlocks d1.dmem = gPowBlocks d0.dmem := gPowBlocks_same fun i hi ↦ by
    have hx := hv.off _ (.inr (stat_ready (tb := tb) (l := (gPowTablesLabel, 56)) (by decide +kernel)
        (ProverAsm.Runtime.inRange_add hi)))
    exact (mv.stay hx.1 hx.2.1 fun _ hf ↦ hf.elim).2.2.1 (hW _ (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))
  have hlt : T < 2 ^ 64 := by
    obtain ⟨_, _, _, -, -, -, -, -, ⟨-, -, -, -, hlt, -⟩, -⟩ := h.post
    exact hlt
  exact ⟨hv.setup ca.once mv ca1.run hW (fun _ hf ↦ hf.elim) (fun _ hf ↦ hf.elim) (.inr ⟨T, hlt, h.inv.pub.topo⟩)
    (.inl ⟨ca1.once, ca1.std, hv.cellEq ▸ ca1.worker, ca1.threads, line, ca1.scratch, fun q hq ↦ by
      rw [hgp']
      exact ⟨.inl (hline q hq).1, (hline q hq).2⟩⟩)
    ca1.panic ca1.std.1 ca1.random (hc.it ▸ h.inv.pub.inTask) (ca1.main.trans ca.main.symm), hgp'⟩

/-- **The shared memory after `POOL`'s setup**, with the pool's names in it (`PoolNames`). -/
theorem SetupHead.vocab {rt : Runtime} (hrt : c.rt = rt) (hsl : slotsOk K = true) (hl : ImageLink I tb)
    (hI : setupImage.Sub I)
    (hs : HasStatics I) (hv : VocabSt tb cell off σs ms σ d0.dmem M t) (ca : ColdAt I rt σ tb off line d0)
    (hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → M q ∧ ¬ InRegions (gPowBlocks d0.dmem) q)
    (hc : HeadCold I K c σ tb off line d0) (hstk : ∀ q, K.Stk c q → ¬ vocabMem tb M t q)
    (hT : ∀ q, (∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q) → ¬ TableMem t q) (hgp : ∀ b ∈ gPowBlocks d0.dmem, b
    ∈ σ.live) (h2 : 2 ≤ c.X.T) (hlt : c.X.T < 2 ^ 64)
    (ht : TopologyAt c.X.T d0.dmem) (h : SetupHead K c σ line d0 σ' p wp d1) :
    ∃ M', (∃ t', VocabSt tb cell off σs ms σ' d1.dmem M' t' ∧ ∀ q, TableMem t' q ↔ TableMem t q) ∧
      PoolNames σ' tb cell off M' d1.dmem c.X.T p wp (setUpScratches σ' off line) ∧
      (∀ q, M' q → M q ∨ Source σ d0 (fun _ ↦ False) q) ∧ (∀ q, M q → M' q) ∧ (∀ b ∈ σ'.live, b ∈ σ.live ∨
          ∀ q, InRange b.1 b.2 q → M' q) ∧
      gPowBlocks d1.dmem = gPowBlocks d0.dmem := by
  obtain ⟨S, m, m', hk, cm, su, hpost, hd⟩ := h.setUp hrt ca hl hI hc h2 ht
  have htab : Obj.In I (.static (gPowTablesLabel, 56)) := hs.statics _ (by decide +kernel)
  have hcell := hv.cellEq
  have hito := hc.obj ca hl hI (o := .cell (inTaskDtpoffLabel, 1)) (by decide +kernel) hc.itSelf
  have hitS : (d0.dmem.get? c.X.it).isSome := by
    obtain ⟨r, hr, hin⟩ : InRegions (imageRegions I tb) c.X.it := ⟨_, Obj.region (setupObj_in hI (by decide +kernel)),
        hc.itSelf⟩
    exact BarFix.mapped (ca.image r hr).1 hin
  have hitM := BarFix.mapped h.inv.pub.inTask.1 (ProverAsm.Runtime.inRange_self (by decide : 0 < 1))
  have mv := h.move hsl hc.fr (fun q hq ↦ hq.elim (hc.mapped q) (· ▸ hitS))
  rw [ca.main] at mv
  have hW := fun q ↦ tables_off (q := q) (G := PoolWrites tb c.X.T) hl hI htab hv hc hstk (fun _ hx ↦ (poolW_obj hx).imp
      fun _ hx ↦ ⟨hx.1, hx.2.2⟩) (fun _ ↦ obj_live ca hI hT) hgp
  have hgp' : gPowBlocks d1.dmem = gPowBlocks d0.dmem := gPowBlocks_same fun i hi ↦ by
    have hx := hv.off _ (.inr (stat_ready (tb := tb) (l := (gPowTablesLabel, 56)) (by decide +kernel)
        (ProverAsm.Runtime.inRange_add hi)))
    exact (mv.stay hx.1 hx.2.1 fun _ hf ↦ hf.elim).2.2.1 (hW _ (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))
  -- `IN_TASK` is none of the bytes that the pool's state reads
  have hiti : InRegions (imageRegions I tb) c.X.it := ⟨_, Obj.region (setupObj_in hI (by decide +kernel)), hc.itSelf⟩
  have hgm : gPowBlocks m'.dmem = gPowBlocks d1.dmem := gPowBlocks_same fun i hi ↦ (hd _ fun e ↦
    obj_disjoint hl htab (setupObj_in hI (o := .cell (inTaskDtpoffLabel, 1)) (by decide +kernel)) (by decide +kernel)
        (ProverAsm.Runtime.inRange_add hi)
      (by have h' := hc.itSelf; rw [← (show (Obj.at tb (.static (gPowTablesLabel, 56))).1 + BitVec.ofNat 64 i = c.X.it
            from e)] at h'; exact h')).symm
  have hPM : ∀ q, PoolMem p wp c.X.T d1.dmem q ↔ PoolMem p wp c.X.T m'.dmem q :=
    ProverX64V3Clmul.Runtime.poolMem_congr (fun q hq ↦ hd q fun e ↦ by
      have hx : InRange wp (workerBytes * c.X.T) c.X.it := e ▸ hq
      have hy := su.mem (q := c.X.it) (.inl ⟨h2, .inr (.inl hx)⟩)
      exact not_taken hito.1 hito.2.1 (by
        obtain ⟨-, -, -, -, -, -, -, -, hfr, -⟩ := hpost
        exact (hfr c.X.it (.inl ⟨h2, .inr (.inl hx)⟩)).1.imp_right (isNone_of_kept hk)))
  have hla : LiveApart σ' d1.dmem := h.inv.rt.2.1
  have hready : ProverAsm.Statement.Commit.X64.PoolReady σ' c.X.T p wp (tb + addrOf workerIdDtpoffLabel)
      (setUpScratches σ' off line) d1.dmem := by
    refine ProverAsm.Runtime.PoolReady.of_agree su.ready ⟨rfl, rfl⟩ hla (fun q _ hs ↦ ?_) (fun q hq _ ↦ hd q ?_)
        (fun _ ↦ id) (fun _ ↦ id) fun _ ↦ .inl
    · by_cases e : q = c.X.it
      · exact e ▸ hitM
      · rw [hd q e]
        exact hs
    · rintro rfl
      rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, hq⟩
      · exact (h.inv.pool h2).itApart ((hPM _).2 hq)
      · exact h.inv.pub.itStatics (.inl hq)
      · exact h.inv.pub.itStatics (.inr (.inl hq))
      · exact h.inv.pub.itCell (hc.cell ▸ hq)
      · exact h.inv.pub.itStatics (.inr (.inr hq))
      · have hq : InRange (scratchCell (σ'.tls i) off) scratchCellBytes c.X.it := hq
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [su.main, scratchCell_obj ca.loader.scratch] at hq
          exact obj_disjoint hl (setupObj_in hI (o := .cell (scratchDtpoffLabel, scratchCellBytes)) (by decide +kernel))
            (setupObj_in hI (o := .cell (inTaskDtpoffLabel, 1)) (by decide +kernel)) (by decide +kernel) hq hc.itSelf
        · obtain ⟨-, -, -, -, -, -, -, -, -, -, hw, -⟩ := hpost
          exact not_taken hito.1 hito.2.1 (((hw i h0 hi).2.1 _ hq).1.imp_right (isNone_of_kept hk))
  have hplaces : PoolPlaces σ' c.X.T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) d1.dmem :=
    su.places.of_mem ⟨rfl, rfl⟩ fun q ↦ (hPM q).1
  -- the pool's bytes come from the ready state, or were not the program's
  have held : ∀ q, PoolHeld σ' c.X.T p wp (setUpScratches σ' off line) d1.dmem q → (M q ∨ Source σ d0 (fun _ ↦ False) q)
      ∧ ¬ Still tb d1.dmem q := by
    intro q hq
    have hq' := hq.imp_left (hPM q).1
    refine ⟨?_, (by unfold Still; rw [← hgm]; exact su.still_off cm hl hI hs (by rw [hgm, hgp']; exact hgp) (by
                      rw [hgm, hgp']; exact fun q hq ↦ (hline q hq).2) hq')⟩
    rcases su.mem hq' with hx | hx | ⟨hx, -⟩
    · exact .inl (hv.ready.thread q (hcell ▸ hx))
    · exact .inl (hline q hx).1
    · exact .inr (hx.imp_right fun hx ↦ .inl (isNone_of_kept hk hx))
  have but : ∀ {o : Obj}, o ∈ setupObjs → o ≠ .cell (inTaskDtpoffLabel, 1) → ∀ {n v : Nat}, n ≤ (o.at tb).2 →
      ProverAsm.Runtime.WordAt m'.dmem (o.at tb).1 n v → ProverAsm.Runtime.WordAt d1.dmem (o.at tb).1 n v :=
          fun ho hne _ _ hle hw ↦
    hw.of_agree fun i hi ↦ hd _ fun e ↦ obj_disjoint hl (setupObj_in hI ho)
        (setupObj_in hI (o := .cell (inTaskDtpoffLabel, 1)) (by decide +kernel)) hne
      (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hi hle)) (e ▸ hc.itSelf)
  have hrnd : RandomStatics d1.dmem := by
    obtain ⟨⟨a, ha, r1⟩, ⟨b, hb, r2⟩, r3⟩ := su.random
    have o5 : Obj.static (hrkDevice, 8) ∈ setupObjs := by decide +kernel
    have o6 : Obj.static (hrkAvail, 1) ∈ setupObjs := by decide +kernel
    have o7 : Obj.static (hrkInsecure, 1) ∈ setupObjs := by decide +kernel
    exact ⟨⟨a, ha, but o6 (by decide +kernel) (Nat.le_refl 1) r1⟩, ⟨b, hb, but o7 (by decide +kernel) (Nat.le_refl 1)
        r2⟩,
      r3.imp (but o5 (by decide +kernel) (show 4 ≤ 8 by decide)) (but o5 (by decide +kernel) (show 4 ≤ 8 by decide))⟩
  have henv := but (o := .static (envLockLabel, 12)) (by decide +kernel) (by decide +kernel) (show 4 ≤ 12 by decide)
      su.std.1
  have names : PoolNames σ' tb cell off (fun q ↦ M q ∨ PoolHeld σ' c.X.T p wp (setUpScratches σ' off line) d1.dmem q ∨
      NewBytes σ σ' q) d1.dmem c.X.T p wp
      (setUpScratches σ' off line) :=
    ⟨su.main, rfl, hcell ▸ hready, fun _ ↦ hcell ▸ hplaces, fun q hq ↦ ⟨.inr (.inl hq), (held q hq).2⟩⟩
  have hrt : RtAt rt σ' d1.dmem := hrt ▸ h.inv.rt
  refine ⟨_, hv.setup ca.once mv hrt hW (fun q hq ↦ poolHeld_off hready hrt hq) (fun q hq hx ↦ ?_)
      (.inr ⟨c.X.T, hlt, h.inv.pub.topo⟩)
    (.inr ⟨c.X.T, p, wp, _, names⟩) hready.1.2.2.2.2.2.2.2.2 henv hrnd (hc.it ▸ h.inv.pub.inTask)
    (su.main.trans ca.main.symm), names, fun q hq ↦ ?_, fun _ ↦ .inl,
    fun b hb ↦ ?_, hgp'⟩
  · rcases (held q hq).1 with hq | hq | hq | ⟨_, hf, -⟩
    · exact hv.apart q (.inl hq) hx
    · exact (hv.tableOff q hx).2.1 hq
    · exact isNone_absurd (hv.tableOff q hx).1 hq
    · exact hf
  · rcases hq with hq | hq | ⟨b, hb, hn, hin⟩
    · exact .inl hq
    · exact (held q hq).1
    · exact .inr (mv.new b hb hn q hin)
  · by_cases hb' : b ∈ σ.live
    · exact .inl hb'
    · exact .inr fun q hq ↦ .inr (.inr ⟨b, hb, hb', hq⟩)

end

#guard_axioms TopoHead.vocab
#guard_axioms SetupHead.vocab

end ProverX64V3Clmul.DispKit
