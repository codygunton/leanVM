module

public import ProverAsm.Contract.Prove.ReadyVocab
public import ProverAsm.Contract.Prove.ColdStatics
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# A built `TABLES` keeps its bytes until `prove_execution`

`execute_with` never writes `g_pow`'s `TABLES`. With the wide names (`ExecVocab.whole`), its contract does not say so. `ExecVocab.tabled` adds the fact to the shared
memory's state: a `TABLES` that was built in the memory `w` has the same bytes and buffers, live.

- `tabled_start`: the state at the entry `w` has it, with no new premise;
- `writes_off_tables`: the names of a dispatch (`readyVocab`) have no byte of `TABLES`;
- **`SharedStep.tabled`**: a step for these names keeps it.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Hints (tableLabel tableBytes TableMem)

@[expose] public section

/-- **The bytes of `TABLES`** in `w`: the static's, and the buffers' once built. -/
def TablesMem [Kraken.Labels] (w : DataMem) (p : BitVec 64) : Prop := InRange (addrOf gPowTablesLabel) 56 p ∨ InRegions (gPowBlocks w) p

/-- **A `TABLES` that was built in `w`** has the same bytes in `d`, in the shared memory `H`, and its buffers are live. -/
def TablesKept [Kraken.Labels] (w : DataMem) (σ : RtState) (d : DataMem) (H : BitVec 64 → Prop) : Prop :=
  wordOf w (addrOf gPowTablesLabel + 48#64) 4 = 0 →
    (∀ p, TablesMem w p → H p ∧ d.get? p = w.get? p) ∧ ∀ b ∈ gPowBlocks w, b ∈ σ.live ∧ 0 < b.2

/-- **The same shared memory, with a `TABLES` built in `w` as it was.** -/
def ExecVocab.tabled [Kraken.Labels] (V : ExecVocab) (w : DataMem) : ExecVocab where
  Sh :=
    { At := fun σ d H ↦ V.Sh.At σ d H ∧ TablesKept w σ d H
      off := fun h ↦ V.Sh.off h.1
      step := fun h h1 h2 h3 h4 h5 h6 ↦ ⟨V.Sh.step h.1 h1 h2 h3 h4 h5 h6, fun hb ↦ ⟨fun p hp ↦ ⟨((h.2 hb).1 p hp).1, (h3 p ((h.2 hb).1 p hp).1).trans ((h.2 hb).1 p hp).2⟩,
        fun b hm ↦ ⟨h5 b ((h.2 hb).2 b hm).1 ⟨b.1, ((h.2 hb).1 b.1 (.inr ⟨b, hm, inRange_self ((h.2 hb).2 b hm).2⟩)).1, inRange_self ((h.2 hb).2 b hm).2⟩,
          ((h.2 hb).2 b hm).2⟩⟩⟩ }
  writes := V.writes
  frees := V.frees
  topology h := V.topology h.1
  writes_held h := V.writes_held h.1
  frees_held h := V.frees_held h.1
  congr h := V.congr h.1

end

public section

private theorem setups_ok : ∀ o ∈ topoObjs ++ spawnObjs, o ∈ setupObjs ∧ o ≠ .static (gPowTablesLabel, 56) := by decide +kernel

section
variable [Kraken.Labels] {tb cell : BitVec 64} {off : Nat} {σs σ σ' : RtState} {ms m m' : MachineData} {H H' W : BitVec 64 → Prop} {d w : DataMem} {p : BitVec 64}
  {b : HeapBlock} {rt : Runtime} {S : Nat} {F : List HeapBlock}

/-- The buffers of a built `TABLES` are live and not empty. -/
theorem gPowBlocks_live (h : GPowTablesAt σ d) (hb : b ∈ gPowBlocks d) : b ∈ σ.live ∧ 0 < b.2 := by
  by_cases h0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0
  swap
  · rw [gPowBlocks_none h0] at hb
    exact absurd hb List.not_mem_nil
  rw [gPowBlocks_built h0] at hb
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
  obtain ⟨-, -, -, -, h3 | ⟨-, hv⟩⟩ := h
  · exact absurd (h3.2.symm.trans h0) (by decide)
  obtain ⟨buf, cap, hc, hp, -, hle, hl, -⟩ := hv k (List.mem_range.1 hk)
  have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
  have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
  have e : (BitVec.ofNat 64 (wordOf d (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
      8 * wordOf d (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k)) 8) = (buf, 8 * cap) :=
    Prod.ext ((congrArg (BitVec.ofNat 64) e1).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])) (congrArg (8 * ·) e2)
  rw [e]
  refine ⟨hl, ?_⟩
  show 0 < 8 * cap
  have : 0 < 2 ^ 16 := by decide
  omega

/-- `TABLES` is in the shared memory. -/
theorem tables_held (h : (readyVocab tb cell off σs ms).Sh.At σ d H) (hp : TablesMem d p) : H p := by
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 h
  exact (hH p).2 (.inl (hp.symm.imp (hv.ready.tablesMem p) (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel))))

/-- **The state at the entry `d`.** -/
theorem tabled_start (h : (readyVocab tb cell off σs ms).Sh.At σ d H) : ((readyVocab tb cell off σs ms).tabled d).Sh.At σ d H := by
  refine ⟨h, fun _ ↦ ⟨fun p hp ↦ ⟨tables_held h hp, rfl⟩, fun b hb ↦ ?_⟩⟩
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h
  exact gPowBlocks_live hv.ready.tables hb

/-- **A dispatch's names have no byte of `TABLES`.** `hown`: the statics and the dispatcher's thread-locals are in no live block. -/
theorem writes_off_tables (hl : ImageLink proveImage tb) (hs : setupImage.Sub proveImage) (ho : BitVec.ofNat 64 off = addrOf scratchDtpoffLabel)
    (h : (readyVocab tb cell off σs ms).Sh.At σ d H) (hown : ∀ q, StatByte tb q ∨ OwnThread tb cell off q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hp : TablesMem d p) : ¬ (readyVocab tb cell off σs ms).writes σ d H p := by
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h
  have tabObj : Obj.In proveImage (.static (gPowTablesLabel, 56)) := show (gPowTablesLabel, 56) ∈ proveImage.statics by decide +kernel
  have stat : ∀ {o : Obj}, o.In proveImage → o ≠ .static (gPowTablesLabel, 56) → InRange (o.at tb).1 (o.at tb).2 p → ¬ InRange (addrOf gPowTablesLabel) 56 p :=
    fun hi hn hq ↦ obj_disjoint hl (b := .static (gPowTablesLabel, 56)) hi tabObj hn hq
  -- an object of the image that is in no live block
  have obj : ∀ {o : Obj}, o.In proveImage → o ≠ .static (gPowTablesLabel, 56) → InRange (o.at tb).1 (o.at tb).2 p →
      StatByte tb p ∨ OwnThread tb cell off p → False := fun hi hn hq hx ↦
    hp.elim (stat hi hn hq) fun ⟨b, hb, hin⟩ ↦ hown p hx b (gPowBlocks_live hv.ready.tables hb).1 hin
  have sets : ∀ {l : List Obj}, (∀ o ∈ l, o ∈ topoObjs ++ spawnObjs) → InStatics (l.map (Obj.at tb)) p → StatByte tb p ∨ OwnThread tb cell off p → False :=
    fun hsub ⟨r, hr, hq⟩ hx ↦ by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
      exact obj (setupObj_in hs (setups_ok o (hsub o ho)).1) (setups_ok o (hsub o ho)).2 hq hx
  have start : StartStatic p → False := fun hq ↦ by
    obtain ⟨l, hl, hq'⟩ := id hq
    exact obj (o := .static l) (setupObj_in hs (setups_ok _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hl)))).1)
      (setups_ok _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hl)))).2 hq' (.inl (.inr (.inl hq)))
  have still : Still tb d p := hp.symm.imp id fun hx ↦ .inl ⟨(gPowTablesLabel, 56), by decide +kernel, hx⟩
  rintro ((⟨-, hq | hq⟩ | ⟨hu, hq | hq | hq | ⟨line, ⟨h1, -⟩, hq⟩⟩ | ⟨T, pool, wp, sc, h2, hn, hq⟩) | ⟨-, hq⟩)
  · exact obj (o := .static (topologyLabel, 24)) (show (topologyLabel, 24) ∈ proveImage.statics by decide +kernel) (by decide +kernel) hq
      (.inl (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hq))
  · exact sets (l := topoObjs) (fun _ ↦ List.mem_append_left _) hq (.inl (.inr (.inr (.inl hq))))
  · exact obj (o := .static (poolLabel, 16)) (show (poolLabel, 16) ∈ proveImage.statics by decide +kernel) (by decide +kernel) hq
      (.inl (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hq))
  · exact sets (l := spawnObjs) (fun _ ↦ List.mem_append_right _) hq (.inl (.inr (.inr (.inr hq))))
  · exact start hq
  · rcases hq with hq | hq
    · refine obj (o := .cell (scratchDtpoffLabel, scratchCellBytes)) (show (scratchDtpoffLabel, scratchCellBytes) ∈ proveImage.locals by decide +kernel)
        (fun e ↦ Obj.noConfusion e) ?_ (.inr (.inl hq))
      show InRange (tb + addrOf scratchDtpoffLabel) scratchCellBytes p
      rw [← ho]
      exact hq
    · -- the line of the caller's scratch
      have hh := h1 0 Nat.one_pos
      rcases hp with hp | hp
      · exact hown p (.inl (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel) hp)) _ (hh.2.1 (line_ne hq)) hq
      rcases hv.ready.pool with hc | ⟨T, pool, wp, sc, e1, e2, hr, -, hw⟩
      · obtain ⟨line', h3, h4⟩ := hc.scratch
        obtain rfl : line = line' := scratchAt_unique hh.1 (h3 0 Nat.one_pos).1
        exact (h4 p hq).2 hp
      · have hT : 0 < T := by
          obtain ⟨_, _, -, -, -, -, h0⟩ := hr.1.1
          exact h0
        have h3 := (hr.1.2.2.2.1 0 hT).1
        rw [e1, e2] at h3
        obtain rfl : line = sc.lines 0 := scratchAt_unique hh.1 h3
        exact (hw p (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hT, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩))).2 (.inl hp)
  · rcases hq with hq | hq | hq
    · exact (hn.2.2.2.2 p (.inl hq)).2 still
    · rcases lateMem_iff.1 hq with hq | hq
      · exact (hn.2.2.2.2 p (.inr (.inr (.inr ⟨h2, hq⟩)))).2 still
      · exact start hq
    · exact (hn.2.2.2.2 p (.inr (.inl hq))).2 still
  · -- `TABLE` is apart from the ready state's memory
    exact hv.apart p (hp.symm.imp (hv.ready.tablesMem p) (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel))) (.inl hq)

/-- A block that a dispatch frees has no byte of `TABLES`. -/
theorem frees_off_tables (hf : (readyVocab tb cell off σs ms).frees σ d H b) (hin : InRange b.1 b.2 p) :
    (readyVocab tb cell off σs ms).writes σ d H p := by
  rcases hf with ⟨hu, line, ho, rfl⟩ | ⟨T, pool, wp, sc, h2, hn, hb⟩
  · exact .inl (.inr (.inl ⟨hu, .inr (.inr (.inr ⟨line, ho, .inr hin⟩))⟩))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact .inl (.inr (.inr ⟨T, pool, wp, sc, h2, hn, .inr (.inr ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩)⟩))

/-- **A step for a dispatch's names keeps a built `TABLES`.** `hW`, `hF`: the call's own writes `W` and freed blocks `F` have no shared byte; `hS`: the stack has none. -/
theorem SharedStep.tabled (hl : ImageLink proveImage tb) (hs : setupImage.Sub proveImage) (ho : BitVec.ofNat 64 off = addrOf scratchDtpoffLabel)
    (hat : ((readyVocab tb cell off σs ms).tabled w).Sh.At σ m.dmem H)
    (hown : ∀ q, StatByte tb q ∨ OwnThread tb cell off q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hS : ∀ q, H q → ¬ scratch m S q) (hW : ∀ q, W q → ¬ H q) (hF : ∀ b ∈ F, ∀ q, InRange b.1 b.2 q → ¬ H q)
    (h : SharedStep (readyVocab tb cell off σs ms) rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ (readyVocab tb cell off σs ms).frees σ m.dmem H b) m m') :
    SharedStep ((readyVocab tb cell off σs ms).tabled w) rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ ((readyVocab tb cell off σs ms).tabled w).frees σ m.dmem H b) m m' := by
  refine ⟨h.post, h.own, h.live, h.keeps, h.df, h.hole, ⟨h.state, fun hb ↦ ?_⟩, h.grow, h.next, h.nextFrees⟩
  obtain ⟨k1, k2⟩ := hat.2 hb
  have e : gPowBlocks m.dmem = gPowBlocks w := gPowBlocks_same fun i hi ↦ (k1 _ (.inl (inRange_add hi))).2
  have mem : ∀ {q}, TablesMem w q → TablesMem m.dmem q := fun hq ↦ hq.imp_right (e ▸ ·)
  have noW : ∀ {q}, TablesMem w q → ¬ (readyVocab tb cell off σs ms).writes σ m.dmem H q := fun hq ↦ writes_off_tables hl hs ho hat.1 hown (mem hq)
  have noF : ∀ {q}, TablesMem w q → ∀ b, b ∈ F ∨ (readyVocab tb cell off σs ms).frees σ m.dmem H b → ¬ InRange b.1 b.2 q := fun hq b hb hin ↦
    hb.elim (fun hb ↦ hF b hb _ hin (k1 _ hq).1) fun hb ↦ noW hq (frees_off_tables hb hin)
  have same : ∀ q, TablesMem w q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ h.post.2.2.2.1 q fun hx ↦ by
    obtain ⟨a1, a2, -⟩ := (readyVocab tb cell off σs ms).Sh.off hat.1 q (k1 q hq).1
    rcases hx with hx | hx | (hx | hx | ⟨b, hb, hin⟩) | hx
    · exact a2 hx
    · exact hS q (k1 q hq).1 hx
    · exact hW q hx (k1 q hq).1
    · exact noW hq hx
    · exact noF hq b hb hin
    · exact isNone_absurd a1 hx
  have e' : gPowBlocks m'.dmem = gPowBlocks w := (gPowBlocks_same fun i hi ↦ same _ (.inl (inRange_add hi))).trans e
  refine ⟨fun q hq ↦ ⟨tables_held h.state (hq.imp_right (e' ▸ ·)), (same q hq).trans (k1 q hq).2⟩, fun b hm ↦ ⟨h.keeps b (k2 b hm).1 fun hx ↦ ?_, (k2 b hm).2⟩⟩
  exact noF (.inr ⟨b, hm, inRange_self (k2 b hm).2⟩) b hx (inRange_self (k2 b hm).2)

end

end

#guard_axioms tabled_start
#guard_axioms SharedStep.tabled

end ProverAsm.Contract.Prove.EntryImage
