import ProverX64V3Clmul.Shim.ExecuteJoin.EntryToStart
import ProverX64V3Clmul.Execute.ExecOnce.AfterError
import ProverAsm.Contract.Prove.ReadyStart

/-!
# What `start` leaves of the process (x86-64)

**`started_left`**: at each return of `start` in a legal call of `leanvm_prover_execute`, the process is in a state that a later call can find (`Kept`), with the same pool as at the entry. `start` can have built `TABLES`, so the kept memory has its two buffers too (`withTables`).

The proof goes over a memory `w` between the entry's and the return's: the entry's, but with the bytes of the return on the call's own stack and in the output's struct. From the entry to `w` only bytes of the call change, which are none of the kept ones (`KeptState.keep`). From `w` to the return there is one
step of `start` (`ReadyCall.start`).
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel GPowTablesAt gPowBlocks)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Execute.ExecOnce (KeptState KeptByte CallerKeeps execOnly execOnly_objects proveAll_sameRest)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le scratchRet_iff scratch_iff)
open ProverX64V3Clmul.Shim.StartK (StartPostK StartLeaves TablesLeft startWrites keysCell)

private theorem none_of_not {o : Option UInt8} (h : ¬ o.isSome) : o.isNone := by cases o <;> simp_all

/-- **`TABLES`' buffers after `start`** are the old ones, or blocks that the call made. -/
theorem blocks_left [Kraken.Labels] {S : Nat} {σ σ' : RtState} {m m' : MachineData} (h0 : GPowTablesAt σ m.dmem) (h : TablesLeft S σ σ' m m') : gPowBlocks m'.dmem = gPowBlocks m.dmem ∨ ∀ b ∈ gPowBlocks m'.dmem, b ∉ σ.live := by
  have hw : ProverAsm.Runtime.WordAt m.dmem (ProgramNew.tablesRegion.1 + 48#64) 4 0 ∨ ProverAsm.Runtime.WordAt m.dmem (ProgramNew.tablesRegion.1 + 48#64) 4 3 := by
    obtain ⟨-, -, -, -, hst⟩ := h0
    exact hst.symm.imp And.left id
  have same : ∀ {rs}, ProgramNew.tablesRegion ∈ rs → AgreeOn m.dmem m'.dmem rs → gPowBlocks m'.dmem = gPowBlocks m.dmem := fun hm e ↦ StartK.gPowBlocks_congr fun i hi ↦ e _ hm i hi
  rcases hw with hw | hw
  · exact .inl (same List.mem_cons_self (h.2.1 hw))
  · rcases h.2.2 hw with e | ⟨-, hb⟩
    · exact .inl (same List.mem_cons_self e)
    · exact .inr fun b hb' ↦ (hb b hb').2.1

section
variable [Host] {c : Call} {k : Nat} {m1 d : MachineData}

/-- **What `start` leaves**: its postcondition at the runtime's state `σ'`, and the process with `TABLES`' buffers kept. `table`: `TABLE` and its blocks are memory that the program had at the entry. -/
structure StartLeft (c : Call) (m1 d : MachineData) (σ' : RtState) (t' : Option GPowHdr) : Prop where
  post : RtPostW c.rt c.S c.σ σ' (fun p ↦ InRange (c.base + 64#64) 296 p ∨ InRange (at' (reg c.m .rsi) 16) 16 p ∨ InRegions (startWrites c.tb) p) m1 d
  df : d.df = false
  written : OutputWritten d.dmem (reg c.m .rsi) 0 0
  result : ProverAsm.Model.End.StartPost shimRepr c.x (reg c.m .rsi) (c.base + 64#64) c.σ m1 σ' d.dmem
  leaves : StartLeaves c.S c.tb c.σ σ' (c.base + 64#64) m1 d
  kept : Kept c σ' (withTables c.M d.dmem) t' d
  table : ∀ q, TableMem t' q → (c.m.dmem.get? q).isSome ∧ ¬ c.σ.own q
  frame : SameOutside c.m.dmem d.dmem (Frame c)
  mapped : ∀ q, (c.m.dmem.get? q).isSome → ¬ c.σ.own q → (d.dmem.get? q).isSome ∧ ¬ σ'.own q
  same : ∀ q, (c.m.dmem.get? q).isSome → ¬ c.σ.own q → ¬ InRegions (startWrites c.tb) q → ¬ InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q → ¬ InRange (at' (reg c.m .rsi) 16) 16 q → d.dmem.get? q = c.m.dmem.get? q

/-- **The process at `start`'s return.** -/
theorem started_left (hc : c.Legal) (hA : AtStart c k ⟨m1, Kraken.label! startLabel⟩) (hpost : StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x m1 d) : ∃ σ' t', StartLeft c m1 d σ' t' := by
  obtain ⟨σ', hP, hdf, hw, hres, hL⟩ := hpost
  have hsl : reg m1 .rdi = c.base + 64#64 := hA.slot
  have hou : reg m1 .rdx = reg c.m .rsi := hA.output
  rw [hsl, hou] at hP hres
  rw [hou] at hw
  rw [hsl] at hL
  have hrt := hc.run
  have h1 := hrt.1.1
  have h2 := hrt.1.2.1
  have hla := hrt.2.2.1
  have hroom := hc.room.start
  have hS : c.S + 976 ≤ c.n := by unfold Call.S entryFrame at *; omega
  have hsp : (rspOf m1).toNat = (rspOf c.m).toNat - 976 := by rw [show rspOf m1 = _ from hA.frame.rsp]; exact toNat_sub_of_le (S := 976) (by omega)
  have hba : (c.base + 64#64).toNat = (rspOf c.m).toNat - 904 := by
    unfold Call.base
    rw [show rspOf c.m - 968#64 + 64#64 = rspOf c.m - 904#64 by bv_omega]
    exact toNat_sub_of_le (S := 904) (by omega)
  obtain ⟨⟨⟨-, p1⟩, p2, p3, p4, -, p5, p6⟩, p7⟩ := id hP
  -- the call's own bytes
  let P : BitVec 64 → Prop := fun q ↦ scratchRet c.m c.n q ∨ InRange (reg c.m .rsi) 32 q
  have hPo : ∀ {q}, P q → CallByte c.n 8 c.R c.buf c.cap c.m q := fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h))) fun h ↦ .inr (.inl h)
  have hPm : ∀ q, P q → (c.m.dmem.get? q).isSome ∧ ¬ c.σ.own q := by
    rintro q (hq | hq)
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact ⟨hrt.1.2.2 i hi, hrt.2.2.2.1 _ hq⟩
    · refine ⟨?_, (hc.out q hq).2.2⟩
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      obtain ⟨-, -, o3, o4, -⟩ := hc.output
      by_cases h16 : i < 16
      · have hw := (o3.2 (i / 8) (by simp; omega)).2.1 (i % 8) (by simp [leBytes]; omega)
        rw [ProverAsm.Runtime.add_ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at hw
        rw [hw]
        rfl
      · have := o4 (i - 16) (by omega)
        rwa [at', ProverAsm.Runtime.add_ofNat_add, show 16 + (i - 16) = i by omega] at this
  have hinS : ∀ q, InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q → scratchRet c.m c.n q := fun q hq ↦ Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)
  have hsame1 : ∀ q, ¬ P q → m1.dmem.get? q = c.m.dmem.get? q := fun q hq ↦ hA.same q fun h ↦ hq (.inl (hinS q h))
  have up1 : ∀ q, (c.m.dmem.get? q).isSome → (m1.dmem.get? q).isSome := hA.mapped
  have dn1 : ∀ {q}, (m1.dmem.get? q).isNone → (c.m.dmem.get? q).isNone := fun hq ↦ none_of_not fun hx ↦ ProverAsm.Runtime.not_none_of_some (up1 _ hx) hq
  have mapd : ∀ q, (c.m.dmem.get? q).isSome → ¬ c.σ.own q → (d.dmem.get? q).isSome ∧ ¬ σ'.own q := fun q hq ho ↦
    ⟨p1 q (fun h ↦ h.elim ho id) (up1 q hq), fun hx ↦ (p7 q hx).elim ho fun hn ↦ ProverAsm.Runtime.not_none_of_some (up1 q hq) hn⟩
  have samed0 : ∀ q, (c.m.dmem.get? q).isSome → ¬ c.σ.own q → ¬ InRegions (startWrites c.tb) q → ¬ InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q → ¬ InRange (at' (reg c.m .rsi) 16) 16 q → d.dmem.get? q = c.m.dmem.get? q := fun q hq ho hs hp hp' ↦ by
    have hn : ¬ ((rspOf c.m).toNat - c.n ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat) := fun h ↦ hp (by
      rw [Sym.inRange_iff (by rw [toNat_sub_of_le h1]; omega), toNat_sub_of_le h1]
      omega)
    refine (p4 q ?_).trans (hA.same q hp)
    rintro (h | h | (h | h | h) | h)
    · exact ho h
    · rw [scratch_iff (by rw [hsp]; omega), hsp] at h
      omega
    · rw [Sym.inRange_iff (by omega), hba] at h
      omega
    · exact hp' h
    · exact hs h
    · exact ProverAsm.Runtime.not_none_of_some (up1 q hq) h
  have samed : ∀ q, (c.m.dmem.get? q).isSome → ¬ c.σ.own q → ¬ InRegions (startWrites c.tb) q → ¬ P q → d.dmem.get? q = c.m.dmem.get? q := fun q hq ho hs hp ↦ samed0 q hq ho hs (fun h ↦ hp (.inl (hinS q h))) fun h ↦ hp (.inr (by
    obtain ⟨i, hi, rfl⟩ := range_offset h
    rw [at', ProverAsm.Runtime.add_ofNat_add]
    exact inRange_add (by omega)))
  have newb : ∀ b ∈ σ'.live, b ∈ c.σ.live ∨ ∀ q, InRange b.1 b.2 q → c.σ.own q ∨ (c.m.dmem.get? q).isNone := fun b hb ↦ (hL.2.1 b hb).imp_right fun h q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact (h i hi).imp_right dn1
  -- the memory between
  obtain ⟨w, w1, -, w3⟩ := exists_mem P (fun _ ↦ False) d.dmem c.m.dmem
  have w3 : ∀ q, ¬ P q → w.get? q = c.m.dmem.get? q := fun q hq ↦ w3 q hq id
  have wsome : ∀ q, (c.m.dmem.get? q).isSome → (w.get? q).isSome := fun q hq ↦ by
    by_cases hp : P q
    · rw [w1 q hp]
      exact (mapd q hq (hPm q hp).2).1
    · rwa [w3 q hp]
  have wback : ∀ q, (w.get? q).isSome → (c.m.dmem.get? q).isSome := fun q hq ↦ by
    by_cases hp : P q
    · exact (hPm q hp).1
    · rwa [w3 q hp] at hq
  have hKo : ∀ {q}, KeptByte c.σ c.tb c.M c.t q ∨ InRegions execOnly.readOnly q → ¬ P q := fun hq hp ↦ hq.elim (hc.apart _ (hPo hp)) fun ⟨r, hr, hx⟩ ↦ ((hc.execOnly.held r hr).2 _ hx).2.2 (hPo hp)
  have hgotP : ∀ {q}, P q → GotApart q 1 := fun hq ↦ hq.elim (fun hq l hl i hi hx ↦ by
    have e : gotAddr l + BitVec.ofNat 64 i = _ := BarFix.one hx
    exact hrt.2.2.2.2.2 l hl i hi (e ▸ hq)) fun hq ↦ hc.got _ (.inr (.inl hq))
  have hlaw : LiveApart c.σ w := ⟨hla.1, hla.2.1, fun b hb ↦ ⟨fun i hi ↦ wsome _ ((hla.2.2 b hb).1 i hi), (hla.2.2 b hb).2⟩⟩
  have hgsw : GotSlots c.σ w := ⟨fun l hl ↦ ⟨(hrt.2.2.2.2.1.1 l hl).1.of_agree fun i hi ↦ w3 _ fun hp ↦ hgotP hp l hl i hi (by unfold InRange; simp), (hrt.2.2.2.2.1.1 l hl).2⟩, hrt.2.2.2.2.1.2⟩
  have kk : CallerKeeps c.rt c.σ c.tb c.M c.t c.m c.σ { c.m with dmem := w } := {
    quiet := ⟨⟨rfl, rfl⟩, hlaw, fun q hq ↦ w3 q (hKo hq), fun q hq ↦ (hc.kept.kept hla hq).2, fun _ hb _ ↦ hb, fun _ hb ↦ .inl hb⟩
    hole := fun q hq ↦ none_of_not fun hx ↦ ProverAsm.Runtime.not_none_of_some (wback q hx) (hc.kept.hole q hq)
    rt := ⟨c.rt.inv_frame _ _ _ hrt.2.1 fun q hq ↦ w3 q fun hp ↦ (hPm q hp).2 hq, hlaw, hgsw⟩ }
  obtain ⟨t', K, hKb⟩ := hc.kept.keep hla hrt.2.2.2.2.1 kk
  have himg : CallImage proveImageAll c.σ c.tb c.off c.n 8 c.R c.buf c.cap { c.m with dmem := w } := ⟨hc.image.link, K.file, K.loader, {
    held := fun r hr ↦ ⟨(K.image r (List.mem_append_left _ hr)).1, (hc.image.held.held r hr).2⟩
    cells := fun r hr ↦ ⟨(K.image r (List.mem_append_right _ hr)).1, (hc.image.held.cells r hr).2⟩
    cellsNoWrap := hc.image.held.cellsNoWrap
    cellsGot := hc.image.held.cellsGot
    cellsOff := hc.image.held.cellsOff
    cellsApart := hc.image.held.cellsApart }⟩
  have step : StartStep c.tb c.σ σ' w d.dmem := {
    keep := fun q hq ho ↦ mapd q (wback q hq) ho
    same := fun q hq ho hs ↦ by
      by_cases hp : P q
      · exact (w1 q hp).symm
      · exact (samed q (wback q hq) ho hs hp).trans (w3 q hp).symm
    live := hL.1
    new := fun b hb ↦ (newb b hb).imp_right fun h q hq ↦ (h q hq).imp_right fun hn ↦ none_of_not fun hx ↦ ProverAsm.Runtime.not_none_of_some (wback q hx) hn
    apart := p3
    threads := p6 }
  have hg1 : gPowBlocks m1.dmem = gPowBlocks c.m.dmem := gPowBlocks_same fun i hi ↦ hsame1 _ fun hp ↦
    hc.apart _ (hPo hp) (.inr ⟨(addrOf gPowTablesLabel, 56), List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(gPowTablesLabel, 56), by decide +kernel, rfl⟩)), inRange_add hi⟩)
  have hg2 : gPowBlocks w = gPowBlocks c.m.dmem := gPowBlocks_same fun i hi ↦ w3 _ fun hp ↦
    hc.apart _ (hPo hp) (.inr ⟨(addrOf gPowTablesLabel, 56), List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(gPowTablesLabel, 56), by decide +kernel, rfl⟩)), inRange_add hi⟩)
  have ht1 : GPowTablesAt c.σ m1.dmem := gPowTables_same hc.kept.ready.tables (fun i hi ↦ hsame1 _ fun hp ↦
    hc.apart _ (hPo hp) (.inr ⟨(addrOf gPowTablesLabel, 56), List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(gPowTablesLabel, 56), by decide +kernel, rfl⟩)), inRange_add hi⟩))
    fun q hq ↦ hsame1 q fun hp ↦ hc.apart q (hPo hp) (.inl (.inl (.inl (hc.kept.ready.tablesMem q hq))))
  have hbuf : gPowBlocks d.dmem = gPowBlocks c.m.dmem ∨ ∀ b ∈ gPowBlocks d.dmem, b ∉ c.σ.live := hg1 ▸ blocks_left ht1 hL.2.2.1
  have hbl : ∀ b ∈ gPowBlocks d.dmem, b ∈ σ'.live := fun b hb ↦ gPow_live hL.2.2.1.1 hb
  obtain ⟨q1, q2, q3⟩ := ReadyCall.start himg ⟨K.ready, K.table, K.tableApart⟩ K.safe K.map rfl K.keys hlaw step hL.2.2.1.1 hL.2.2.2.2.1 p5 (hg2 ▸ hbuf) hbl
  -- a buffer of `TABLES` in a block that was live is an old one
  have old : ∀ {b q}, b ∈ gPowBlocks d.dmem → InRange b.1 b.2 q → (c.m.dmem.get? q).isSome → ¬ c.σ.own q → c.M q := fun {b q} hb hq h3 h4 ↦ by
    rcases hbuf with e | hn
    · exact hc.kept.ready.tablesMem q ⟨b, e ▸ hb, hq⟩
    · exact ((newb b (hbl b hb)).resolve_left (hn b hb) q hq).elim (fun h ↦ absurd h h4) fun h ↦ absurd h (ProverAsm.Runtime.not_none_of_some h3)
  have off' : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells c.tb, ∀ q, InRange r.1 r.2 q → (c.m.dmem.get? q).isSome ∧ ¬ c.σ.own q ∧ (∀ b ∈ c.σ.live, ¬ InRange b.1 b.2 q) ∧ ¬ P q := fun r hr q hq ↦ by
    have h := hc.kept.image r hr
    exact ⟨BarFix.mapped h.1 hq, (h.2 q hq).1, (h.2 q hq).2, fun hp ↦ hc.apart q (hPo hp) (.inr ⟨r, hr, hq⟩)⟩
  have offl : ∀ {q}, (c.m.dmem.get? q).isSome → ¬ c.σ.own q → (∀ b ∈ c.σ.live, ¬ InRange b.1 b.2 q) → ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q := fun h3 h4 h5 b hb hx ↦
    (newb b hb).elim (fun hb' ↦ h5 b hb' hx) fun h ↦ (h _ hx).elim h4 (ProverAsm.Runtime.not_none_of_some h3)
  have fixd : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → d.dmem.get? q = c.m.dmem.get? q := fun r hr q hq ↦ by
    obtain ⟨g1, g2, -, g4⟩ := off' r (List.mem_append_left _ (List.mem_append_left _ hr)) q hq
    exact samed q g1 g2 (fun hs ↦ (writable_facts hc.image (stat_image (written_stat hs))).2 ⟨r, hr, hq⟩) g4
  have exe : ∀ q, InRegions execOnly.readOnly q → (c.m.dmem.get? q).isSome ∧ ¬ c.σ.own q ∧ (∀ b ∈ c.σ.live, ¬ InRange b.1 b.2 q) ∧ d.dmem.get? q = c.m.dmem.get? q := fun q hq ↦ by
    obtain ⟨r, hr, hx⟩ := id hq
    obtain ⟨g1, g2⟩ := hc.execOnly.held r hr
    refine ⟨BarFix.mapped g1 hx, (g2 q hx).1, (g2 q hx).2.1, samed q (BarFix.mapped g1 hx) (g2 q hx).1 (fun hs ↦ ?_) fun hp ↦ (g2 q hx).2.2 (hPo hp)⟩
    obtain ⟨v, hv, hy⟩ := stat_image (written_stat hs)
    refine hc.execOnly.off r hr v ?_ q hx hy
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
      exact List.mem_append_left _ (List.mem_map.2 ⟨l, proveAll_sameRest.statics l hl, rfl⟩)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
      exact List.mem_append_right _ (List.mem_map.2 ⟨l, proveAll_sameRest.locals l hl, rfl⟩)
  have hkeys : ∀ r ∈ [(keysCell c.tb, 24)], r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells c.tb := fun r hr ↦ by
    obtain rfl := List.mem_singleton.1 hr
    exact List.mem_append_right _ (List.mem_map.2 ⟨_, ready_listed.2.2.2.2.2.1, rfl⟩)
  have K' : KeptState σ' c.tb c.off (withTables c.M d.dmem) t' d := {
    ready := q1.toReadyState
    safe := q2
    map := q3
    image := fun r hr ↦ ⟨fun i hi ↦ (mapd _ (off' r hr _ (inRange_add hi)).1 (off' r hr _ (inRange_add hi)).2.1).1, fun q hq ↦
      have ⟨g1, g2, g3, _⟩ := off' r hr q hq
      ⟨(mapd q g1 g2).2, offl g1 g2 g3⟩⟩
    hole := fun q hq ↦ hL.2.2.2.2.2.2 q hq (by rw [hsame1 q fun hp ↦ ProverAsm.Runtime.not_none_of_some (hPm q hp).1 (hc.kept.hole q hq)]; exact hc.kept.hole q hq)
    file := hc.kept.file.of_same fixd
    loader := hc.kept.loader.of_same fixd
    execFile := hc.kept.execFile.of_same fun r hr q hq ↦ (exe q ⟨r, by
      simpa only [Image.fixed, Image.loaderWords, execOnly_objects.got, execOnly_objects.weak, execOnly_objects.tls, List.map_nil, List.append_nil] using hr, hq⟩).2.2.2
    table := q1.table
    tableApart := q1.tableApart
    keys := fun p hp hk ↦ hp.elim (fun hp ↦ hc.kept.keys p hp hk) fun ⟨b, hb, hq⟩ ↦ by
      obtain ⟨g1, g2, g3, -⟩ := off' _ (hkeys _ (List.mem_singleton_self _)) p hk
      exact offl g1 g2 g3 b (hbl b hb) hq
    objects := ⟨fun q hq hX ↦ hq.elim (fun hq ↦ hc.kept.objects.1 q hq hX) fun ⟨b, hb, hq⟩ ↦ by
      obtain ⟨g1, g2, g3, -⟩ := exe q hX
      exact offl g1 g2 g3 b (hbl b hb) hq, fun q hq hX ↦ by
      obtain ⟨g1, g2, g3, g4⟩ := exe q hX
      rcases hq with hq | hq | ⟨b, hb, hq⟩
      · exact (mapd q g1 g2).2 hq
      · rw [g4] at hq
        exact ProverAsm.Runtime.not_none_of_some g1 hq
      · exact offl g1 g2 g3 b hb hq⟩ }
  refine ⟨σ', t', hP, hdf, hw, hres, hL, ⟨⟨p2, p3, p5⟩, K', fun q hq ↦ (p7 q hq).imp_right fun h ↦ .inl (dn1 h), fun b hb hn ↦ ⟨hL.1 b hb, K'.off_block p3 (hL.1 b hb) ?_⟩, fun b hb ↦ (newb b hb).imp_right fun h q hq ↦ (h q hq).imp_right .inl, fun q hq ↦ ?_⟩,
    fun q hq ↦ ?_, fun q hq ↦ ?_, mapd, samed0⟩
  · -- a block with no kept byte has none now
    have hoff := hc.kept.off_block hla hb hn
    rintro ⟨q, hq, hx⟩
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    have g1 := (hla.2.2 b hb).1 i hi
    have g2 := hla.1 b hb i hi
    rcases hq with (hq | ⟨a, ha, hq⟩) | hq
    · exact hn ⟨_, .inl hq, hx⟩
    · exact hn ⟨_, .inl (old ha hq g1 g2), hx⟩
    · exact hoff _ hx (hKb _ (.inl (.inl (.inr hq))))
  · -- a kept byte was kept, or is memory that the runtime handed out
    have one : ∀ {q}, withTables c.M d.dmem q ∨ TableMem t' q → KeptByte c.σ c.tb c.M t' q ∨ Free c q := by
      rintro q ((hq | ⟨a, ha, hq⟩) | hq)
      · exact .inl (.inl (.inl (.inl hq)))
      · by_cases h3 : (c.m.dmem.get? q).isSome ∧ ¬ c.σ.own q
        · exact .inl (.inl (.inl (.inl (old ha hq h3.1 h3.2))))
        · by_cases h4 : c.σ.own q
          · exact .inr (.inl h4)
          · exact .inr (.inr (.inl (none_of_not fun h5 ↦ h3 ⟨h5, h4⟩)))
      · exact .inl (.inl (.inl (.inr hq)))
    rcases hq with (hq | ⟨b, hb, ⟨p, hp, hx⟩, hq⟩) | hq
    · exact (one hq).imp_left (hKb q)
    · rcases newb b hb with hb' | hn
      · refine .inl (hKb q (.inl (.inr ⟨b, hb', ⟨p, ?_, hx⟩, hq⟩)))
        obtain ⟨i, hi, rfl⟩ := range_offset hx
        rcases hp with (hp | ⟨a, ha, hp⟩) | hp
        · exact .inl hp
        · exact .inl (old ha hp ((hla.2.2 b hb').1 i hi) (hla.1 b hb' i hi))
        · exact .inr hp
      · exact .inr ((hn q hq).imp_right .inl)
    · exact .inl (.inr hq)
  · rcases table_facts (tb := c.tb) K.table hq with h | ⟨b, hb, h⟩
    · obtain ⟨⟨h1, h2, -⟩, -⟩ := writable_facts himg h
      exact ⟨wback q h1, h2⟩
    · obtain ⟨i, hi, rfl⟩ := range_offset h
      exact ⟨(hla.2.2 b hb).1 i hi, hla.1 b hb i hi⟩
  · have g1 : (c.m.dmem.get? q).isSome := Classical.byContradiction fun h ↦ hq (.inr (.inr (.inr (.inr (none_of_not h)))))
    have hns : ¬ InRegions (startWrites c.tb) q := fun h ↦ hq (.inr (.inr (.inr (.inl (.inr (.inl (.inl (.inr (written_stat h)))))))))
    exact samed0 q g1 (fun h ↦ hq (.inr (.inr (.inl h)))) hns (fun h ↦ hq (.inr (.inl h))) fun h ↦ hq (.inl (.inl h))

end

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.started_left
