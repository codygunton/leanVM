import ProverX64V3Clmul.Shim.ExecuteJoin.StartedKept
import ProverAsm.Heavy

/-!
# `leanvm_prover_execute` from `start`'s return with a program to the call of `cpu::execute::execute` (x86-64)

**`started_ok`**: `StartedOk`. `started_call` gives the machine at the call, `carried` the process. Here are the program and its witness, whose blocks `start` has made (`Made`), and the call's other facts (`AtExecute`).
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (HeapBlock ProgramRepr fieldOf wBlocks elemBlocks programBlocks WitnessShape)
open ProverAsm.Model.End.Repr (callRepr shimRepr)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Execute.ExecOnce (KeptByte ObjectsAt ExecLoaded execOnly execCode_of_listPlaced)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt inRange_num)
open ProverX64V3Clmul.Shim.Drop (wordOf_eq_of wordOf8_lt)
open ProverX64V3Clmul.Shim.ExecuteExit (base_toNat frm_toNat rsp_facts frm_obj stk_iff wBlocks_buf wBlocks_elem wBlocks_congr stat_img)
open ProverX64V3Clmul.Shim.StartK (startBlocks startWrites)

/-- **A witness lies in its blocks.** -/
theorem witness_in {PR : ProgramRepr} {d : DataMem} {w n cap : Nat} {ws : List (String × List (List LeanVM.Parameters.E))} (h : SliceAt 48 8 PR.witnessElem d w ws) (hn : n = ws.length) (hc : n ≤ cap) : WitnessIn PR d w ws (wBlocks d w n cap) := fun d' hd' ↦ by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun i hi ↦ ?_⟩
  have hin : i < n := by rw [hn]; exact hi
  have e : BitVec.ofNat 64 (w + 48 * i) = BitVec.ofNat 64 w + BitVec.ofNat 64 (48 * i) := BitVec.ofNat_add _ _
  have h4 := h4 i hi
  rw [e] at h4 ⊢
  refine PR.witnessElem_frame h4 (fun o ho ↦ ?_) fun b hb o ho ↦ hd' b (wBlocks_elem hin hb) o ho
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact hd' _ (wBlocks_buf (d := d) (w := w) (n := n) (cap := cap) (by omega)) (48 * i + o) (by show 48 * i + o < 48 * cap; omega)

section
variable [Host] {c : Call} {k : Nat} {m1 d m2 : MachineData} {σ : RtState} {t t2 : Option GPowHdr} {q : BitVec 64}

/-- The slot of `start`. -/
abbrev slotOf (c : Call) : BitVec 64 := c.base + 64#64

/-- The blocks of the program in the slot, then its witness's. -/
abbrev madeBl (c : Call) (d : MachineData) : List HeapBlock := programBlocks d.dmem (slotOf c) ++ wBlocks d.dmem (fieldOf d.dmem (slotOf c) 28) (fieldOf d.dmem (slotOf c) 29) (fieldOf d.dmem (slotOf c) 27)

/-- **The program that `start` has made**, in the slot. -/
structure Made (c : Call) (σ : RtState) (p : ProverAsm.Model.Shim.Program) (d : MachineData) : Prop where
  made : StartProgram c.x p
  program : callRepr.programAt d.dmem (slotOf c) p (programBlocks d.dmem (slotOf c))
  witness : SliceAt 48 8 callRepr.witnessElem d.dmem (fieldOf d.dmem (slotOf c) 28) p.decoded.witness
  len : fieldOf d.dmem (slotOf c) 29 = p.decoded.witness.length
  cap : fieldOf d.dmem (slotOf c) 29 ≤ fieldOf d.dmem (slotOf c) 27 ∧ fieldOf d.dmem (slotOf c) 27 < 2 ^ 63
  shape : WitnessShape d.dmem (fieldOf d.dmem (slotOf c) 28) (fieldOf d.dmem (slotOf c) 29)
  out : fieldOf d.dmem (slotOf c) 30 = (reg c.m .rsi).toNat
  input : ∀ j < 6, fieldOf d.dmem (slotOf c) (31 + j) = (publicInputWords c.x.input).getD j 0
  nodup : (madeBl c d).Nodup
  live : ∀ b ∈ madeBl c d, 0 < b.2 ∧ b ∈ σ.live
  fresh : ∀ b ∈ madeBl c d, ∀ q, InRange b.1 b.2 q → c.σ.own q ∨ (c.m.dmem.get? q).isNone
  tables : ∀ b ∈ gPowBlocks d.dmem, b ∉ madeBl c d

/-- **A success of `start` has made a program.** -/
theorem made_of (L : StartLeft c m1 d σ t) (hA : AtStart c k ⟨m1, Kraken.label! startLabel⟩) (h0 : fieldOf d.dmem (slotOf c) 0 ≠ 2 ^ 64 - 1) : ∃ p, Made c σ p d := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h⟩ := L.result
  rcases hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput c.x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o with s | ⟨q, o'⟩
  · rw [hs] at h
    exact absurd h.1 h0
  rw [hs] at h
  obtain ⟨-, p, bl, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := h
  have hbl : bl = programBlocks d.dmem (slotOf c) := e3.2.2
  subst hbl
  refine ⟨p, ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, ⟨a3, a4, a5, a6, a7, a8, a9, a10⟩, q, ?_, e2⟩, e3, e2.witness ▸ e4, e2.witness ▸ e5, ⟨e6, e7⟩, e8, e9, e10, e11, fun b hb ↦ ⟨(e12 b hb).1, (e12 b hb).2.1⟩, fun b hb q hq ↦ ?_, (L.leaves.2.2.2.1 h0).2⟩
  · unfold ProverAsm.Model.End.startRun
    change (fun x ↦ x.1) <$> ProverAsm.Model.Shim.start _ _ o = _
    rw [hs]
    rfl
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    refine ((e12 b hb).2.2 i hi).imp_right fun h ↦ Option.isNone_iff_eq_none.2 ?_
    by_contra hn
    exact ProverAsm.Runtime.not_none_of_some (hA.mapped _ (Option.isSome_iff_ne_none.2 hn)) h

/-- **The program's blocks are off all that the program had at the entry.** -/
theorem Made.off {p : ProverAsm.Model.Shim.Program} (P : Made c σ p d) {b : HeapBlock} (hb : b ∈ madeBl c d) (hq : InRange b.1 b.2 q) (h1 : (c.m.dmem.get? q).isSome) (h2 : ¬ c.σ.own q) : False :=
  (P.fresh b hb q hq).elim h2 fun h ↦ ProverAsm.Runtime.not_none_of_some h1 h

/-- **A made block** was not live at the entry, and has no shared byte. -/
theorem Made.block {p : ProverAsm.Model.Shim.Program} (P : Made c σ p d) (L : StartLeft c m1 d σ t) (hc : c.Legal) (C : Carried c σ (withTables c.M d.dmem) t d m2 t2) {b : HeapBlock} (hb : b ∈ madeBl c d) :
    b ∈ σ.live ∧ b ∉ c.σ.live ∧ ¬ Meets (shared c (withTables c.M d.dmem) t2) b := by
  have hl := (P.live b hb).2
  have hla := L.kept.run.2.1
  have one : ∀ {q}, withTables c.M d.dmem q ∨ TableMem t q → ¬ InRange b.1 b.2 q := by
    rintro q ((h | ⟨b', hb', h⟩) | h) hq
    · exact P.off hb hq (hc.kept.map q h) (hc.kept.safe q h).1
    · have hl' : b' ∈ σ.live := gPow_live L.leaves.2.2.1.1 hb'
      exact P.tables b' hb' (liveApart_eq hla hl' hl h hq ▸ hb)
    · exact P.off hb hq (L.table q h).1 (L.table q h).2
  refine ⟨hl, fun h ↦ ?_, fun ⟨q, hq, hx⟩ ↦ ?_⟩
  · have hq : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_add (P.live b hb).1
    exact P.off hb hq ((hc.run.2.2.1.2.2 b h).1 0 (P.live b hb).1) (hc.run.2.2.1.1 b h 0 (P.live b hb).1)
  have key : KeptByte σ c.tb (withTables c.M d.dmem) t q → False := by
    rintro ((h | ⟨b1, hb1, ⟨p, hp, hpx⟩, h⟩) | ⟨r, hr, h⟩)
    · exact one h hx
    · exact one hp (liveApart_eq hla hb1 hl h hx ▸ hpx)
    · exact ((L.kept.state.image r hr).2 q h).2 b hl hx
  rcases hq with (h | h) | h
  · exact one (.inl h) hx
  · exact key (.inr (stat_img h))
  · exact key (C.back q (.inl (.inl (.inr h))))

/-- **A byte of a made block** is as at `start`'s return. -/
theorem Made.same {p : ProverAsm.Model.Shim.Program} (P : Made c σ p d) {M : BitVec 64 → Prop} (C : Carried c σ M t d m2 t2) {b : HeapBlock} (hb : b ∈ madeBl c d) (hq : InRange b.1 b.2 q) : m2.dmem.get? q = d.dmem.get? q :=
  C.same q fun h ↦ (C.stack q (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).2.2.1 b (P.live b hb).2 hq

omit [Host] in
/-- A word of the call's own copy. -/
theorem copied_word {a s n j : Nat} (h : ∀ i < n, m2.dmem.get? (c.base + BitVec.ofNat 64 (a + i)) = d.dmem.get? (c.base + BitVec.ofNat 64 (64 + s + i))) {j' : Nat} (hj : 8 * j + 8 ≤ n) (hs : s + 8 * j = 8 * j') :
    fieldOf m2.dmem (c.base + BitVec.ofNat 64 a) j = fieldOf d.dmem (slotOf c) j' := by
  show wordOf m2.dmem (c.base + BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * j)) 8 = wordOf d.dmem (c.base + BitVec.ofNat 64 64 + BitVec.ofNat 64 (8 * j')) 8
  have key : ∀ i < 8, m2.dmem.get? (c.base + BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) = d.dmem.get? (c.base + BitVec.ofNat 64 64 + BitVec.ofNat 64 (8 * j') + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add]
    have h := h (8 * j + i) (by omega)
    rwa [show 64 + s + (8 * j + i) = 64 + (8 * j' + i) by omega] at h
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [key i (List.mem_range.mp hi)]

omit [Host] in
/-- A fact of some blocks, where the last ones are given in another way. -/
private theorem blocks_eq {Q : HeapBlock → Prop} {l l1 l2 : List HeapBlock} (e : l2 = l1) (h1 : (l ++ l1).Nodup) (h2 : ∀ b ∈ l ++ l1, Q b) : (l ++ l2).Nodup ∧ ∀ b ∈ l ++ l2, Q b := e ▸ ⟨h1, h2⟩

/-- **The objects of the call** are parts of the entry's frame above its return address. -/
theorem objs_frame (X : Copied c k d m2) : ∀ o ∈ [(reg m2 .rdi, 296), (reg m2 .rsi, 216), (reg m2 .r8, 48)], ∃ a, o.1 = c.base + BitVec.ofNat 64 a ∧ 64 ≤ a ∧ a + o.2 ≤ 976 ∧ 0 < o.2 := by
  rintro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact ⟨64, X.rdi, by decide, by show 64 + 296 ≤ 976; decide, by show 0 < 296; decide⟩
  · exact ⟨704, X.rsi, by decide, by show 704 + 216 ≤ 976; decide, by show 0 < 216; decide⟩
  · exact ⟨656, X.r8, by decide, by show 656 + 48 ≤ 976; decide, by show 0 < 48; decide⟩

/-- A part of the frame above the return address: the entry's stack, off the callee's. -/
theorem part_off (hc : c.Legal) (X : Copied c k d m2) {a n : Nat} (h1 : 64 ≤ a) (h2 : a + n ≤ 976) (h3 : 0 < n) : NoWrap (c.base + BitVec.ofNat 64 a) n ∧ ∀ q, InRange (c.base + BitVec.ofNat 64 a) n q → scratchRet c.m c.n q ∧ ¬ scratchRet m2 c.S q := by
  have h0 := rsp_facts hc
  have e := frm_toNat hc (o := a) (by omega) (.inl (by omega))
  have hr : (rspOf m2).toNat = (rspOf c.m).toNat - 976 := by rw [X.rsp]; exact toNat_sub_of_le (S := 976) (by omega)
  have hS : c.S = c.n - 976 := rfl
  refine ⟨by unfold NoWrap; omega, fun q hq ↦ ?_⟩
  rw [inRange_num e (by omega)] at hq
  rw [stk_iff hc, ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega)]
  omega

/-- **`TABLES` is built at the call**, if it is at `start`'s return. -/
theorem built_at {M : BitVec 64 → Prop} (C : Carried c σ M t d m2 t2) (h : wordOf d.dmem (addrOf gPowTablesLabel + 48#64) 4 = 0) : ProverAsm.Contract.Layout.TablesBuilt m2.dmem := by
  have key : ∀ i < 4, m2.dmem.get? (addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i) = d.dmem.get? (addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hw := stat_img (written_stat (tables_written (tb := c.tb) (i := 48 + i) (by omega)))
    rw [← ProverAsm.Runtime.add_ofNat_add] at hw
    exact C.same _ fun h ↦ (C.stack _ (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).2.2.2.1 (.inr hw)
  exact (ProverAsm.Runtime.wordOf_congr key).trans h

/-- **The state at the call of `cpu::execute::execute`.** -/
theorem at_execute {p : ProverAsm.Model.Shim.Program} (hAll : AllPlaced) (L : StartLeft c m1 d σ t) (hc : c.Legal) (hA : AtStart c k ⟨m1, Kraken.label! startLabel⟩) (X : Copied c k d m2) (C : Carried c σ (withTables c.M d.dmem) t d m2 t2) (P : Made c σ p d)
    (h0 : fieldOf d.dmem (slotOf c) 0 ≠ 2 ^ 64 - 1) : AtExecute c k σ (withTables c.M d.dmem) t2 p (programBlocks d.dmem (slotOf c)) m2 := by
  have h1 := rsp_facts hc
  have hr : (rspOf m2).toNat = (rspOf c.m).toNat - 976 := by rw [X.rsp]; exact toNat_sub_of_le (S := 976) (by omega)
  have hS : c.S = c.n - 976 := rfl
  have objs := objs_frame X
  have off : ∀ q, callMine c.S m2 q → scratchRet c.m c.n q := by
    rintro q (h | ⟨o, ho, h⟩)
    · exact C.down q h
    · obtain ⟨a, e, a1, a2, a3⟩ := objs o ho
      exact ((part_off hc X a1 a2 a3).2 q (e ▸ h)).1
  have I := C.image hc fun q hq ↦ off q (.inr ⟨(reg m2 .rsi, 216), by simp, Nat.lt_of_lt_of_le hq (show 32 ≤ 216 by decide)⟩)
  have Sh := C.shared L hc I
  have hT : withTables (withTables c.M d.dmem) m2.dmem = withTables c.M d.dmem := by
    funext q
    exact propext ⟨fun h ↦ h.elim id fun h ↦ C.kept.state.ready.tablesMem q h, .inl⟩
  -- the program
  have hrdx : (reg m2 .rdx).toNat = fieldOf d.dmem (slotOf c) 28 := by rw [X.rdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (wordOf8_lt _ _)
  have hrcx : (reg m2 .rcx).toNat = fieldOf d.dmem (slotOf c) 29 := by rw [X.rcx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (wordOf8_lt _ _)
  have bytes : ∀ b ∈ madeBl c d, ∀ i < b.2, m2.dmem.get? (b.1 + BitVec.ofNat 64 i) = d.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ P.same C hb (inRange_add hi)
  have prog : callRepr.programAt m2.dmem (reg m2 .rsi) p (programBlocks d.dmem (slotOf c)) := by
    rw [X.rsi]
    refine ProgramRepr.programAt_copy P.program (fun i hi ↦ ?_) fun b hb ↦ bytes b (List.mem_append_left _ hb)
    show m2.dmem.get? (c.base + BitVec.ofNat 64 704 + BitVec.ofNat 64 i) = d.dmem.get? (c.base + BitVec.ofNat 64 64 + BitVec.ofNat 64 i)
    rw [ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add]
    exact X.program i hi
  have wit : WitnessIn callRepr m2.dmem (reg m2 .rdx).toNat p.decoded.witness (wBlocks d.dmem (fieldOf d.dmem (slotOf c) 28) (fieldOf d.dmem (slotOf c) 29) (fieldOf d.dmem (slotOf c) 27)) := fun d' hd' ↦ by
    rw [hrdx]
    exact witness_in P.witness P.len P.cap.1 d' fun b hb i hi ↦ (hd' b hb i hi).trans (bytes b (List.mem_append_right _ hb) i hi)
  have blk : ∀ b ∈ madeBl c d, b ∈ σ.live ∧ b ∉ c.σ.live ∧ ¬ Meets (shared c (withTables c.M d.dmem) t2) b := fun b hb ↦ P.block L hc C hb
  have hoff : ∀ b ∈ madeBl c d, ∀ i < b.2, ¬ scratchRet m2 c.S (b.1 + BitVec.ofNat 64 i) := fun b hb i hi h ↦ (C.stack _ (C.down _ h)).2.2.1 b (blk b hb).1 (inRange_add hi)
  have f0 : fieldOf m2.dmem (c.base + 32#64) 0 = fieldOf d.dmem (slotOf c) 27 := copied_word (a := 32) (s := 216) X.vec (by decide) (by decide)
  have f1 : fieldOf m2.dmem (c.base + 32#64) 1 = fieldOf d.dmem (slotOf c) 28 := copied_word (a := 32) (s := 216) X.vec (by decide) (by decide)
  have f2 : fieldOf m2.dmem (c.base + 32#64) 2 = fieldOf d.dmem (slotOf c) 29 := copied_word (a := 32) (s := 216) X.vec (by decide) (by decide)
  have frm : ∀ {a n : Nat}, a + n ≤ 976 → Mapped m2.dmem (c.base + BitVec.ofNat 64 a) n := fun h i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (C.stack _ (frm_obj hc (by omega))).1
  have hpub : ∀ j < 6, fieldOf m2.dmem (reg m2 .r8) j = (publicInputWords c.x.input).getD j 0 := fun j hj ↦ by
    rw [X.r8]
    exact (copied_word (a := 656) (s := 248) X.input (by omega) (by omega)).trans (P.input j hj)
  have args : CpuProvePreGot callRepr c.rt c.S σ c.x p (programBlocks d.dmem (slotOf c)) (reg m2 .r9).toNat m2 := by
    have got : ∀ {a n : Nat}, a + n ≤ 976 → GotApart (c.base + BitVec.ofNat 64 a) n := fun h ↦ ExecuteExit.frm_got hc h
    refine ⟨C.rt, ⟨by have := h1.2.2.2; omega, X.df.trans L.df⟩, prog, fun b hb ↦ (blk b (List.mem_append_left _ hb)).1, fun b hb ↦ hoff b (List.mem_append_left _ hb), wit _ fun _ _ _ _ ↦ rfl,
      ⟨_, wit, fun b hb ↦ ⟨(blk b (List.mem_append_right _ hb)).1, hoff b (List.mem_append_right _ hb)⟩⟩, hrcx.trans P.len, hpub, rfl, fun o ho ↦ ?_, ⟨by rw [X.rdi]; exact got (a := 64) (by decide), by rw [X.rsi]; exact got (a := 704) (by decide)⟩, by have := h1.2.2.2; omega⟩
    obtain ⟨a, e, a1, a2, a3⟩ := objs o ho
    obtain ⟨b1, b2⟩ := part_off hc X a1 a2 a3
    rw [e]
    exact ⟨frm a2, b1, fun i hi ↦ ⟨(C.stack _ (b2 _ (inRange_add hi)).1).2.1, (b2 _ (inRange_add hi)).2⟩⟩
  have mem : SharedCall callRepr c.tb c.cell c.off c.σ c.m (shared c (withTables c.M d.dmem) t2) c.S σ p (programBlocks d.dmem (slotOf c)) m2 := {
    shared := ⟨Sh, fun q hq ↦ ⟨fun h ↦ C.held_off hq (off q (.inl h)), fun o ho h ↦ C.held_off hq (off q (.inr ⟨o, ho, h⟩))⟩⟩
    inputs := ⟨fun b hb ↦ (blk b (List.mem_append_left _ hb)).2.2, _, wit, fun b hb ↦ ⟨(blk b (List.mem_append_right _ hb)).1, (blk b (List.mem_append_right _ hb)).2.2, fun i hi ↦ ⟨hoff b (List.mem_append_right _ hb) i hi, id⟩⟩⟩
    hole := C.kept.state.hole
    image := I
    off := fun q hq hf ↦ by
      rcases hq with hq | hq
      · obtain ⟨r, hr, hx⟩ := hf
        exact C.img (List.mem_append_left _ (List.mem_append_left _ hr)) hx (off q hq)
      · exact shared_fixed I C.kept.state.safe C.kept.state.table hq hf
    live := fun q hq ↦ (C.stack q (off q hq)).2.2.1 }
  have loaded : ExecLoaded (coreWrites c σ (withTables c.M d.dmem) t2 m2) σ m2 c.tb c.off := by
    have k0 : ∀ q, InRegions execOnly.readOnly q → ¬ scratchRet c.m c.n q := fun q hq h ↦ (C.stack q h).2.2.2.2 hq
    have E0 := ObjectsAt.extra hc.execOnly
    have src : ∀ q, InRegions execOnly.readOnly q → ¬ SrcByte σ m2 q := fun q hq h ↦ C.kept.state.objects.2 q h hq
    have ex : ExtraKept (InRegions execOnly.readOnly) m2.dmem c.S σ m2 := {
      same := fun _ _ ↦ rfl
      mapped := fun q hq ↦ Option.isSome_iff_ne_none.2 fun h ↦ src q hq (.inr (.inl (Option.isNone_iff_eq_none.2 h)))
      off := fun q hq ↦ ⟨fun h ↦ src q hq (.inl h), fun b hb h ↦ src q hq (.inr (.inr ⟨b, hb, h⟩)), by
        rintro (h | h | h | h)
        · exact h
        · exact k0 q hq (off q (.inr ⟨(reg m2 .rsi, 216), by simp, Nat.lt_of_lt_of_le h (show 32 ≤ 216 by decide)⟩))
        · rw [Nat.zero_mul] at h
          exact Nat.not_lt_zero _ h
        · exact k0 q hq (C.down q h)⟩
      objs := fun o ho i hi h ↦ k0 _ h (off _ (.inr ⟨o, ho, inRange_add hi⟩)) }
    have ex0 : ExtraKept (InRegions execOnly.readOnly) c.m.dmem c.S σ m2 := { ex with
      same := fun q hq ↦ by
        have hn : ¬ InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q := fun h ↦ k0 q hq (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
        refine (C.same q hn).trans (L.same q (E0.mapped q hq) (E0.off q hq).1 (E0.start q hq) hn fun h ↦ (E0.off q hq).2.2 (.inr (.inl ?_)))
        obtain ⟨j, hj, e⟩ := range_offset h
        rw [e, at', ProverAsm.Runtime.add_ofNat_add]
        exact inRange_add (by omega) }
    have h := ExecLoaded.at_call_of (ObjectsAt.at_cpu hc.execOnly ex0) C.kept.state.table C.kept.state.objects.1 ex (hT.symm ▸ mem) hc.execLink (execCode_of_listPlaced hAll.1).2.2
    rw [hT] at h
    exact h
  have wbl : wBlocks m2.dmem (reg m2 .rdx).toNat (reg m2 .rcx).toNat (fieldOf m2.dmem (c.base + 32#64) 0) = wBlocks d.dmem (fieldOf d.dmem (slotOf c) 28) (fieldOf d.dmem (slotOf c) 29) (fieldOf d.dmem (slotOf c) 27) ∧ WitnessShape m2.dmem (reg m2 .rdx).toNat (reg m2 .rcx).toNat := by
    obtain ⟨w1, w2⟩ := wBlocks_congr (d := d.dmem) (d' := m2.dmem) P.cap.1 P.shape fun b hb ↦ bytes b (List.mem_append_right _ hb)
    rw [hrdx, hrcx, f0]
    refine ⟨w1, fun i hi ↦ ?_⟩
    rw [w2 i hi 5 (by decide), w2 i hi 3 (by decide)]
    exact P.shape i hi
  have out : ∀ q, InRange (reg c.m .rsi) 32 q → ¬ scratchRet c.m c.n q := fun q hq ↦ (hc.out q hq).2.1
  have offS : ∀ {q}, ¬ scratchRet c.m c.n q → ¬ InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q := fun h h' ↦ h (Nat.lt_of_lt_of_le h' (Nat.le_add_right _ _))
  have word : ∀ {a s v : Nat}, a + 8 ≤ 976 → (∀ i < 8, m2.dmem.get? (c.base + BitVec.ofNat 64 (a + i)) = d.dmem.get? (c.base + BitVec.ofNat 64 (64 + 8 * s + i))) → fieldOf d.dmem (slotOf c) s = v → ProverAsm.Runtime.WordAt m2.dmem (c.base + BitVec.ofNat 64 a) 8 v := fun {a s v} ha h hv ↦ by
    refine ⟨frm ha, ?_⟩
    have h := (copied_word (j := 0) h (by decide) (by omega)).trans hv
    rwa [show fieldOf m2.dmem (c.base + BitVec.ofNat 64 a) 0 = wordOf m2.dmem (c.base + BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * 0)) 8 from rfl, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h
  exact {
    frame := {
      rsp := X.rsp
      ret := X.ret
      saved := fun s hs ↦ by
        have h8 : 8 ≤ s.2 ∧ s.2 ≤ 48 := (by decide : ∀ s ∈ savedSlots, 8 ≤ s.2 ∧ s.2 ≤ 48) s hs
        refine ((L.saved hc hA).1 s hs).of_agree fun i hi ↦ ?_
        have e : (rspOf c.m - BitVec.ofNat 64 s.2 + BitVec.ofNat 64 i).toNat = (rspOf c.m).toNat - s.2 + i := by rw [toNat_add_of_lt (by rw [toNat_sub_of_le (by omega)]; omega), toNat_sub_of_le (by omega)]
        exact X.same _ (by omega) (by omega)
      back := fun q hq ↦ by
        rw [inRange_num rfl (by omega)] at hq
        refine (X.same q (by omega) (by omega)).trans ((L.frame_byte hc hA (by omega) (by omega) (by omega)).trans (hA.frame.back q ?_))
        rw [inRange_num rfl (by omega)]
        omega }
    result := X.rdi
    program := X.rsi
    input := X.r8
    made := P.made
    args := args
    memory := mem
    places := by
      have ap : ∀ {a n b k : Nat}, 64 ≤ a → a + n ≤ 976 → b + k ≤ 976 → 0 < k → 0 < n → (a + n ≤ b ∨ b + k ≤ a) → Apart (c.base + BitVec.ofNat 64 a) n (c.base + BitVec.ofNat 64 b) k := fun h1 h2 h3 h4 h5 h6 ↦ by
        unfold Apart
        rw [frm_toNat hc (by omega) (.inl (by omega)), frm_toNat hc (by omega) (.inl (by omega))]
        omega
      have got : ∀ {a n : Nat}, a + n ≤ 976 → GotApart (c.base + BitVec.ofNat 64 a) n := fun h ↦ ExecuteExit.frm_got hc h
      refine ⟨?_, ?_, ?_, ?_, ?_, fun b hb q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · rw [X.rsi, X.rdi]; exact ap (a := 704) (b := 64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [X.r8, X.rdi]; exact ap (a := 656) (b := 64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [X.r8, X.rsi]; exact ap (a := 656) (b := 704) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [X.rsi]; exact got (a := 704) (by decide)
      · rw [X.r8]; exact got (a := 656) (by decide)
      · exact mem.live q (.inl h) b hb hq
      · exact mem.live q (.inr ⟨(reg m2 .rsi, 216), by simp, h⟩) b hb hq
      · exact mem.live q (.inr ⟨(reg m2 .r8, 48), by simp, h⟩) b hb hq
    loaded := loaded
    built := built_at C (L.leaves.2.2.2.1 h0).1.2
    witness := ⟨f1.trans hrdx.symm, f2.trans hrcx.symm, by rw [hrcx, f0]; exact P.cap.1, by rw [f0]; exact P.cap.2, wbl.2⟩
    copies := ⟨word (a := 8) (s := 29) (by decide) X.len hrcx.symm, word (a := 24) (s := 28) (by decide) X.ptr hrdx.symm⟩
    blocks := blocks_eq wbl.1 P.nodup blk
    out := by
      refine ⟨X.r15, ?_⟩
      have mv : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt (fun _ ↦ True) d.dmem (at' (reg c.m .rsi) o) v → WordAt (fun _ ↦ True) m2.dmem (at' (reg c.m .rsi) o) v := fun {o v} ho ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i hi ↦ by
        have hi' : i < 8 := by simpa [leBytes] using hi
        refine (C.same _ (offS (out _ ?_))).trans (h2 i hi)
        rw [at', ProverAsm.Runtime.add_ofNat_add]
        exact inRange_add (by omega), h3⟩
      exact ⟨mv (by decide) L.written.1, mv (by decide) L.written.2⟩
    kept := C.kept
    same := fun q hq ↦ (C.same q fun h ↦ hq (.inr (.inl h))).trans (L.frame q hq)
    buffer := fun q hq ↦ by
      have h0 : c.cap ≠ 0 := fun h ↦ by rw [h] at hq; exact Nat.not_lt_zero _ hq
      obtain ⟨-, -, -, -, o5⟩ := hc.output
      have b1 := hc.buffer q hq
      obtain ⟨i, hi, e⟩ := range_offset hq
      refine (C.same q (offS b1.1)).trans (L.same q (e ▸ (o5 h0).2.2.1 i hi) b1.2 (fun h ↦ hc.apart q (.inr (.inr (.inl hq))) (.inr (stat_img (written_stat h)))) (offS b1.1) fun h ↦ ?_)
      obtain ⟨j, hj, e'⟩ := range_offset h
      refine (hc.out q ?_).1 hq
      rw [e', at', ProverAsm.Runtime.add_ofNat_add]
      exact inRange_add (by omega)
    mapped := fun q h1 h2 ↦ X.kept q (L.mapped q h1 h2).1 }

end

/-- **The entry's code from `start`'s return with a program.** -/
theorem started_ok [Host] : StartedOk := by
  intro c k m1 st hAll hp hc hA hback hpost h0
  obtain ⟨σ, t, L⟩ := started_left hc hA hpost
  rw [show reg m1 .rdi = slotOf c from hA.slot] at h0
  obtain ⟨p, P⟩ := made_of L hA h0
  have hsp : rspOf st.data = c.base := hback.2.trans (by rw [show rspOf m1 = _ from hA.frame.rsp]; unfold Call.base entryFrame; bv_omega)
  refine (started_call L hc hp rfl (hback.1.trans hA.frame.ret) hsp h0 P.out).mono fun out ⟨hpc, X⟩ ↦ ⟨hpc, ?_⟩
  obtain ⟨t2, C⟩ := carried L hc X
  exact ⟨σ, _, t2, p, _, at_execute hAll L hc hA X C P h0⟩

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.started_ok
