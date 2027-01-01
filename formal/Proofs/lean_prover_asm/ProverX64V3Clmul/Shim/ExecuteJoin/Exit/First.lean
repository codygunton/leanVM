import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Data
import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Entry
import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Returned
import ProverX64V3Clmul.Shim.ProveExec.RunRepr
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Contract.Prove.DispatchShared
import ProverAsm.Contract.Prove.RunSizes
import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Tree
import ProverAsm.Heavy

/-!
# The first start of the entry's own code after `cpu::execute::execute` returned a run (x86-64)

- `ran_cells`: a run's memory has less than `2 ^ 33` cells, and a cell in no page has the word 0;
- `After.start`: the state after the call is a start (`Start`), with the witness's blocks, the run's and the program's;
- `After.wit`, `After.data`: after the copy of the run the witness is as at the call, and `Data` holds.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Layout (traceBlocks CellAt)
open ProverAsm.Model.End (HeapBlock EntryTypes fieldOf wBlocks WitnessShape ProgramRepr)
open ProverAsm.Model.End.Repr (callRepr)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.KeccakGkr (InBlocks)
open ProverX64V3Clmul.Shim.Drop (Blk wordOf_eq_of)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call Free AtExecute shared vocab Ran ResultIn)

/-! ## The run -/

/-- The executor's result, a run. -/
abbrev RunOf : Type := ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)

/-- **The cells of a run.** -/
theorem ran_cells {x : Input} {p : ProverAsm.Model.Shim.Program} {e : RunOf} (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x p) (h : Ran x p (.ok e)) :
    e.mem.len < 2 ^ 33 ∧ ∀ i, e.mem.pages ≤ i / ProverAsm.Model.Execute.page → (e.mem.cells i).word = 0 := by
  rcases h with ⟨m, y, es, hs, he⟩ | ⟨_, -, he⟩
  swap
  · cases he
  obtain rfl := Except.ok.inj he
  constructor
  · have h1 := (run_sizes hv hsp hs #[] #[]).1
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h1))
  · intro i hi
    have hG := ProverAsm.Model.Segments.Stale.reaches_good (ProverAsm.Model.Segments.walk_reaches hs.walk) (ProverAsm.Model.Segments.Stale.start_good (prog_size hv hsp).2.2 hs.frame hs.start).1
    have hi' : y.1.pages ≤ i / ProverAsm.Model.Execute.page := hi
    have hc : y.1.used ≤ i := by
      have h1 := hG.cover
      have h2 := (Nat.le_div_iff_mul_le (by decide)).1 hi'
      omega
    show (y.1.cells i).word = 0
    rw [hG.ok.1 i hc]
    rfl

section
variable [Host] {c : Call} {k : Nat} {σ σ' : RtState} {M H' : BitVec 64 → Prop} {t : Option GPowHdr} {p : ProverAsm.Model.Shim.Program} {bl ebl : List HeapBlock} {m2 d : MachineData} {e : RunOf}

/-- The witness's blocks at the call. -/
abbrev witBl (c : Call) (m2 : MachineData) : List HeapBlock := wBlocks m2.dmem (reg m2 .rdx).toNat (reg m2 .rcx).toNat (fieldOf m2.dmem (c.base + 32#64) 0)

/-- What a call that hands blocks out says of them. -/
abbrev Handed (c : Call) (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (m2 : MachineData) (σ' : RtState) (H' : BitVec 64 → Prop) (ebl : List HeapBlock) : Prop :=
  HandedOut σ m2 ((vocab c σ m2).frees σ m2.dmem (shared c M t)) σ' H' ebl

/-- **A block that was made before the call** and is still there after it. -/
theorem After.old (B : After c k σ M t p bl m2 σ' H' d) {b : HeapBlock} (hb : b ∈ bl ++ witBl c m2) : b ∈ σ.live ∧ b ∈ σ'.live ∧ (b ∈ c.σ.live → Meets (fun p ↦ c.M p ∨ TableMem c.t p) b) ∧ ¬ Meets H' b ∧ (∀ q, InRange b.1 b.2 q → Free c q) ∧ ∀ q, InRange b.1 b.2 q → d.dmem.get? q = m2.dmem.get? q := by
  obtain ⟨h1, h2, h3⟩ := B.at_.blocks.2 b hb
  obtain ⟨h4, h5⟩ := B.block h1 h3
  exact ⟨h1, h4, fun h ↦ absurd h h2, B.clean h1 h3, (B.at_.kept.fresh b h1).resolve_left h2, h5⟩

/-- **A block that the call handed out.** -/
theorem After.new (B : After c k σ M t p bl m2 σ' H' d) (hO : Handed c σ M t m2 σ' H' ebl) {b : HeapBlock} (hb : b ∈ ebl) : b ∈ σ'.live ∧ (b ∈ c.σ.live → Meets (fun p ↦ c.M p ∨ TableMem c.t p) b) ∧ ¬ Meets H' b ∧ (∀ q, InRange b.1 b.2 q → Free c q) ∧ b ∉ bl ++ witBl c m2 := by
  obtain ⟨h0, h1, h2, h3⟩ := hO.2 b hb
  have hf : ∀ q, InRange b.1 b.2 q → Free c q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hq
    exact source_free B.at_ (h3 i hi)
  have hin : InRange b.1 b.2 b.1 := by unfold InRange; simpa using h0
  have h3' : Source σ m2 ((vocab c σ m2).frees σ m2.dmem (shared c M t)) b.1 := by simpa using h3 0 h0
  -- no block that was live at the call and has no shared byte
  have hn : ∀ σ₀ : RtState, ∀ d₀ : DataMem, LiveApart σ₀ d₀ → b ∈ σ₀.live → (d₀.get? b.1).isSome ∧ ¬ σ₀.own b.1 := fun σ₀ d₀ hl hb ↦ live_byte hl hb hin
  have hL : LiveApart σ m2.dmem := B.at_.kept.run.2.1
  have old : b ∈ σ.live → Meets (shared c M t) b := fun hb ↦ by
    obtain ⟨g1, g2⟩ := hn σ m2.dmem hL hb
    rcases h3' with h | h | ⟨b', hb', h⟩
    · exact absurd h g2
    · exact (isNone_not_some h g1).elim
    · exact ProverAsm.Runtime.liveApart_eq hL hb'.1 hb h hin ▸ hb'.2
  refine ⟨h1, fun hc ↦ ?_, h2, hf, fun hb ↦ ?_⟩
  · by_contra hm
    obtain ⟨g1, g2⟩ := B.at_.kept.blocks b hc hm
    obtain ⟨p, hp, hx⟩ := old g1
    rcases hp with (hp | hp) | hp
    · exact g2 p hx (.inl (.inl (.inl hp)))
    · exact g2 p hx (.inr (stat_img hp))
    · exact g2 p hx (.inl (.inl (.inr hp)))
  · obtain ⟨g1, g2, g3⟩ := B.at_.blocks.2 b hb
    exact g3 (old g1)

/-- **The image's bytes that the callees read**, after the call. -/
theorem After.const (B : After c k σ M t p bl m2 σ' H' d) {all : List Blk} (hall : ∀ b ∈ all, b ∈ σ'.live) {b : Blk} (hb : b ∈ proveImageAll.fixed) : Const c σ' d all b := by
  have key : ∀ q, InRange b.1 b.2 q → (d.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ Obj c q ∧ ¬ InBlocks all q := fun q hq ↦ by
    have hf : InRegions proveImageAll.fixed q := ⟨b, hb, hq⟩
    obtain ⟨h1, -, h3, h4⟩ := B.fixed (.inl hf)
    have hn := fun h ↦ (B.back (q := q) h).elim h4 h3
    refine ⟨h1, fun h ↦ hn (.inl h), fun h ↦ ?_, fun ⟨b', hb', h⟩ ↦ hn (.inr (.inr ⟨b', hall b' hb', h⟩))⟩
    exact ((B.legal.image.held.held b (List.mem_append_left _ hb)).2 q hq).2.2 (obj_call h)
  exact ⟨fun i hi ↦ (key _ (inRange_offset hi)).1, fun q hq ↦ (key q hq).2.1, fun q hq ↦ (key q hq).2.2.1, fun q hq ↦ (key q hq).2.2.2⟩

/-- **The constants** after the call. -/
theorem After.consts (B : After c k σ M t p bl m2 σ' H' d) {all : List Blk} (hall : ∀ b ∈ all, b ∈ σ'.live) : Consts c σ' d all := by
  have I := B.at_.memory.image
  have F : FileAt proveImageAll d.dmem := I.file.of_same fun r' hr q hq ↦ (B.fixed (.inl ⟨r', hr, hq⟩)).2.1
  have hj : (hintsJtLabel, hintsJtTargets) ∈ proveImageAll.jumps := by decide +kernel
  have hz : (ProverX64V3Clmul.Execute.Word.unwrittenConst, List.replicate 32 (0 : UInt8)) ∈ proveImageAll.tables := by decide +kernel
  have j1 := jump_fixed hj
  have z1 := table_fixed hz
  have J : RelJtAt d.dmem hintsJtLabel hintsJtTargets := F.relJt I.link hj
  have Z := B.const hall z1
  have sub : ∀ q, InRange (addrOf ProverX64V3Clmul.Execute.Word.unwrittenConst) 24 q → InRange (addrOf ProverX64V3Clmul.Execute.Word.unwrittenConst) 32 q := fun q h ↦ Nat.lt_of_lt_of_le h (by decide)
  exact {
    jt := ⟨J.1, J.2.1, J.2.2⟩
    jtOff := B.const hall j1
    jtGot := I.link.got _ (List.mem_append_left _ j1)
    zero := fun i hi ↦ by
      have hi' : i < 24 := by simpa using hi
      have h := (F.table _ hz).1 i (by simpa using (by omega : i < 32))
      refine h.trans (congrArg some ?_)
      simp only [List.getElem_replicate]
    zeroWrap := by
      have h := I.link.noWrap _ (List.mem_append_left _ z1)
      unfold NoWrap at h ⊢
      exact Nat.le_trans (Nat.add_le_add_left (show 24 ≤ 32 by decide) _) h
    zeroOff := ⟨fun i hi ↦ Z.mapped i (Nat.lt_of_lt_of_le hi (show 24 ≤ 32 by decide)), fun q hq ↦ Z.own q (sub q hq), fun q hq ↦ Z.obj q (sub q hq), fun q hq ↦ Z.blk q (sub q hq)⟩ }

/-- **The state after the call is a start.** -/
theorem After.start (B : After c k σ M t p bl m2 σ' H' d) (hO : Handed c σ M t m2 σ' H' ebl) (hr : rspOf d = c.base) : Start c σ' d (witBl c m2 ++ (ebl ++ bl)) (Xc c) := by
  have hc := B.legal
  have A := B.at_
  have hN := A.blocks.1
  have all : ∀ b ∈ witBl c m2 ++ (ebl ++ bl), b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q → Free c q := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨-, h1, -, -, h2, -⟩ := B.old (List.mem_append_right _ hb)
      exact ⟨h1, h2⟩
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨h1, -, -, h2, -⟩ := B.new hO hb
        exact ⟨h1, h2⟩
      · obtain ⟨-, h1, -, -, h2, -⟩ := B.old (List.mem_append_left _ hb)
        exact ⟨h1, h2⟩
  refine ⟨hc, ⟨hr, B.step.df, B.rt, fun q hq ↦ ?_⟩, ?_, fun b hb ↦ (all b hb).1, fun b hb q hq ho ↦ free_steady ((all b hb).2 q hq) (obj_steady hc ho), fun q hq ↦ .inl (xc_obj hc q hq)⟩
  · obtain ⟨h1, h2, -⟩ := B.steady (obj_steady hc hq)
    exact ⟨h1, h2⟩
  · obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hN
    refine List.nodup_append.mpr ⟨n2, List.nodup_append.mpr ⟨hO.1, n1, ?_⟩, ?_⟩
    · rintro a ha b hb rfl
      exact (B.new hO ha).2.2.2.2 (List.mem_append_left _ hb)
    · rintro a ha b hb rfl
      rcases List.mem_append.mp hb with hb | hb
      · exact (B.new hO hb).2.2.2.2 (List.mem_append_right _ ha)
      · exact n3 a hb a ha rfl

/-- **The blocks that the entry's own code gives back** are as `returned` asks. -/
theorem After.gone (B : After c k σ M t p bl m2 σ' H' d) (hO : Handed c σ M t m2 σ' H' ebl) : ∀ b ∈ witBl c m2 ++ (ebl ++ bl), b ∈ σ'.live ∧ (b ∈ c.σ.live → Meets (fun p ↦ c.M p ∨ TableMem c.t p) b) ∧ ¬ Meets H' b ∧ ∀ q, InRange b.1 b.2 q → Free c q := fun b hb ↦ by
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨-, h1, h2, h3, h4, -⟩ := B.old (List.mem_append_right _ hb)
    exact ⟨h1, h2, h3, h4⟩
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨h1, h2, h3, h4, -⟩ := B.new hO hb
      exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨-, h1, h2, h3, h4, -⟩ := B.old (List.mem_append_left _ hb)
      exact ⟨h1, h2, h3, h4⟩

/-- **A byte of the frame after the call**, off the result's slot. -/
theorem After.frm (B : After c k σ M t p bl m2 σ' H' d) {o : Nat} (ho : o < 64 ∨ 360 ≤ o) (h : o < 976) : d.dmem.get? (c.base + BitVec.ofNat 64 o) = m2.dmem.get? (c.base + BitVec.ofNat 64 o) := by
  have hc := B.legal
  have h0 := rsp_facts hc
  have hb := base_toNat hc
  have hr : (rspOf m2).toNat = (rspOf c.m).toNat - 976 := by rw [B.at_.frame.rsp]; exact KeccakGkr.toNat_sub_of_le (S := 976) (by omega)
  have hS : c.S = c.n - 976 := rfl
  refine (B.steady (obj_steady hc (.inl (frm_obj hc h)))).2.2 (fun hq ↦ ?_) fun hq ↦ ?_
  · rw [KeccakGkr.scratch_iff (by omega), frm_toNat hc (by omega) (.inl h)] at hq
    omega
  · rw [B.at_.result, KeccakGkr.inRange_num (frm_toNat hc (o := 64) (by omega) (.inl (by omega))) (by omega), frm_toNat hc (by omega) (.inl h)] at hq
    omega

/-- **The output's bytes after the call** are as at the call. -/
theorem After.io (B : After c k σ M t p bl m2 σ' H' d) {q : BitVec 64} (hq : Io c q) : d.dmem.get? q = m2.dmem.get? q := by
  have hc := B.legal
  have h0 := rsp_facts hc
  have hr : (rspOf m2).toNat = (rspOf c.m).toNat - 976 := by rw [B.at_.frame.rsp]; exact KeccakGkr.toNat_sub_of_le (S := 976) (by omega)
  have hS : c.S = c.n - 976 := rfl
  have hs := io_stk hc hq
  rw [stk_iff hc] at hs
  refine (B.steady (obj_steady hc (.inr hq))).2.2 (fun h ↦ ?_) fun h ↦ ?_
  · rw [KeccakGkr.scratch_iff (by omega)] at h
    omega
  · rw [B.at_.result, KeccakGkr.inRange_num (frm_toNat hc (o := 64) (by omega) (.inl (by omega))) (by omega)] at h
    omega

/-- **The output's buffer and capacity** are as at the entry. -/
theorem After.head (B : After c k σ M t p bl m2 σ' H' d) {i : Nat} (hi : i < 16) : d.dmem.get? (reg c.m .rsi + BitVec.ofNat 64 i) = c.m.dmem.get? (reg c.m .rsi + BitVec.ofNat 64 i) := by
  have hc := B.legal
  have hq : InRange (reg c.m .rsi) 32 (reg c.m .rsi + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add (by omega)
  have hw := hc.outWrap
  unfold NoWrap at hw
  refine (B.io (.inl hq)).trans (B.at_.same _ ?_)
  have hs := obj_steady hc (.inr (.inl hq))
  rintro (h | h | h | h | h)
  · rcases h with h | h
    · rw [show ProverAsm.Statement.at' (reg c.m .rsi) 16 = reg c.m .rsi + BitVec.ofNat 64 16 from rfl, KeccakGkr.inRange_num (KeccakGkr.toNat_add_of_lt (by omega)) (by omega), KeccakGkr.toNat_add_of_lt (by omega)] at h
      omega
    · exact (hc.out _ hq).1 h
  · exact (hc.out _ hq).2.1 (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  · exact hs.2.1 h
  · rcases h with (h | h | h) | h
    · refine hs.2.2 (.inl (img_shared hc ?_))
      obtain ⟨r, hr, hx⟩ := h
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨l, proveImageAll_return.statics l hl, rfl⟩), hx⟩
    · refine hs.2.2 (.inl (img_shared hc ?_))
      obtain ⟨r, hr, hx⟩ := h
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨l, proveImageAll_return.locals l hl, rfl⟩), hx⟩
    · exact hs.2.2 (.inl (poolSt_shared (entry_vocab hc) hc.pool h))
    · exact hs.2.2 h
  · exact isNone_not_some h hs.1

/-! ## After the copy -/

variable {σ'' : RtState} {m : MachineData}

/-- **The witness in a later memory**, where its words are in the frame and its blocks are as at the call. -/
theorem After.witOf (B : After c k σ M t p bl m2 σ' H' d) {L : Loop} {D : DataMem} (hl : wordOf D (c.base + BitVec.ofNat 64 L.oLen) 8 = (reg m2 .rcx).toNat) (hp : wordOf D (c.base + BitVec.ofNat 64 L.oPtr) 8 = (reg m2 .rdx).toNat)
    (hs : wordOf D (c.base + BitVec.ofNat 64 32) 8 = wordOf m2.dmem (c.base + BitVec.ofNat 64 32) 8) (blk : ∀ b ∈ witBl c m2, ∀ q, InRange b.1 b.2 q → D.get? q = m2.dmem.get? q) :
    Wit L c D (reg m2 .rdx) (reg m2 .rcx).toNat (fieldOf m2.dmem (c.base + 32#64) 0) ∧ wBlocks D (reg m2 .rdx).toNat (reg m2 .rcx).toNat (fieldOf m2.dmem (c.base + 32#64) 0) = witBl c m2 := by
  obtain ⟨-, -, w3, -, w5⟩ := B.at_.witness
  obtain ⟨h1, h2⟩ := wBlocks_congr (d' := D) w3 w5 fun b hb i hi ↦ blk b hb _ (ProverAsm.Runtime.inRange_add hi)
  refine ⟨⟨hl, hp, ?_, w3, fun i hi ↦ ?_⟩, h1⟩
  · refine hs.trans ?_
    show _ = wordOf m2.dmem (c.base + 32#64 + BitVec.ofNat 64 (8 * 0)) 8
    rw [show c.base + 32#64 + BitVec.ofNat 64 (8 * 0) = c.base + BitVec.ofNat 64 32 from BitVec.add_zero _]
  · have h3 := h2 i hi
    have h4 := w5 i hi
    rw [show BitVec.ofNat 64 (reg m2 .rdx).toNat = reg m2 .rdx by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at h3 h4
    rw [h3 5 (by omega), h3 3 (by omega)]
    exact h4

/-- **The program in a later memory**, where the frame's top and the program's blocks are as at the call. -/
theorem After.programOf (B : After c k σ M t p bl m2 σ' H' d) {D : DataMem} (frm : ∀ o, 656 ≤ o → o < 976 → D.get? (c.base + BitVec.ofNat 64 o) = m2.dmem.get? (c.base + BitVec.ofNat 64 o))
    (blk : ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → D.get? q = m2.dmem.get? q) : callRepr.programAt D (c.base + BitVec.ofNat 64 704) p bl := by
  have h := B.at_.args.2.2.1
  rw [B.at_.program] at h
  refine ProgramRepr.programAt_copy h (fun i hi ↦ ?_) fun b hb i hi ↦ blk b hb _ (ProverAsm.Runtime.inRange_add hi)
  rw [add_ofNat_add]
  exact frm (704 + i) (by omega) (by omega)

/-- **The witness after the copy** is as at the call. -/
theorem After.wit (B : After c k σ M t p bl m2 σ' H' d) {L : List Blk} (S : Start c σ' d (witBl c m2 ++ L) (Xc c)) (N : Now c σ' d (witBl c m2 ++ L) (Xc c) [] σ'' m) :
    Wit .run c m.dmem (reg m2 .rdx) (reg m2 .rcx).toNat (fieldOf m2.dmem (c.base + 32#64) 0) ∧ wBlocks m.dmem (reg m2 .rdx).toNat (reg m2 .rcx).toNat (fieldOf m2.dmem (c.base + 32#64) 0) = witBl c m2 := by
  have hc := B.legal
  have fw : ∀ o, o + 8 ≤ 16 ∨ 24 ≤ o ∧ o + 8 ≤ 64 → wordOf m.dmem (c.base + BitVec.ofNat 64 o) 8 = wordOf m2.dmem (c.base + BitVec.ofNat 64 o) 8 := fun o ho ↦ wordOf_eq_of fun i hi ↦ by
    rw [add_ofNat_add]
    exact (N.frm S (by omega) fun h ↦ by rw [xc_iff hc (by omega)] at h; omega).trans (B.frm (.inl (by omega)) (by omega))
  exact B.witOf (L := .run) ((fw 8 (by omega)).trans B.at_.copies.1.2) ((fw 24 (by omega)).trans B.at_.copies.2.2) (fw 32 (by omega)) fun b hb q hq ↦
    (N.blk S (List.mem_append_left _ hb) List.not_mem_nil hq).trans ((B.old (List.mem_append_right _ hb)).2.2.2.2.2 _ hq)

omit [Host] in
/-- The offset of a word of the run's copy. -/
theorem copy_off (c : Call) (o : Nat) : off (c.base + BitVec.ofNat 64 360) o = c.base + BitVec.ofNat 64 (360 + o) := add_ofNat_add _ _ _

/-- **The caller's registers in the frame**, where the frame's top is as at the call. -/
theorem After.saved (B : After c k σ M t p bl m2 σ' H' d) (frm : ∀ o, 656 ≤ o → o < 976 → m.dmem.get? (c.base + BitVec.ofNat 64 o) = m2.dmem.get? (c.base + BitVec.ofNat 64 o)) : ∀ s ∈ popped, wordOf m.dmem (c.base + BitVec.ofNat 64 s.2) 8 = (reg c.m s.1).toNat := fun s hs ↦ by
  have key : ∀ (r : Reg64) (o v : Nat), (r, v) ∈ ExecuteJoin.savedSlots → o + v = 968 → 656 ≤ o → 8 ≤ v → wordOf m.dmem (c.base + BitVec.ofNat 64 o) 8 = (reg c.m r).toNat := fun r o v hm hv ho h8 ↦ by
    have ea : rspOf c.m - BitVec.ofNat 64 v = c.base + BitVec.ofNat 64 o := by
      unfold Call.base
      have : v = 968 - o := by omega
      subst this
      have : BitVec.ofNat 64 (968 - o) + BitVec.ofNat 64 o = 968#64 := by rw [← BitVec.ofNat_add]; congr 1; omega
      rw [← this, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    have h := (B.at_.frame.saved _ hm).2
    dsimp only at h
    rw [ea] at h
    refine Eq.trans (wordOf_eq_of fun i hi ↦ ?_) h
    rw [add_ofNat_add]
    exact frm (o + i) (by omega) (by omega)
  simp only [popped, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact key .rbx 920 48 (by simp [ExecuteJoin.savedSlots]) (by decide) (by decide) (by decide)
  · exact key .r12 928 40 (by simp [ExecuteJoin.savedSlots]) (by decide) (by decide) (by decide)
  · exact key .r13 936 32 (by simp [ExecuteJoin.savedSlots]) (by decide) (by decide) (by decide)
  · exact key .r14 944 24 (by simp [ExecuteJoin.savedSlots]) (by decide) (by decide) (by decide)
  · exact key .r15 952 16 (by simp [ExecuteJoin.savedSlots]) (by decide) (by decide) (by decide)
  · exact key .rbp 960 8 (by simp [ExecuteJoin.savedSlots]) (by decide) (by decide) (by decide)

/-- **The return address in the frame**, where the frame's top is as at the call. -/
theorem After.back_word (B : After c k σ M t p bl m2 σ' H' d) (frm : ∀ o, 656 ≤ o → o < 976 → m.dmem.get? (c.base + BitVec.ofNat 64 o) = m2.dmem.get? (c.base + BitVec.ofNat 64 o)) : wordOf m.dmem (c.base + BitVec.ofNat 64 968) 8 = wordOf c.m.dmem (rspOf c.m) 8 := by
  have e0 : c.base + BitVec.ofNat 64 968 = rspOf c.m := BitVec.sub_add_cancel _ _
  have h1 : wordOf m.dmem (c.base + BitVec.ofNat 64 968) 8 = wordOf m2.dmem (c.base + BitVec.ofNat 64 968) 8 := wordOf_eq_of fun i hi ↦ by
    rw [add_ofNat_add]
    exact frm (968 + i) (by omega) (by omega)
  rw [h1, e0]
  refine wordOf_eq_of fun i hi ↦ ?_
  exact B.at_.frame.back _ (ProverAsm.Runtime.inRange_add hi)

omit [Host] in
/-- **The cells of a run in memory**, as the code writes them. -/
theorem run_cells {D : DataMem} {a : BitVec 64} {P : Nat} {g : RunPtrs} (R : RunAt D a (withPages e P) g) (hP : e.mem.pages ≤ P) (hz : ∀ i, e.mem.pages ≤ i / ProverAsm.Model.Execute.page → (e.mem.cells i).word = 0) :
    CellsIn D P g.pages e.mem.len (fun i t ↦ (limbWords (e.mem.word i)).getD t 0) := by
  have hcell : ∀ i, e.mem.word i = (e.mem.cells i).word := fun i ↦ by
    unfold ProverAsm.Model.Execute.Memory.word
    split_ifs with h
    · rfl
    · exact (hz i (Nat.le_of_not_lt h)).symm
  refine ⟨fun q hq ↦ (R.page q hq).2.1, fun i hi h t ht ↦ ?_, fun i hi h t ht ↦ ?_⟩
  · have h1 := ((R.page _ h).2.2.2 (i % 65536) (Nat.mod_lt _ (by decide))).1
    have e1 : 2 ^ 16 * (i / 65536) + i % 65536 = i := Nat.div_add_mod i 65536
    rw [e1] at h1
    obtain ⟨g1, g2, g3⟩ := ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.words_E h1
    have w := fun {a : BitVec 64} {n : Nat} (h : ProverAsm.Statement.Commit.UsizeAt D a n) ↦ (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2
    rw [hcell]
    match t, ht with
    | 0, _ => rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact w g1
    | 1, _ => exact w g2
    | 2, _ => exact w g3
  · have h0 : e.mem.word i = 0 := (hcell i).trans (hz i (Nat.le_trans hP (Nat.le_of_not_lt h)))
    rw [h0]
    match t, ht with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl

omit [Host] in
/-- The blocks of a run in memory, as the code frees them. -/
theorem run_blocks (D : DataMem) (a : BitVec 64) (P : Nat) (g : RunPtrs) : runBlocks D a (withPages e P) g = pageBl g.pages P ++ optBl 8 g.pagesCap g.pagesBuf ++ optBl 4 g.urCap g.urBuf ++ traceBlocks D (off a 56) := rfl

/-- **What the code reads of a run** at 360(%rsp), with the program, the output and the frame's top. -/
theorem run_data {P : Nat} {g : RunPtrs} {d L : List Blk} (R : RunAt m.dmem (c.base + BitVec.ofNat 64 360) (withPages e P) g) (hL : L = runBl c m.dmem bl g.pagesBuf g.urBuf P g.pagesCap g.urCap g.pages) (hP : e.mem.pages ≤ P)
    (hz : ∀ i, e.mem.pages ≤ i / ProverAsm.Model.Execute.page → (e.mem.cells i).word = 0) (hpr : callRepr.programAt m.dmem (c.base + BitVec.ofNat 64 704) p bl)
    (hot : wordOf m.dmem (reg c.m .rsi + BitVec.ofNat 64 0) 8 = c.buf.toNat ∧ wordOf m.dmem (reg c.m .rsi + BitVec.ofNat 64 8) 8 = c.cap) (hpops : ∀ s ∈ popped, wordOf m.dmem (c.base + BitVec.ofNat 64 s.2) 8 = (reg c.m s.1).toNat)
    (hret : wordOf m.dmem (c.base + BitVec.ofNat 64 968) 8 = wordOf c.m.dmem (rspOf c.m) 8) (Z : Consts c σ'' m (d ++ L)) :
    Data c σ'' m d L callRepr p bl g.pagesBuf g.urBuf P g.pagesCap g.urCap g.pages e.mem.len e.unconstrainedReads.length e.cycles (fun i t ↦ (limbWords (e.mem.word i)).getD t 0) (fun x ↦ e.unconstrainedReads.getD x 0) := by
  have w : ∀ {a : BitVec 64} {n : Nat}, ProverAsm.Statement.Commit.UsizeAt m.dmem a n → wordOf m.dmem a 8 = n := fun h ↦ (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2
  have cw : ∀ (o : Nat) {n : Nat}, ProverAsm.Statement.Commit.UsizeAt m.dmem (off (c.base + BitVec.ofNat 64 360) o) n → wordOf m.dmem (c.base + BitVec.ofNat 64 (360 + o)) 8 = n := fun o _ h ↦ by
    rw [copy_off] at h
    exact w h
  have htr : ProverX64V3Clmul.Shim.Drop.Trace.CapOk m.dmem (c.base + BitVec.ofNat 64 416) := by
    have h := ProverX64V3Clmul.Shim.ProveExec.capOk_of_body R.trace
    rwa [copy_off] at h
  have hrd : ∀ x < e.unconstrainedReads.length, wordOf m.dmem (g.urBuf + BitVec.ofNat 64 (4 * x)) 4 = e.unconstrainedReads.getD x 0 := fun x hx ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]
    exact (R.reads x hx).2
  exact {
    objs := ⟨⟨cw 8 R.pagesBuf, cw 16 R.np, R.npLe, fun q hq ↦ w (R.page q hq).1⟩, w R.pagesCap, cw 32 R.urCap, cw 40 R.urBuf, htr, hpr⟩
    blocks := hL
    memLen := cw 24 R.memLen
    num := cw 48 R.urLen
    cycles := cw 280 R.cycles
    cells := run_cells R hP hz
    reads := hrd
    numLe := R.urLe
    buf := hot.1
    cap := hot.2
    pops := hpops
    ret := hret
    consts := Z }

/-- **The program in the frame after the copy.** -/
theorem After.program (B : After c k σ M t p bl m2 σ' H' d) {L : List Blk} (S : Start c σ' d (witBl c m2 ++ (L ++ bl)) (Xc c)) (N : Now c σ' d (witBl c m2 ++ (L ++ bl)) (Xc c) [] σ'' m)
    (frm : ∀ o, 656 ≤ o → o < 976 → m.dmem.get? (c.base + BitVec.ofNat 64 o) = m2.dmem.get? (c.base + BitVec.ofNat 64 o)) : callRepr.programAt m.dmem (c.base + BitVec.ofNat 64 704) p bl :=
  B.programOf frm fun _ hb _ hq ↦ (N.blk S (List.mem_append_right _ (List.mem_append_right _ hb)) List.not_mem_nil hq).trans ((B.old (List.mem_append_left _ hb)).2.2.2.2.2 _ hq)

/-- **The output's buffer and capacity after the copy.** -/
theorem After.outs (B : After c k σ M t p bl m2 σ' H' d) {L : List Blk} (S : Start c σ' d L (Xc c)) (N : Now c σ' d L (Xc c) [] σ'' m) :
    wordOf m.dmem (reg c.m .rsi + BitVec.ofNat 64 0) 8 = c.buf.toNat ∧ wordOf m.dmem (reg c.m .rsi + BitVec.ofNat 64 8) 8 = c.cap := by
  have hc := B.legal
  have out : ∀ (o v : Nat), o + 8 ≤ 16 → ProverAsm.Statement.NatAt (fun _ ↦ True) c.m.dmem (reg c.m .rsi + BitVec.ofNat 64 o) 8 v → wordOf m.dmem (reg c.m .rsi + BitVec.ofNat 64 o) 8 = v := fun o v ho h ↦ by
    refine Eq.trans (wordOf_eq_of fun i hi ↦ ?_) (ProverX64V3Clmul.KeccakGkr.Prove.wordAt_of_natAt h).2
    rw [add_ofNat_add]
    have hq : InRange (reg c.m .rsi) 32 (reg c.m .rsi + BitVec.ofNat 64 (o + i)) := ProverAsm.Runtime.inRange_add (by omega)
    exact (N.out S (.inl hq) fun h ↦ io_stk hc (.inl hq) (xc_obj hc _ h)).trans (B.head (by omega))
  have O := hc.output.2.2.1.2
  exact ⟨out 0 _ (by omega) (O 0 (by simp)), out 8 _ (by omega) (O 1 (by simp))⟩

/-- **What the code reads after the copy.** -/
theorem After.data (B : After c k σ M t p bl m2 σ' H' d) (S : Start c σ' d (witBl c m2 ++ (ebl ++ bl)) (Xc c)) (N : Now c σ' d (witBl c m2 ++ (ebl ++ bl)) (Xc c) [] σ'' m)
    (hcp : ∀ i < 296, m.dmem.get? (c.base + BitVec.ofNat 64 360 + BitVec.ofNat 64 i) = d.dmem.get? (c.base + BitVec.ofNat 64 64 + BitVec.ofNat 64 i))
    {P : Nat} {g : RunPtrs} (hR : RunAt d.dmem (c.base + BitVec.ofNat 64 64) (withPages e P) g) (hE : ebl = runBlocks d.dmem (c.base + BitVec.ofNat 64 64) (withPages e P) g) (hP : e.mem.pages ≤ P)
    (hz : ∀ i, e.mem.pages ≤ i / ProverAsm.Model.Execute.page → (e.mem.cells i).word = 0) :
    Data c σ'' m (witBl c m2) (ebl ++ bl) callRepr p bl g.pagesBuf g.urBuf P g.pagesCap g.urCap g.pages e.mem.len e.unconstrainedReads.length e.cycles (fun i t ↦ (limbWords (e.mem.word i)).getD t 0) (fun x ↦ e.unconstrainedReads.getD x 0) := by
  have hc := B.legal
  obtain ⟨R, hE'⟩ := hR.move (d' := m.dmem) (a' := c.base + BitVec.ofNat 64 360) hcp fun b hb i hi ↦
    N.blk S (List.mem_append_right _ (List.mem_append_left _ (hE ▸ hb))) List.not_mem_nil (ProverAsm.Runtime.inRange_add hi)
  have frm : ∀ o, 656 ≤ o → o < 976 → m.dmem.get? (c.base + BitVec.ofNat 64 o) = m2.dmem.get? (c.base + BitVec.ofNat 64 o) := fun o h1 h2 ↦
    (N.frm S h2 fun h ↦ by rw [xc_iff hc h2] at h; omega).trans (B.frm (.inr (by omega)) h2)
  have hpr := B.program S N frm
  have hot := B.outs S N
  exact run_data R (by rw [hE, ← hE', run_blocks, copy_off, runBl]) hP hz hpr hot (B.saved frm) (B.back_word frm) ((B.consts S.live).step (d := []) S N)

end

end ProverX64V3Clmul.Shim.ExecuteExit
