module

public import ProverAsm.Layout.X64.Build.S4.Bytes

/-!
# The tables' fills (S4): the precondition of a fill

- `FillRegs`: the registers, the `FillCtx`'s words and `IN_TASK` at the call of table `t`'s fill.
- `lanes_ks`: the `KECCAK` input lanes in memory.
- `ctx_det`: the `FillCtx` and the windows' slices, read from `fa4`'s bytes.
- `fill_entry`: **the fill's precondition** (`TableFill.Entry`).
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions dispatchVtables)
open ProverAsm.Statement.Build.X64
open LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Model.Witness.Columns
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp
    ProverAsm.Layout.X64.Build.Back

set_option Elab.async false

@[expose] public section

/-- **At the call of table `t`'s fill**: its four arguments, the `FillCtx`'s words, `IN_TASK` clear. -/
structure FillRegs [Kraken.Labels] (tb : BitVec 64) (a : BuildArgs) (m0 : MachineData) (W : Array Win) (t : Nat)
    (g : Nat → BitVec 64) (d : MachineData) :
    Prop where
  rsp : rspOf d = Fragment.fragBase m0
  rdi : ∀ x ∈ selfTables t, reg d .rdi = addrOf x.1
  rsi : reg d .rsi = ctxP m0
  rdx : reg d .rdx = off (g 173) (16 * columnBases.getD t 0)
  rcx : reg d .rcx = g 222
  words : CtxWords d.dmem (ctxP m0) (kindOf t) (fa4 a W t m0 g d.dmem) (g 224) (off (proveBuildLoc.exec m0) 56)
      (proveBuildLoc.exec m0) (g 22) (g 221)
    (g 204)
  task : WordAt d.dmem (tb + addrOf inTaskDtpoffLabel) 1 0

/-- The call of table `t`'s fill. -/
abbrev callOf (cold : Option Nat) (rt : Runtime) (Sf : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches)
    [Kraken.Labels] (a : BuildArgs)
    (m0 : MachineData) (W : Array Win) (t : Nat) (l : Nat → BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) :
    TableFill.Call :=
  ⟨rt, Sf, σ, T, pool, wp, cell, tb, { sc with lines := l }, kindOf t, fa4 a W t m0 g d.dmem, d, cold⟩

end

public section

/-- Two ranges that share no byte are apart. -/
theorem apart_bytes {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h : ∀ q, InRange a n q → ¬ InRange b k q) : Apart a n b k := by
  unfold Apart
  by_contra hc
  have ha' : a.toNat + n ≤ 2 ^ 64 := ha
  have hb' : b.toNat + k ≤ 2 ^ 64 := hb
  rcases Nat.le_total a.toNat b.toNat with hle | hle
  · exact h b ((Sym.inRange_iff ha').2 ⟨hle, by omega⟩) ((Sym.inRange_iff hb').2 ⟨Nat.le_refl _, by omega⟩)
  · exact h a ((Sym.inRange_iff ha').2 ⟨Nat.le_refl _, by omega⟩) ((Sym.inRange_iff hb').2 ⟨hle, by omega⟩)

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sf : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option
    Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd t : Nat}
  {m0 d : MachineData} {l : Nat → BitVec 64 × Nat} {wins : Array Win} {bP : Bufs} {ba : BufAddrs}
      {fr : List (BitVec 64 × Nat)}
  {g : Nat → BitVec 64} {q : BitVec 64}

/-! ## The read-only data -/

/-- The read-only data is data memory at the start. -/
theorem back_mapped (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)
    (hq : InRange r.1 r.2 q) :
    (m0.dmem.get? q).isSome := by
  refine BarFix.mapped (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r ?_).1 hq
  simp only [buildRod, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

/-- **A word of the read-only data** is as at the start. -/
theorem back_word (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
    {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) {o n v : Nat}
    (ho : o + n ≤ r.2)
    (hw : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt d.dmem (r.1 + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      rw [add_ofNat_add]
      exact inR _ (by omega)
    exact (P.back h hS8 hr hin (back_mapped h hr hin)).1

omit [Host] in
/-- The fills' vtables are among the build's. -/
theorem fillVt_mem [Kraken.Labels] {v : Label × Label} (hv : v ∈ tableFillVtables) : (addrOf v.1, vtableCall + 8) ∈
    vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod := by
  have h1 : (v.1, vtableCall + 8) ∈ dispatchVtables (buildJobVtables ++ tableFillVtables) :=
    List.mem_map.2 ⟨v, List.mem_append_right _ hv, rfl⟩
  have h2 : (v.1, vtableCall + 8) ∈ buildVtables := List.mem_append_left _ (List.mem_append_left _ h1)
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, h2, rfl⟩))

omit [Host] in
theorem gInit_mem [Kraken.Labels] : (addrOf gPowInitVtableLabel, 40) ∈
    vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2))
    (List.mem_append_right _ (List.mem_singleton_self (gPowInitVtableLabel, 40)))))

omit [Host] in
theorem tls_mem [Kraken.Labels] : (addrOf inTaskTlsIndexLabel, 16) ∈
    vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16))
      (List.mem_singleton_self _)))

omit [Host] in
/-- The fills' tables are the build's. -/
theorem fillT_mem {x : Label × List UInt8} (hx : x ∈ tableFillTables ++ unwrittenCellTables ++
    ProverAsm.Statement.Keccak.keccakFTables) :
    x ∈ buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++
        keccakPaddingTables ++
      ProverAsm.Statement.Keccak.keccakFTables := by
  unfold buildTables
  simp only [List.mem_append] at hx ⊢
  tauto

omit [Host] in
/-- **The fills' read-only data** is the build's. -/
theorem rodata_mem [Kraken.Labels] {r : BitVec 64 × Nat} (hr : r ∈ fillRodata) :
    r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod := by
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact List.mem_append_right _ (rod_table (fillT_mem hx))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
    · exact gInit_mem

/-! ## The context -/

/-- A block of the witness does not wrap around. -/
theorem SG.nw (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d) {x : BitVec 64 × Nat}
    (hx : x ∈ blocksE g ba bP) (h0 : 0 < x.2) :
    Mapped d.dmem x.1 x.2 ∧ x.1.toNat + x.2 ≤ 2 ^ 64 :=
  have hf := H.bufs.fresh x (by rw [blocks_fills]; exact hx) h0
  ⟨hf.2.2.1, hf.2.2.2.1⟩

/-- **The `KECCAK` input lanes** are in `q_keccak`'s window. -/
theorem lanes_ks (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d) :
    KsAt d.dmem (g 204) (keccakInputsOf a.blocks (stepsOf a)).toList := by
  obtain ⟨b0, h1, -⟩ := H.link.ex
  have hw5 := (split_win h1 5).1
  obtain ⟨hle, hv⟩ := H.link.lanes a.fill t
  have hsz : (keccakInputsOf a.blocks (stepsOf a)).size = qkeccakSlots * stepsOf a := Array.size_ofFn
  have hpos : 0 < qkeccakSlots * stepsOf a := Nat.mul_pos (by decide) (steps_pos a)
  have hb := (H.nw (blocks_mem (at_block ba bP (buf := (wins.getD 5 Win.empty).buf) (by omega))) (by
      show 0 < 8 * _; omega)).2
  have hb : (ba.at (wins.getD 5 Win.empty).buf).toNat + 8 * bP.len (wins.getD 5 Win.empty).buf ≤ 2 ^ 64 := hb
  have e : g 204 = ba.at (wins.getD 5 Win.empty).buf + BitVec.ofNat 64 (8 * (wins.getD 5 Win.empty).off) := by
    rw [H.states, hw5, ← H.bufs.q]
    rfl
  refine ksAt_of_slots ?_ fun k hk ↦ ?_
  · unfold NoWrap
    rw [e, toNat_add_ofNat _ _ (by omega), Array.length_toList]
    omega
  · have hk' : k < (keccakInputsOf a.blocks (stepsOf a)).size := by simpa using hk
    have := bufsAt_iff.1 H.bufs.bufs _ _ _ (hv k hk')
    rw [off, e, add_ofNat_add, ← Nat.mul_add, Array.getElem_toList]
    exact this

/-- **The `FillCtx` and the slices** are read from `fa4`'s bytes. -/
theorem ctx_det (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (ht : t < 6)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) wins bP l ba σ g d) (R : RowS σ0 T sc m0 t
    (freed1 a) l
    ba
    bP σ g d)
    (C : FillRegs tb a m0 (winsB a wins) t g d) {d' : DataMem} (hag : ∀ p, (fa4 a (winsB a wins) t m0 g d.dmem).reads p
    → d'.get? p = d.dmem.get? p) :
    FillCtxAt32 d' (ctxP m0) (kindOf t) (fa4 a (winsB a wins) t m0 g d.dmem) ∧
      WindowsAt d' (off (g 173) (16 * columnBases.getD t 0)) (fa4 a (winsB a wins) t m0 g d.dmem).windows := by
  have hB := H.base
  refine fa4_det C.words ⟨R.row, R.ptr⟩ h.args.1.2.2.2.2.2.1 h.args.1.1 (fun i hi ↦ ?_) (fun q hq ↦ ?_)
      (gpow_ks h hB.toBaseE ?_) (lanes_ks H)
    (windowsAt4 H.bufs.wins (H.nw (x := (g 173, 16 * nCols)) (by simp [blocksE]) (by show 0 < 16 * nCols; decide)).1 ht)
    hag
  · obtain ⟨pb, ⟨cap, -, h8, -⟩, hop⟩ := h.args.2.1
    have e : g 221 = pb := by
      rw [R.prog, progB, wordOf_usizeAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [e]
    exact hop i hi
  · rw [R.prog] at hq
    exact (arg_src h hS8 H.past hq).1.same
  · by_cases h0 : 0 < 8 * (g 26).toNat
    · exact (H.nw (x := gbOf g) (by simp [blocksE]) h0).2
    · have := (g 22).isLt
      unfold NoWrap
      omega

omit [Host] in
/-- A word holds one address. -/
theorem usize_inj {m : DataMem} {x y z : BitVec 64} (h1 : UsizeAt m x y.toNat) (h2 : UsizeAt m x z.toNat) : y = z :=
  BitVec.eq_of_toNat_eq ((wordOf_usizeAt h1).symm.trans (wordOf_usizeAt h2))

omit [Host] in
/-- The tables with a receiver. -/
theorem arith_of {x : Bool} (ht : t < 6) (hk : kindOf t = .arith x) : ∃ y, y ∈ selfTables t ∧ y.2 = [boolByte x] := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [kindOf, ProverAsm.Model.Witness.Tables.tables] at hk
  · obtain rfl : x = true := by simpa using hk.symm
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · obtain rfl : x = false := by simpa using hk.symm
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  all_goals simp at hk

omit [Host] in
theorem keccak_of (ht : t < 6) (hk : kindOf t = .keccak) : t = opKeccak := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | simp [kindOf, ProverAsm.Model.Witness.Tables.tables] at hk

/-! ## The windows -/

/-- **The bytes that a fill writes** are in ranges that do not wrap around and are pairwise apart. -/
theorem ws_layout (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (_ : t < 6)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d) :
    (∀ r ∈ (fa4 a (winsB a wins) t m0 g d.dmem).regions ++ [(off (ctxP m0) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)],
    0 < r.2 → NoWrap r.1 r.2) ∧
      (((fa4 a (winsB a wins) t m0 g d.dmem).regions ++ [(off (ctxP m0) 96, 8),
          (tb + addrOf inTaskDtpoffLabel, 1)]).filter fun r : BitVec 64 × Nat ↦ decide (0 < r.2)).Pairwise
        fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have h8 := h.frame.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have ec : ctxP m0 = rspOf m0 + BitVec.ofNat 64 1344 := Fragment.fragBase_add m0 (by omega)
  have fnw : NoWrap (off (ctxP m0) 96) 8 := by
    unfold NoWrap
    rw [off, ec, add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  have inw : NoWrap (tb + addrOf inTaskDtpoffLabel) 1 :=
      (h.read (List.mem_append_right _ (List.mem_singleton_self _))).1.1
  -- a window's range
  have hreg : (fa4 a (winsB a wins) t m0 g d.dmem).regions = (List.range (kindOf t).nCommittedColumns).map fun i ↦
      (winAddr d.dmem (g 173) t i, 8 * (tableWin (winsB a wins) t i).len) := by
    simp [fa4, FillArgs.regions, winsOf, List.map_map, Function.comp_def]
  have hwb : ∀ {i q}, InRange (winAddr d.dmem (g 173) t i) (8 * (tableWin (winsB a wins) t i).len) q →
      WinQ ba (tableWin (winsB a wins) t i) q :=
    fun {i q} hq ↦ by
      have hl : (tableWin (winsB a wins) t i).len ≠ 0 := fun h0 ↦ by
        rw [h0] at hq
        exact absurd hq (Nat.not_lt_zero _)
      rwa [winAddr_eq H.bufs.wins hl] at hq
  have hwn : ∀ i, 0 < 8 * (tableWin (winsB a wins) t i).len → NoWrap (winAddr d.dmem (g 173) t i)
      (8 * (tableWin (winsB a wins) t i).len) := fun i h0 ↦ by
    have hf : (tableWin (winsB a wins) t i).off + (tableWin (winsB a wins) t i).len ≤ bP.len (tableWin (winsB a wins) t
        i).buf := H.link.fits _
    have hb := (H.nw (blocks_mem (at_block ba bP (buf := (tableWin (winsB a wins) t i).buf) (by omega))) (by
        show 0 < 8 * _; omega)).2
    have hb : (ba.at (tableWin (winsB a wins) t i).buf).toNat + 8 * bP.len (tableWin (winsB a wins) t i).buf ≤ 2 ^ 64 :=
        hb
    rw [winAddr_eq H.bufs.wins (by omega)]
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hloose : ∀ {i q}, WinQ ba (tableWin (winsB a wins) t i) q → LooseA σ0 T sc a m0 q := fun hq ↦
    let ⟨_, hx, hin⟩ := H.win hq
    looseF_own (H.byte (blocks_mem (g := g) hx) hin).2.1
  have hfl : ∀ {q}, InRange (off (ctxP m0) 96) 8 q → InRange (rspOf m0) 2888 q := fun hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rw [off, add_ofNat_add]
    exact ctx_frame h (by omega)
  refine ⟨fun r hr h0 ↦ ?_, ?_⟩
  · rcases List.mem_append.1 hr with hr | hr
    · rw [hreg] at hr
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
      exact hwn i h0
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact fnw
      · exact inw
  · rw [List.pairwise_filter, List.pairwise_append, hreg]
    refine ⟨?_, ?_, fun r hr r' hr' h0 h0' ↦ ?_⟩
    · refine List.pairwise_map.2 (List.pairwise_lt_range.imp fun {i j} hij h0 h0' ↦ ?_)
      have h0 : 0 < 8 * (tableWin (winsB a wins) t i).len := by simpa using h0
      have h0' : 0 < 8 * (tableWin (winsB a wins) t j).len := by simpa using h0'
      refine apart_bytes h0 h0' (hwn i h0) (hwn j h0') fun q hq hq' ↦ ?_
      have hap := H.bufs.apart
      rw [blocks_fills] at hap
      exact win_apart (b := bP)
        (List.pairwise_append.1 (show ([gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)] ++ ba.blocks bP).Pairwise
            BlockApart from hap)).2.1
        (fun x hx h0 ↦ (H.nw (blocks_mem (g := g) hx) h0).2) (H.link.fits _) (H.link.fits _)
        (H.link.apart _ _ (by omega) (show (tableWin (winsB a wins) t i).len ≠ 0 by omega)
            (show (tableWin (winsB a wins) t j).len ≠ 0 by omega))
        (hwb hq) (hwb hq')
    · refine List.pairwise_pair.2 fun _ _ ↦ apart_bytes (by show 0 < 8; decide) (by show 0 < 1; decide) fnw inw fun q hq
        hq' ↦ ?_
      have hq2 : q = tb + addrOf inTaskDtpoffLabel := BarFix.one hq'
      exact it_notFrag h hS8 (hq2 ▸ h.frame.inFrag_iff.2 (by have := (frame_iff h).1 (hfl hq); omega))
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
      have h0 : 0 < 8 * (tableWin (winsB a wins) t i).len := by simpa using h0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact apart_bytes h0 (by show 0 < 8; decide) (hwn i h0) fnw fun q hq hq' ↦ (loose_nf h hS8 (hloose (hwb hq))).1
          (hfl hq')
      · exact apart_bytes h0 (by show 0 < 1; decide) (hwn i h0) inw fun q hq hq' ↦ (loose_nf h hS8 (hloose (hwb hq))).2
          hq'

/-! ## The precondition -/

/-- **The precondition of table `t`'s fill.** -/
theorem fill_entry (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSf : Sf + 8 ≤ S)
    (ht : t < 6)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) wins bP l ba σ g d) (R : RowS σ0 T sc m0 t
    (freed1 a) l
    ba
    bP σ g d)
    (C : FillRegs tb a m0 (winsB a wins) t g d) :
    TableFill.Entry (callOf cold rt Sf σ T pool wp cell tb sc a m0 (winsB a wins) t l g d) := by
  have hS8 : 8 ≤ S := by omega
  have P := H.past
  have hrsp := C.rsp
  have h8 := h.frame.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hgb := gb_same h hS8 P
  have hts := P.tabs h hSf hrsp (ts := tableFillTables ++ unwrittenCellTables ++
      ProverAsm.Statement.Keccak.keccakFTables) fun x hx ↦ fillT_mem hx
  have us : ∀ {q}, JobByte S σ0 T pool wp cell sc m0 l σ d q →
      (callOf cold rt Sf σ T pool wp cell tb sc a m0 (winsB a wins) t l g d).Usable q ∧ ¬ PoolBytes σ T pool wp cell
          sc.tbs
          d.dmem q := fun hj ↦
    hj.usable h hSf P hrsp
  have ws : ∀ {q}, InRegions (callOf cold rt Sf σ T pool wp cell tb sc a m0 (winsB a wins) t l g d).ws q →
      WsB tb m0 ba (winsB a wins) t q := fun {q} hq ↦ by
    refine ws_cls ht H.bufs.wins (d := d) (g := g) ?_
    rw [← C.rsi]
    exact hq
  have hlay := ws_layout h hS8 ht H
  rw [← C.rsi] at hlay
  -- a byte that is not loose and off the frame and `IN_TASK`
  have nws : ∀ {q}, ¬ LooseF σ0 T sc (freed1 a) m0 q → ¬ InRange (rspOf m0) 2888 q →
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q →
      ¬ InRegions (callOf cold rt Sf σ T pool wp cell tb sc a m0 (winsB a wins) t l g d).ws q := fun h1 h2 h3 hq ↦
    not_ws h (fun i _ ↦ H.not_win (fun ho ↦ h1 (looseF_own ho)) i) h2 h3 (ws hq)
  have bk : ∀ {r : BitVec 64 × Nat} {q}, r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]
      ++ buildRod → InRange r.1 r.2 q →
      (callOf cold rt Sf σ T pool wp cell tb sc a m0 (winsB a wins) t l g d).Usable q ∧
        ¬ InRegions (callOf cold rt Sf σ T pool wp cell tb sc a m0 (winsB a wins) t l g d).ws q := fun hr hq ↦
    have K := JobByte.back h hS8 P hr hq (back_mapped h hr hq)
    ⟨(us K.1).1, nws K.2.1 K.2.2.1 K.2.2.2⟩
  have hTr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact
    { df := H.base.base.1
      align := by
        show (rspOf d).toNat % 16 = 8
        have h16 := h.2.1
        rw [hrsp, Fragment.fragBase_toNat (m := m0) h8]
        omega
      rtPre := P.pre h hSf hrsp
      ready := P.rt.2.2.1
      shared := shared_later h hSf P hrsp
      scr := fun q hq hs ↦ by
        have hs' := Fragment.callee_scratchRet h.rtPre.1 hSf hrsp hs
        obtain ⟨r, hr, hin⟩ := hq
        obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact h.frame.stackScratch hs' ⟨_, List.mem_flatMap.2 ⟨i, hi, List.mem_cons_self⟩, hin⟩
        · rw [List.mem_singleton.1 hr] at hin
          exact (stack_firm h hs').2 (loose_mono P.sub (P.lines i (List.mem_range.1 hi) q hin))
      panicNw := (lab_ok h hS8 (q := (globalPanicCountLabel, 82, 8)) (by decide)).1
      tlsNw := (h.entry (List.mem_append_right _ tls_mem)).1.1
      tlsWord := back_word h hS8 P tls_mem (o := 8) (n := 8) (by show 8 + 8 ≤ 16; decide) h.2.2.2.2.2.2.2.1
      inTask := C.task
      self := by
        show SelfAt d.dmem (reg d .rdi) (kindOf t)
        cases hk : kindOf t with
        | arith x =>
          obtain ⟨y, hy, he⟩ := arith_of ht hk
          rw [C.rdi y hy]
          show BytesAt d.dmem _ [boolByte x]
          rw [← he]
          exact ((P.tabs h hSf hrsp (ts := selfTables t) fun x hx ↦ self_tables hx).1 y hy).1.1
        | _ => trivial
      rcx := by
        show (reg d .rcx).toNat = _
        rw [C.rcx]
        exact R.count
      winLen := by
        show (winsOf d.dmem (g 173) (winsB a wins) t).length = _
        rw [winsOf, List.length_map, List.length_range]
      winsH := fun w hw ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (show w ∈ winsOf d.dmem (g 173) (winsB a wins) t from hw)
        exact H.link.height h.tableVars t ht i (by rw [← nc_width ht]; exact List.mem_range.1 hi)
      rowsLe := h.rowsFit t ht
      keccakIn := fun hk ↦ by
        have e : 2 ^ a.layout.taus.toList.getD t 0 = stepsOf a := by rw [keccak_of ht hk]; rfl
        show 25 * 2 ^ a.layout.taus.toList.getD t 0 ≤ (keccakInputsOf a.blocks (stepsOf a)).size
        rw [e]
        exact keccakInputsOf_size _ _
      ctxAt := by
        show FillCtxAt32 d.dmem (reg d .rsi) _ _
        rw [C.rsi]
        exact (ctx_det h hS8 ht H R C fun _ _ ↦ rfl).1
      winAt := by
        show WindowsAt d.dmem (reg d .rdx) _
        rw [C.rdx]
        exact (ctx_det h hS8 ht H R C fun _ _ ↦ rfl).2
      ctxNw := by
        show NoWrap (reg d .rsi) 96
        have ec : ctxP m0 = rspOf m0 + BitVec.ofNat 64 1344 := Fragment.fragBase_add m0 (by omega)
        unfold NoWrap
        rw [C.rsi, ec, toNat_add_ofNat _ _ (by omega)]
        omega
      wslNw := by
        show NoWrap (reg d .rdx) (16 * (kindOf t).nCommittedColumns)
        have hb : (g 173).toNat + 16 * nCols ≤ 2 ^ 64 := (H.nw (x := (g 173, 16 * nCols)) (by simp [blocksE]) (by
            show 0 < 16 * nCols; decide)).2
        have hk0 : ¬ (kindOf t).nCommittedColumns = 0 := by
          rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hc : columnBases.getD t 0 + (kindOf t).nCommittedColumns ≤ nCols := by
          rw [columnBases_eq]
          have hw := nc_width ht
          have := col_lt ht (i := (kindOf t).nCommittedColumns - 1) (by omega)
          omega
        have hn : nCols = 210 := rfl
        unfold NoWrap
        rw [C.rdx, off, toNat_add_ofNat _ _ (by omega)]
        omega
      det := fun d' hd ↦ by
        show FillCtxAt32 d' (reg d .rsi) _ _
        rw [C.rsi]
        exact (ctx_det h hS8 ht H R C hd).1
      ctxReads := fun i hi ↦ .inl (by
        show InRange (ctxP m0) 96 (off (reg d .rsi) i)
        rw [C.rsi]
        exact inR _ hi)
      wslReads := fun i hi ↦ .inr (.inl (by
        show InRange _ (16 * (kindOf t).nCommittedColumns) (off (reg d .rdx) i)
        rw [C.rdx]
        exact inR _ hi))
      selfReads := fun x hk ↦ by
        obtain ⟨y, hy, he⟩ := arith_of ht hk
        refine .inr (.inr (.inr (.inr (.inr
            (.inr (.inr (.inr (.inr (.inr ⟨_, List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦
          ((Kraken.label! t.1).toBitVec, t.2.length)) hy, ?_⟩)))))))))
        show InRange (addrOf y.1) y.2.length (reg d .rdi)
        rw [C.rdi y hy, he]
        exact BarFix.self _
      rowsReads := fun ta hta i hi ↦ .inr (.inr (.inl (by
        have hta : UsizeAt d.dmem (off (reg d .rsi) 24) ta.toNat := hta
        rw [C.rsi] at hta
        rw [usize_inj hta C.words.2.2.2.1, off, off, add_ofNat_add]
        have : traceRowsOff (callOf cold rt Sf σ T pool wp cell tb sc a m0 (winsB a wins) t l g d).kind ≤ 160 := by
          show traceRowsOff (kindOf t) ≤ 160
          unfold traceRowsOff
          split <;> first | (split <;> decide) | decide
        exact inR _ (by omega))))
      padReads := fun pp hpp i hi ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by
        have hpp : UsizeAt d.dmem (off (reg d .rsi) 8) pp.toNat := hpp
        rw [C.rsi] at hpp
        rw [usize_inj hpp C.words.2.1]
        exact inR _ hi))))))))))
      vts := fun v hv ↦
        have hw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv
        ⟨back_word h hS8 P (fillVt_mem hv) (Nat.le_refl _) hw.1, hw.2⟩
      tables := fun x hx ↦ (hts.1 x hx).1
      rc := (P.blTables h hS8 hSf hrsp).2.1
      gInitVt :=
        have hw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ⟨back_word h hS8 P gInit_mem (o := 32) (n := 8) (by show 32 + 8 ≤ 40; decide) hw.1, hw.2⟩
      rodNw := h.rodataPlaced
      gTables := end_gpow h hS8 P.sub P
      built := by
        have hb := h.tablesBuilt
        show TablesBuilt d.dmem
        unfold TablesBuilt at hb ⊢
        have hw : WordAt m0.dmem (addrOf gPowTablesLabel + 48#64) 4 (wordOf m0.dmem (addrOf gPowTablesLabel + 48#64)
            4) :=
          ⟨fun i hi ↦ by
            rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_ofNat_add]
            exact h.gpow.2.1 _ (by omega), rfl⟩
        rw [(hw.of_agree fun i hi ↦ by
          rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_ofNat_add]
          exact gpow_same h hS8 P.sub P (by omega)).2]
        exact hb
      readsGt := fun q hq ↦ by
        have K := (reads_cls h hS8 ht H R hq).gt
        exact ⟨K.1, fun hx ↦ K.2 (by rw [← hgb]; exact hx)⟩
      gbRod := fun q hq ↦ by
        have hq : InRegions (gPowBlocks m0.dmem) q := by rw [← hgb]; exact hq
        exact ⟨fun ⟨r, hr, hin⟩ ↦ (gt_off h (.inr ⟨r, List.mem_append_right _ (rodata_mem hr), hin⟩)).2 hq,
          fun hx ↦ hB q hq ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), hx⟩⟩
      src := fun q hq ↦ by
        rcases hq with hq | ⟨r, hr, hq⟩ | hq | hq | ⟨v, hv, hq⟩ | hq
        · have K := reads_cls h hS8 ht H R hq
          exact ⟨(us K.job).1, fun hw ↦ K.ws (ws hw)⟩
        · exact bk (rodata_mem hr) hq
        · obtain ⟨K, hl⟩ := JobByte.gt h P hq
          exact ⟨(us K).1, nws hl (fun hx ↦ hTr q ⟨_, List.mem_cons_self, hq⟩ ⟨_, List.mem_cons_self, hx⟩) fun hx ↦
            hTr q ⟨_, List.mem_cons_self, hq⟩ ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _
              (List.mem_append_right _ (List.mem_singleton_self _))))), hx⟩⟩
        · have hq : InRegions (gPowBlocks m0.dmem) q := by rw [← hgb]; exact hq
          exact ⟨gb_usable h hSf P hrsp hq, nws (fun hl ↦ (gt_loose h (loose_mono P.sub hl)).2 hq) (fun hx ↦
              (gt_off h (.inl hx)).2 hq) fun hx ↦
            (gt_off h (.inr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _
              (List.mem_singleton_self _)))), hx⟩)).2 hq⟩
        · exact bk (fillVt_mem hv) (vt_in hq)
        · exact bk tls_mem hq
      wsUse := fun q hq ↦
        have K := ws_ok h hS8 H (ws hq)
        ⟨(us K.1).1, (us K.1).2, K.2⟩
      wsNw := hlay.1
      wsPw := hlay.2 }

end

end

#guard_axioms ws_layout
#guard_axioms fill_entry

end ProverAsm.Layout.X64.Build.S4
