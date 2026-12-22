module

public import ProverX64V3Clmul.Execute.WalkMem.EndsErrWalks
public import ProverX64V3Clmul.Execute.WalkMem.EndsExit
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Mem>`'s error exit (x86-64): `Pieces.err`

From `ErrSt` (`.LBB484_1099`, 7658): the error is in the result; the exit frees, from the loop's
frame, each `Rows<_>`' chunks' buffers and its outer buffer (the last `Rows` first), the bytecode
counts' and the taken streams' buffers (the profile is `None`), and returns. The blocks it frees, in
order, are `errFree s`; the loop's other blocks are the `Mem`'s and the `Vec<Lanes>`' (`errFree_facts`),
which `WalkMemPost`'s error branch hands back to the caller.

- `walk_meets`: a walk whose leaves have shapes (`meets`), run from a machine state;
- `group_run`: group `g` of the frees, from `Dropping` with `preFree s g` given back to
  `preFree s (g + 1)`, by induction on the chunks left (`loop_run`);
- `err_piece`: `Pieces.err`, given `free`'s contract.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (walk walkEmits)
open ProverX64V3Clmul.Hints (GPowHdr tableNew TableMem)
open ProverX64V3Clmul.Execute.SegRun (walkResBytes runBytes ErrAt)
open ProverX64V3Clmul.KeccakGkr (Frame eraseAll InBlocks not_inRange_of_apart')

public section

/-! ## Conditions -/

theorem cZ_eval [Kraken.Labels] (env : Env) (x : Sym) : (cZ x).eval env = decide (x.eval env = 0) := by
  simp only [cZ, SBool.eval, CmpOp.apply, Sym.eval, low_W64]
  exact beq_eq_decide _ _

theorem cT_eval [Kraken.Labels] (env : Env) (x : Sym) : (cT x).eval env = decide (x.eval env = 0) := by
  simp only [cT, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  exact beq_eq_decide _ _

/-- `ofNat v = 0` for `v < 2 ^ 64` is `v = 0`. -/
theorem ofNat_eq_zero {v : Nat} (hv : v < 2 ^ 64) : BitVec.ofNat 64 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
  · rintro rfl; rfl

/-! ## Walks by their leaves' shapes -/

/-- **A walk whose leaves have the shapes `sps`**, its calls returning to `r`, run from a machine
state: `cont` from each leaf by its shape. -/
theorem walk_meets [Host] {k : Nat} (hpl : Placed ExecuteMem.code k) {cuts : List Nat} {i r : Nat}
    {S : SState} {sps : List LSpec}
    (hw : ∃ lv, run ExecuteMem.code jt cuts i S = some lv ∧ meets lv sps = true) {env : Env}
    (hwf : env.WFRo) (hret : env.ret = (Host.addrOf (k + r)).toBitVec) (hc : callsTo r sps = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : ∀ sp ∈ sps, ∀ (lf : Leaf) st', LeafIs lf sp → lf.Holds env k st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨lv, hrun, hmt⟩ := hw
  exact walk_cases hpl hrun hwf (retOk_of_meets hret hmt hc) hpc hm fun lf hlf st' h ↦
    let ⟨sp, hsp, his⟩ := meets_mem hmt lf hlf
    cont sp hsp lf st' his h

/-- A leaf's conditions, from its shape's. -/
theorem LeafIs.conds [Kraken.Labels] {env : Env} {lf : Leaf} {sp : LSpec} (h : LeafIs lf sp)
    (hc : CondsOk env lf.conds) : CondsOk env sp.conds := by
  unfold LeafIs at h; rw [← h.1]; exact hc

/-- A leaf's register, from its shape's. -/
theorem LeafIs.reg [Kraken.Labels] {env : Env} {lf : Leaf} {sp : LSpec} (h : LeafIs lf sp)
    {m : MachineData} (hm : Match env lf.S m) {r : Reg64} {v : Sym} (hr : (r, v) ∈ sp.regs) :
    reg m r = v.eval env := by
  unfold LeafIs at h
  exact hm.regs r v (h.2.2.2 (r, v) hr)

end

/-! ## The blocks the exit frees -/

/-- A `Rows<_>`' blocks in the order its drop frees them: the chunks', then the outer `Vec`'s. -/
@[expose] public def rowFree (h : RowsHdr) (size : Nat) : List Region :=
  h.chunks.flatMap (·.block size) ++ h.outer.block 24

/-- Group `g`'s blocks: the `Rows` `5 - g`'s. -/
@[expose] public def grpFree (s : LS) (g : Nat) : List Region :=
  rowFree (s.rh.getD (5 - g) ⟨⟨0, 0⟩, []⟩) (rowBytes.getD (5 - g) 0)

/-- The first `g` groups' blocks. -/
@[expose] public def preFree (s : LS) (g : Nat) : List Region := (List.range g).flatMap (grpFree s)

/-- **The blocks the error exit frees**, in order: the six groups', the bytecode counts', the
taken streams'. -/
@[expose] public def errFree (s : LS) : List Region := preFree s 6 ++ s.hc.block 4 ++ s.hs.block 40

public section

theorem preFree_succ (s : LS) (g : Nat) : preFree s (g + 1) = preFree s g ++ grpFree s g := by
  simp [preFree, List.range_succ, List.flatMap_append]

theorem preFree_prefix (s : LS) {a : Nat} : ∀ {b : Nat}, a ≤ b → preFree s a <+: preFree s b
  | 0, h => by rw [Nat.le_zero.mp h]
  | b + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [preFree_succ]
      exact (preFree_prefix s (Nat.lt_succ_iff.mp h)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

/-- In a list without repeats, a block after a prefix is not in it. -/
theorem not_mem_of_prefix {F d e : List Region} (hF : F.Nodup) (h : d ++ e <+: F) {x : Region}
    (hx : x ∈ e) : x ∉ d := by
  obtain ⟨t, rfl⟩ := h
  have hn : (d ++ e).Nodup := hF.sublist (List.sublist_append_left _ _)
  exact fun hd ↦ List.disjoint_of_nodup_append hn hd hx

/-- **The error exit's blocks**: without repeats, the loop's, and the loop's others are the
`Mem`'s and the `Vec<Lanes>`'. -/
theorem errFree_facts [Host] {c : Ctx} {s : LS} {d : DataMem} (H : Held c s d) :
    (errFree s).Nodup ∧ (∀ x ∈ errFree s, x ∈ s.blocks) ∧
      ∀ b, b ∈ s.hm.blocks s.mem ++ s.hk.block lanesBytes ↔ b ∈ s.blocks ∧ b ∉ errFree s := by
  obtain ⟨hlen, -⟩ := H.rows
  have hP : List.Perm (errFree s) (rowSetBlocks s.rh ++ s.hc.block 4 ++ s.hs.block 40) := by
    match hrh : s.rh, hlen with
    | [r0, r1, r2, r3, r4, r5], _ =>
      rw [List.perm_iff_count]
      intro a
      simp [errFree, preFree, grpFree, rowFree, rowSetBlocks, RowsHdr.blocks, rowBytes, hrh,
        List.range_succ, List.count_append]
      omega
  have hQ : List.Perm s.blocks ((rowSetBlocks s.rh ++ s.hc.block 4 ++ s.hs.block 40) ++
      (s.hm.blocks s.mem ++ s.hk.block lanesBytes)) := by
    rw [List.perm_iff_count]
    intro a
    simp only [LS.blocks, List.count_append]
    omega
  have hn : (rowSetBlocks s.rh ++ s.hc.block 4 ++ s.hs.block 40 ++
      (s.hm.blocks s.mem ++ s.hk.block lanesBytes)).Nodup := hQ.nodup_iff.mp H.nodup
  refine ⟨hP.nodup_iff.mpr (hn.sublist (List.sublist_append_left _ _)),
    fun x hx ↦ hQ.mem_iff.mpr (List.mem_append_left _ (hP.mem_iff.mp hx)), fun b ↦ ⟨fun hb ↦
      ⟨hQ.mem_iff.mpr (List.mem_append_right _ hb), fun hf ↦
        List.disjoint_of_nodup_append hn (hP.mem_iff.mp hf) hb⟩, fun ⟨hb, hf⟩ ↦ ?_⟩⟩
  rcases List.mem_append.mp (hQ.mem_iff.mp hb) with h | h
  · exact absurd (hP.mem_iff.mpr h) hf
  · exact h

end

/-! ## Words in the exit's environment -/

/-- The error exit writes nothing but its calls' return slot. -/
public abbrev NoX : BitVec 64 → Prop := fun _ ↦ False

public section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {me m : MachineData} {d : List Region} {σ' : RtState}

/-- A slot's word at `me`, as the exit's load at `m`. -/
theorem Dropping.load_slot (D : Dropping c s NoX me d σ' m) (h : On c s L me)
    (hd : ∀ x ∈ d, x ∈ s.blocks) {o n v : Nat} (hon : o + n ≤ 2688)
    (hw : WordAt me.dmem (c.slot o) n v) {ex : List Region} {ret : BitVec 64} :
    (Sym.load 0 (o + 8) n).eval (c.denv m ex ret) = BitVec.ofNat 64 v :=
  denv_load_slot (D.slot h hd hon hw fun _ _ h ↦ h)

omit [Host] in
/-- A `Rows`' word, as a frame slot. -/
theorem rows_slot (c : Ctx) (j t : Nat) :
    c.rows + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 t = c.slot (1488 + 32 * j + t) := by
  unfold Ctx.rows Ctx.slot
  rw [BitVec.add_assoc, BitVec.add_assoc, show (1488#64 : BitVec 64) = BitVec.ofNat 64 1488 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]

end

/-! ## Steps of the exit -/

public section
variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {me m : MachineData} {d : List Region}
  {σ' : RtState}

/-- RSP at a leaf whose RSP is `.ptr 0 8`: `R`. -/
theorem denv_rsp {ex : List Region} {ret : BitVec 64} :
    (Sym.ptr 0 8).eval (c.denv m ex ret) = c.R := by
  show (c.denv m ex ret).base 0 + BitVec.ofInt 64 8 = c.R
  rw [show (c.denv m ex ret).base 0 = c.R - 8#64 from Env.base_eq rfl]
  exact R_sub_add c

/-- **A leaf that wrote nothing**, RSP `R`: the exit's run at it. -/
theorem Dropping.of_leaf (D : Dropping c s NoX me d σ' m) {ex : List Region} {ret : BitVec 64}
    (hwf : (c.denv m ex ret).WFRo) {lf : Leaf} {sp : LSpec} (his : LeafIs lf sp) {m' : MachineData}
    (hm' : Match (c.denv m ex ret) lf.S m') (hmem : sp.mem = []) (hrsp : (.rsp, .ptr 0 8) ∈ sp.regs) :
    Dropping c s NoX me d σ' m' :=
  D.congr (hm'.dmem_eq_ro hwf (his.2.2.1.trans hmem))
    ((his.reg hm' hrsp).trans (denv_rsp.trans D.rsp.symm)) hm'.df

/-- A leaf at a directive. -/
theorem leaf_pc {env : Env} {lf : Leaf} {sp : LSpec} (his : LeafIs lf sp) {i : Nat}
    (hs : sp.stop = .at i) {st : MachineState} (h : lf.stop.Ok env k st) :
    st.pc = Host.addrOf (k + i) := by
  have e := his.2.1
  rw [e, hs] at h
  exact h

omit [Host] in
/-- A shape's single condition. -/
theorem cond1 [Kraken.Labels] {env : Env} {lf : Leaf} {sp : LSpec} (his : LeafIs lf sp)
    (hc : CondsOk env lf.conds) {b : SBool} {v : Bool} (hsp : sp.conds = [(b, v)]) : b.eval env = v := by
  have := his.conds hc
  rw [hsp] at this
  exact this.1

omit [Host] in
/-- A shape's two conditions. -/
theorem cond2 [Kraken.Labels] {env : Env} {lf : Leaf} {sp : LSpec} (his : LeafIs lf sp)
    (hc : CondsOk env lf.conds) {b b' : SBool} {v v' : Bool} (hsp : sp.conds = [(b, v), (b', v')]) :
    b.eval env = v ∧ b'.eval env = v' := by
  have := his.conds hc
  rw [hsp] at this
  exact ⟨this.1, this.2.1⟩

omit [Host] in
/-- A word below `2 ^ 64`'s `ofNat` is `0` iff it is. -/
theorem wordAt_ofNat_zero {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    BitVec.ofNat 64 v = 0 ↔ v = 0 :=
  ofNat_eq_zero (by have := lt_of_wordAt h; simpa using this)

end

/-! ## A group -/

/-- Group `g`'s `Rows` and element size. -/
@[expose] public def grpRows (s : LS) (g : Nat) : RowsHdr := s.rh.getD (5 - g) ⟨⟨0, 0⟩, []⟩

@[expose] public def grpSize (g : Nat) : Nat := rowBytes.getD (5 - g) 0

public section
variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {me : MachineData}

omit [Host] in
theorem grpFree_eq (s : LS) (g : Nat) : grpFree s g = rowFree (grpRows s g) (grpSize g) := rfl

/-- **Group `g` of the frees**, from its head to the next, its blocks given back. -/
theorem group_run (hpl : Placed ExecuteMem.code k) (hfree : FreeSpec c.rt c.S)
    (hon : On c s L me) {g : Nat} (hg : g < 6) {σ' : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + errH g))
    (D : Dropping c s NoX me (preFree s g) σ' st.data) {R : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + errN g) →
      Dropping c s NoX me (preFree s (g + 1)) σ'' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hF, hFs, -⟩ := errFree_facts hon.held
  have GW := groupWalks g hg
  have hP6 : preFree s 6 <+: errFree s := (List.prefix_append _ _).trans (List.prefix_append _ _)
  have hpre : ∀ e, e <+: grpFree s g → preFree s g ++ e <+: errFree s := fun e he ↦
    ((List.prefix_append_right_inj _).mpr he).trans
      ((preFree_succ s g ▸ preFree_prefix s (by omega : g + 1 ≤ 6)).trans hP6)
  have hmemF : ∀ e, e <+: errFree s → ∀ x ∈ e, x ∈ s.blocks := fun e he x hx ↦ hFs x (he.subset hx)
  set h := grpRows s g with hh
  set sz := grpSize g with hsz
  have hgf : grpFree s g = h.chunks.flatMap (·.block sz) ++ h.outer.block 24 := rfl
  -- The `Rows`' words in the frame, and its chunks' headers.
  have hj : 5 - g < s.rh.length := by rw [hon.held.rows.1]; omega
  obtain ⟨n, hrow⟩ := hon.held.rows.2 (5 - g) hj
  have hhe : s.rh[5 - g] = h := by
    rw [hh, grpRows, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [hhe] at hrow
  obtain ⟨⟨wcap, wptr, wlen, hlencap⟩, -, -, hch⟩ := hrow
  rw [rows_slot] at wptr wlen
  have wcap' : WordAt me.dmem (c.slot (errSlot g)) 8 h.outer.cap.toNat := by
    have := wcap
    rw [show c.rows + BitVec.ofNat 64 (32 * (5 - g)) =
      c.rows + BitVec.ofNat 64 (32 * (5 - g)) + BitVec.ofNat 64 0 by rw [BitVec.add_zero], rows_slot]
      at this
    exact this
  have hsl : errSlot g + 24 ≤ 2688 := by unfold errSlot; omega
  -- The outer `Vec`'s block.
  set ob : Region := (h.outer.ptr, 24 * h.outer.cap.toNat) with hob
  have hobg : h.outer.cap ≠ 0 → h.outer.block 24 = [ob] := fun hc ↦ by
    simp only [VecHdr.block, hc, ite_false, hob]
  -- **The outer free**, from `O g`.
  have hout : ∀ (st : MachineState) σ'', st.pc = Host.addrOf (k + errO g) →
      Dropping c s NoX me (preFree s g ++ h.chunks.flatMap (·.block sz)) σ'' st.data →
      reg st.data .rbx = h.outer.ptr → Eventually (step1 Host.exe) R st := by
    intro st σ'' hpc D hrbx
    have hd : ∀ x ∈ preFree s g ++ h.chunks.flatMap (·.block sz), x ∈ s.blocks :=
      hmemF _ (hpre _ (by rw [hgf]; exact List.prefix_append _ _))
    have hwf := D.wf hon (ex := []) (ret := (Host.addrOf (k + errN g)).toBitVec) (by simp) (by simp)
    have hm := D.dmatch (ret := (Host.addrOf (k + errN g)).toBitVec) (ws := []) (by simp)
    have hcap := D.load_slot hon hd (o := errSlot g) (by omega) wcap'
      (ex := []) (ret := (Host.addrOf (k + errN g)).toBitVec)
    refine walk_meets hpl GW.outer hwf rfl (by simp [callsTo, outerSp]) hpc hm
      fun sp hsp lf st' his hl ↦ ?_
    obtain ⟨hm', hc, hst⟩ := hl
    simp only [outerSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl
    · have hc' := cond1 his hc rfl
      rw [cZ_eval, hcap, decide_eq_true_iff, wordAt_ofNat_zero wcap'] at hc'
      have hc0 : h.outer.cap = 0 := BitVec.eq_of_toNat_eq (by simpa using hc')
      refine cont st' σ'' (leaf_pc his rfl hst) ?_
      rw [preFree_succ, hgf, show h.outer.block 24 = [] by simp [VecHdr.block, hc0], List.append_nil]
      exact D.of_leaf hwf his hm' rfl (by simp)
    · have hc' := cond1 his hc rfl
      rw [cZ_eval, hcap, decide_eq_false_iff_not, wordAt_ofNat_zero wcap'] at hc'
      have hc0 : h.outer.cap ≠ 0 := fun e ↦ hc' (by rw [e]; rfl)
      have hblk := hobg hc0
      have hobm : ob ∈ s.blocks := hmemF _ (hpre _ (List.prefix_refl _)) ob
        (by rw [hgf, hblk]; simp)
      have hobd : ob ∉ preFree s g ++ h.chunks.flatMap (·.block sz) :=
        not_mem_of_prefix hF (e := [ob]) (by
          rw [List.append_assoc, ← hblk, ← hgf]; exact hpre _ (List.prefix_refl _)) (by simp)
      refine D.free_leaf hfree hon hd hwf ⟨hm', hc, hst⟩ his.2.1 his.2.2.1
        (his.2.2.2 (.rsp, .ptr 0 0) (by simp)) (his.2.2.2 (.rdi, .reg .rbx) (by simp))
        (x := .reg .rbx) (b := ob) hrbx
        (by rw [D.live]; exact KeccakGkr.mem_eraseAll (hon.held.live ob hobm).1 hobd)
        fun st'' σ''' hpc'' D'' _ ↦ cont st'' σ''' hpc'' ?_
      rw [preFree_succ, hgf, hblk, ← List.append_assoc]
      exact D''
  -- **A chunk's free**, from the body at `B g` to its return at `B g + 6`.
  have hstep : ∀ i (st : MachineState) σ'', i < h.chunks.length →
      st.pc = Host.addrOf (k + errB g) →
      Dropping c s NoX me (preFree s g ++ (h.chunks.take i).flatMap (·.block sz)) σ'' st.data →
      reg st.data .r15 = h.outer.ptr + BitVec.ofNat 64 (24 * i) + 8#64 →
      (∀ st' σ''', st'.pc = Host.addrOf (k + (errB g + 6)) →
        Dropping c s NoX me (preFree s g ++ (h.chunks.take (i + 1)).flatMap (·.block sz)) σ'''
          st'.data →
        reg st'.data .rbx = reg st.data .rbx → reg st'.data .r14 = reg st.data .r14 →
        reg st'.data .r15 = reg st.data .r15 → Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st := by
    intro i st σ'' hi hpc D hr15 k'
    obtain ⟨hcapc, wc, wp, -, -⟩ := hch i hi
    set hdr := h.outer.ptr + BitVec.ofNat 64 (24 * i) with hhdr
    set ch := h.chunks[i] with hchd
    have h00 : (0 : BitVec 64).toNat = 0 := rfl
    have hc0 : h.outer.cap ≠ 0 := fun e ↦ by
      have h1 := hlencap; rw [e] at h1; omega
    have hblk := hobg hc0
    have hsplit : h.chunks.take (i + 1) = h.chunks.take i ++ [ch] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
    have hchc : ch.cap ≠ 0 := fun e ↦ by
      have h1 := hcapc; rw [e, h00] at h1; exact absurd h1 (by decide)
    have hchb : ch.block sz = [(ch.ptr, sz * ch.cap.toNat)] := by
      simp only [VecHdr.block, hchc, ite_false]
    have hcf : h.chunks.flatMap (·.block sz) = (h.chunks.take (i + 1)).flatMap (·.block sz) ++
        (h.chunks.drop (i + 1)).flatMap (·.block sz) := by
      rw [← List.flatMap_append, List.take_append_drop]
    have hgrp : grpFree s g = (h.chunks.take i).flatMap (·.block sz) ++
        (ch.block sz ++ ((h.chunks.drop (i + 1)).flatMap (·.block sz) ++ h.outer.block 24)) := by
      rw [hgf, hcf, hsplit]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc]
    have hpg : preFree s g ++ (h.chunks.take i).flatMap (·.block sz) ++
        (ch.block sz ++ ((h.chunks.drop (i + 1)).flatMap (·.block sz) ++ h.outer.block 24)) <+:
        errFree s := by
      rw [List.append_assoc, ← hgrp]; exact hpre _ (List.prefix_refl _)
    have hd : ∀ x ∈ preFree s g ++ (h.chunks.take i).flatMap (·.block sz), x ∈ s.blocks :=
      hmemF _ ((List.prefix_append _ _).trans hpg)
    have hobm : ob ∈ s.blocks := hmemF _ hpg ob (by rw [hblk]; simp)
    have hobd : ob ∉ preFree s g ++ (h.chunks.take i).flatMap (·.block sz) :=
      not_mem_of_prefix hF hpg (by rw [hblk]; simp)
    set b : Region := (ch.ptr, sz * ch.cap.toNat) with hbd
    have hbm : b ∈ s.blocks := hmemF _ hpg b (by rw [hchb]; simp)
    have hbnd : b ∉ preFree s g ++ (h.chunks.take i).flatMap (·.block sz) :=
      not_mem_of_prefix hF hpg (by rw [hchb]; simp)
    -- The chunk's header, in the outer block.
    obtain ⟨-, hmapo, hnwo⟩ := hon.held.live ob hobm
    have hin : ∀ u < 16, InRange ob.1 ob.2 (hdr + BitVec.ofNat 64 u) := fun u hu ↦
      ProverX64V3Clmul.Hints.inRange_off (by show 24 * i + u < 24 * h.outer.cap.toNat; omega)
    have hkeep : ∀ u < 16, st.data.dmem.get? (hdr + BitVec.ofNat 64 u) =
        me.dmem.get? (hdr + BitVec.ofNat 64 u) := fun u hu ↦
      D.block_eq hon hd hobm hobd (hin u hu)
    have wc' : WordAt st.data.dmem hdr 8 ch.cap.toNat := wc.of_agree fun u hu ↦ hkeep u (by omega)
    have wp' : WordAt st.data.dmem (hdr + 8#64) 8 ch.ptr.toNat := wp.of_agree fun u hu ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkeep _ (by omega)
    have hnwo' : h.outer.ptr.toNat + 24 * h.outer.cap.toNat ≤ 2 ^ 64 := hnwo
    have hhdrN : hdr.toNat = h.outer.ptr.toNat + 24 * i :=
      KeccakGkr.toNat_add_of_lt (by omega)
    have hap := (List.pairwise_append.mp hon.held.disj.2).2.2 c.frameReg
      (by simp [Ctx.fixedRegs]) ob hobm
    have hwf := D.wf hon (ex := [(hdr, 16)]) (ret := (Host.addrOf (k + (errB g + 6))).toBitVec)
      (by simp) fun e he ↦ by
        simp only [List.mem_singleton] at he
        subst he
        refine ⟨fun u hu ↦ ?_, ?_, ?_⟩
        · rw [hkeep u hu]
          have := hmapo _ (hin u hu)
          rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this
        · show hdr.toNat + 16 ≤ 2 ^ 64
          omega
        · show Apart c.frameReg.1 c.frameReg.2 hdr 16
          unfold Apart at hap ⊢
          rw [hhdrN]
          have : ob.1.toNat = h.outer.ptr.toNat := rfl
          have : ob.2 = 24 * h.outer.cap.toNat := rfl
          omega
    have hm := D.cmatch (ret := (Host.addrOf (k + (errB g + 6))).toBitVec) hr15
    have hb2 : (c.denv st.data [(hdr, 16)] (Host.addrOf (k + (errB g + 6))).toBitVec).regions[2]? =
        some (hdr, 16) := rfl
    have hcapE := denv_load (Env.base_eq hb2) (o := 0)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact wc')
    have hptrE := denv_load (Env.base_eq hb2) (o := 8) wp'
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hptrE
    refine walk_meets hpl GW.body hwf rfl (by simp [callsTo, bodySp]) hpc hm
      fun sp hsp lf st' his hl ↦ ?_
    obtain ⟨hm', hc, hst⟩ := hl
    have hcap0 : ¬ (cZ (.load 2 0 8)).eval
        (c.denv st.data [(hdr, 16)] (Host.addrOf (k + (errB g + 6))).toBitVec) = true := by
      rw [cZ_eval, hcapE, decide_eq_true_iff, wordAt_ofNat_zero wc', hcapc]; decide
    simp only [bodySp, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl | rfl
    · exact absurd (cond2 his hc rfl).2 hcap0
    · exact absurd (cond2 his hc rfl).2 hcap0
    · refine D.free_leaf hfree hon hd hwf ⟨hm', hc, hst⟩ his.2.1 his.2.2.1
        (his.2.2.2 (.rsp, .ptr 0 0) (by simp)) (his.2.2.2 (.rdi, .load 2 8 8) (by simp))
        (b := b) hptrE
        (by rw [D.live]; exact KeccakGkr.mem_eraseAll (hon.held.live b hbm).1 hbnd)
        fun st'' σ''' hpc'' D'' hsv ↦ k' st'' σ''' hpc'' ?_ ?_ ?_ ?_
      · rw [hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hchb,
          ← List.append_assoc]
        exact D''
      · exact (hsv .rbx rfl).trans (his.reg hm' (r := .rbx) (v := .reg .rbx) (by simp))
      · exact (hsv .r14 rfl).trans (his.reg hm' (r := .r14) (v := .reg .r14) (by simp))
      · refine (hsv .r15 rfl).trans ((his.reg hm' (v := .ptr 2 8) (by simp)).trans ?_)
        rw [hr15, show (Sym.ptr 2 8 : Sym) = Sym.ptr 2 ((8 : Nat) : Int) from rfl, eval_ptr hb2]
  -- **The step to the next chunk**, from `B g + 6`.
  have hinc : ∀ i (st : MachineState) σ'', i < h.chunks.length →
      st.pc = Host.addrOf (k + (errB g + 6)) →
      Dropping c s NoX me (preFree s g ++ (h.chunks.take (i + 1)).flatMap (·.block sz)) σ''
        st.data →
      reg st.data .rbx = h.outer.ptr → reg st.data .r14 = BitVec.ofNat 64 (h.chunks.length - i) →
      reg st.data .r15 = h.outer.ptr + BitVec.ofNat 64 (24 * i) + 8#64 →
      (i + 1 < h.chunks.length → ∀ st' σ''', st'.pc = Host.addrOf (k + errB g) →
        Dropping c s NoX me (preFree s g ++ (h.chunks.take (i + 1)).flatMap (·.block sz)) σ'''
          st'.data →
        reg st'.data .rbx = h.outer.ptr →
        reg st'.data .r14 = BitVec.ofNat 64 (h.chunks.length - (i + 1)) →
        reg st'.data .r15 = h.outer.ptr + BitVec.ofNat 64 (24 * (i + 1)) + 8#64 →
        Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st := by
    intro i st σ'' hi hpc D hrbx hr14 hr15 k'
    have hd : ∀ x ∈ preFree s g ++ (h.chunks.take (i + 1)).flatMap (·.block sz), x ∈ s.blocks := by
      refine hmemF _ (hpre _ ?_)
      rw [hgf]
      exact (List.prefix_append_of_prefix (by
        conv_rhs => rw [← List.take_append_drop (i + 1) h.chunks]
        rw [List.flatMap_append]; exact List.prefix_append _ _))
    have hwf := D.wf hon (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec) (by simp) (by simp)
    have hm := D.dmatch (ret := (Host.addrOf (k + 0)).toBitVec) (ws := []) (by simp)
    have hlt : h.chunks.length < 2 ^ 64 := by have := lt_of_wordAt wlen; simpa using this
    have hr14E : (Sym.bin .sub .W64 (.reg .r14) (.lit 1)).eval
        (c.denv st.data [] (Host.addrOf (k + 0)).toBitVec) =
        BitVec.ofNat 64 (h.chunks.length - (i + 1)) := by
      show BinOp.apply .sub .W64 (reg st.data .r14) (BitVec.ofNat 64 1) = _
      rw [hr14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [eq_comm, BitVec.eq_sub_iff_add_eq, ← BitVec.ofNat_add]
      congr 1
      omega
    have hr15E : (Sym.bin .add .W64 (.lit 24) (.reg .r15)).eval
        (c.denv st.data [] (Host.addrOf (k + 0)).toBitVec) =
        h.outer.ptr + BitVec.ofNat 64 (24 * (i + 1)) + 8#64 := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .r15) = _
      rw [hr15]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_succ, BitVec.ofNat_add]
      abel
    refine walk_meets hpl GW.inc hwf rfl (by simp [callsTo, incSp]) hpc hm
      fun sp hsp lf st' his hl ↦ ?_
    obtain ⟨hm', hc, hst⟩ := hl
    simp only [incSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl <;>
    have hrbx' : reg st'.data .rbx = h.outer.ptr :=
      (his.reg hm' (r := .rbx) (v := .reg .rbx) (by simp)).trans hrbx
    · have hc' := cond1 his hc rfl
      rw [cDec, cZ_eval, hr14E, decide_eq_true_iff, ofNat_eq_zero (by omega)] at hc'
      refine hout st' σ'' (leaf_pc his rfl hst) ?_ hrbx'
      rw [← List.take_of_length_le (l := h.chunks) (i := i + 1) (by omega)]
      exact D.of_leaf hwf his hm' rfl (by simp)
    · have hc' := cond1 his hc rfl
      rw [cDec, cZ_eval, hr14E, decide_eq_false_iff_not, ofNat_eq_zero (by omega)] at hc'
      exact k' (by omega) st' σ'' (leaf_pc his rfl hst) (D.of_leaf hwf his hm' rfl (by simp)) hrbx'
        ((his.reg hm' (by simp)).trans hr14E) ((his.reg hm' (by simp)).trans hr15E)
  -- **The chunks' loop**, by induction on the chunks left.
  have hloop : ∀ f i (st : MachineState) σ'', i + f + 1 = h.chunks.length →
      st.pc = Host.addrOf (k + errB g) →
      Dropping c s NoX me (preFree s g ++ (h.chunks.take i).flatMap (·.block sz)) σ'' st.data →
      reg st.data .rbx = h.outer.ptr → reg st.data .r14 = BitVec.ofNat 64 (h.chunks.length - i) →
      reg st.data .r15 = h.outer.ptr + BitVec.ofNat 64 (24 * i) + 8#64 →
      Eventually (step1 Host.exe) R st := by
    intro f
    induction f with
    | zero =>
      intro i st σ'' hf hpc D hrbx hr14 hr15
      exact hstep i st σ'' (by omega) hpc D hr15 fun st' σ''' hpc' D' e1 e2 e3 ↦
        hinc i st' σ''' (by omega) hpc' D' (e1.trans hrbx) (e2.trans hr14) (e3.trans hr15)
          fun h1 ↦ absurd h1 (by omega)
    | succ f ih =>
      intro i st σ'' hf hpc D hrbx hr14 hr15
      exact hstep i st σ'' (by omega) hpc D hr15 fun st' σ''' hpc' D' e1 e2 e3 ↦
        hinc i st' σ''' (by omega) hpc' D' (e1.trans hrbx) (e2.trans hr14) (e3.trans hr15)
          fun _ st'' σ4 hpc'' D'' r1 r2 r3 ↦ ih (i + 1) st'' σ4 (by omega) hpc'' D'' r1 r2 r3
  -- **The head.**
  have hd0 : ∀ x ∈ preFree s g, x ∈ s.blocks := hmemF _ ((List.prefix_append _ _).trans (hpre _ (List.prefix_refl _)))
  have hwf := D.wf hon (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec) (by simp) (by simp)
  have hm := D.dmatch (ret := (Host.addrOf (k + 0)).toBitVec) (ws := []) (by simp)
  have hlen := D.load_slot hon hd0 (o := errSlot g + 16) (by omega) wlen
    (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec)
  have hptr := D.load_slot hon hd0 (o := errSlot g + 8) (by omega) wptr
    (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec)
  rw [show errSlot g + 16 + 8 = errSlot g + 24 by omega] at hlen
  rw [show errSlot g + 8 + 8 = errSlot g + 16 by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hptr
  refine walk_meets hpl GW.head hwf rfl (by simp [callsTo, headSp]) hpc hm
    fun sp hsp lf st' his hl ↦ ?_
  obtain ⟨hm', hc, hst⟩ := hl
  simp only [headSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · have hc' := cond1 his hc rfl
    rw [cT_eval, hlen, decide_eq_true_iff, wordAt_ofNat_zero wlen] at hc'
    have hnil : h.chunks = [] := List.eq_nil_of_length_eq_zero hc'
    refine hout st' σ' (leaf_pc his rfl hst) ?_ ((his.reg hm' (by simp)).trans hptr)
    rw [hnil, List.flatMap_nil, List.append_nil]
    exact D.of_leaf hwf his hm' rfl (by simp)
  · have hc' := cond1 his hc rfl
    rw [cT_eval, hlen, decide_eq_false_iff_not, wordAt_ofNat_zero wlen] at hc'
    refine hloop (h.chunks.length - 1) 0 st' σ' (by omega) (leaf_pc his rfl hst) ?_
      ((his.reg hm' (by simp)).trans hptr) ((his.reg hm' (by simp)).trans hlen) ?_
    · rw [List.take_zero, List.flatMap_nil, List.append_nil]
      exact D.of_leaf hwf his hm' rfl (by simp)
    · rw [his.reg hm' (v := .bin .add .W64 (.load 0 (errSlot g + 16) 8) (.lit 8)) (by simp)]
      show BinOp.apply .add .W64 ((Sym.load 0 (errSlot g + 16) 8).eval _) (BitVec.ofNat 64 8) = _
      rw [hptr]
      simp [BinOp.apply, ext, low]

end

/-! ## The tail and the end -/

/-- A free of a `Vec`'s buffer if its capacity (slot `o`) is not `0`, the pointer at slot `p`. -/
@[expose] public def optSp (o p nxt : Nat) : List LSpec :=
  [⟨[(cZ (.load 0 (o + 8) 8), true)], .at nxt, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cZ (.load 0 (o + 8) 8), false)], .callAt (.load 1 0 8) nxt, [⟨0, 0, 8, .retAddr⟩],
      [(.rsp, .ptr 0 0), (.rdi, .load 0 (p + 8) 8)]⟩]

/-- The groups' heads, then the counts' frees. -/
@[expose] public def grpPc (g : Nat) : Nat := [7658, 7683, 7707, 7731, 7755, 7779, 7803].getD g 0

public section

theorem countsSp_eq : countsSp = optSp 1432 1376 7817 := rfl
theorem streamsSp_eq : streamsSp = optSp 1440 1272 7823 := rfl

/-- The error's bytes where memory agrees on its 104. -/
theorem errAt_of_agree {d d' : DataMem} {a : BitVec 64} {eb : List Region} (h : ErrAt d a eb)
    (hag : ∀ p, InRange a walkResBytes p → d'.get? p = d.get? p) : ErrAt d' a eb := by
  obtain ⟨cap, ptr, tag, cap', ptr', h0, hlt, h8, h24, h5, heb⟩ := h
  have hw : walkResBytes = 104 := rfl
  refine ⟨cap, ptr, tag, cap', ptr', wordAt_of_agree0 h0 (by omega) hag, hlt,
    ProverX64V3Clmul.Hints.WordAt.of_agreeIn (o := 8) h8 (by omega) hag,
    ProverX64V3Clmul.Hints.WordAt.of_agreeIn (o := 24) h24 (by omega) hag, fun ht ↦ ?_, heb⟩
  obtain ⟨h32, h40⟩ := h5 ht
  exact ⟨ProverX64V3Clmul.Hints.WordAt.of_agreeIn (o := 32) h32 (by omega) hag,
    ProverX64V3Clmul.Hints.WordAt.of_agreeIn (o := 40) h40 (by omega) hag⟩

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {me : MachineData}

/-- **A tail free**: the `Vec` `v` (capacity at slot `o`, pointer at `p`) freed if it owns a block,
the next of the exit's blocks. -/
theorem tail_free (hpl : Placed ExecuteMem.code k) (hfree : FreeSpec c.rt c.S)
    (hon : On c s L me) {i nxt o p : Nat} {v : VecHdr} {size : Nat}
    (hw : ∃ lv, run ExecuteMem.code jt [nxt] i (dropS []) = some lv ∧ meets lv (optSp o p nxt) = true)
    (ho : o + 8 ≤ 2688) (hp : p + 8 ≤ 2688)
    (wo : WordAt me.dmem (c.slot o) 8 v.cap.toNat) (wp : WordAt me.dmem (c.slot p) 8 v.ptr.toNat)
    {d : List Region} (hpre : d ++ v.block size <+: errFree s) {σ' : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (D : Dropping c s NoX me d σ' st.data)
    {R : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + nxt) →
      Dropping c s NoX me (d ++ v.block size) σ'' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hF, hFs, -⟩ := errFree_facts hon.held
  have hd : ∀ x ∈ d, x ∈ s.blocks := fun x hx ↦ hFs x (hpre.subset (List.mem_append_left _ hx))
  have hwf := D.wf hon (ex := []) (ret := (Host.addrOf (k + nxt)).toBitVec) (by simp) (by simp)
  have hm := D.dmatch (ret := (Host.addrOf (k + nxt)).toBitVec) (ws := []) (by simp)
  have hcap := D.load_slot hon hd ho wo (ex := []) (ret := (Host.addrOf (k + nxt)).toBitVec)
  have hptr := D.load_slot hon hd hp wp (ex := []) (ret := (Host.addrOf (k + nxt)).toBitVec)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hptr
  refine walk_meets hpl hw hwf rfl (by simp [callsTo, optSp]) hpc hm fun sp hsp lf st' his hl ↦ ?_
  obtain ⟨hm', hc, hst⟩ := hl
  simp only [optSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · have hc' := cond1 his hc rfl
    rw [cZ_eval, hcap, decide_eq_true_iff, wordAt_ofNat_zero wo] at hc'
    have hc0 : v.cap = 0 := BitVec.eq_of_toNat_eq (by simpa using hc')
    refine cont st' σ' (leaf_pc his rfl hst) ?_
    rw [show v.block size = [] by simp [VecHdr.block, hc0], List.append_nil]
    exact D.of_leaf hwf his hm' rfl (by simp)
  · have hc' := cond1 his hc rfl
    rw [cZ_eval, hcap, decide_eq_false_iff_not, wordAt_ofNat_zero wo] at hc'
    have hc0 : v.cap ≠ 0 := fun e ↦ hc' (by rw [e]; rfl)
    have hblk : v.block size = [(v.ptr, size * v.cap.toNat)] := by
      simp only [VecHdr.block, hc0, ite_false]
    have hbm : (v.ptr, size * v.cap.toNat) ∈ s.blocks :=
      hFs _ (hpre.subset (List.mem_append_right _ (by rw [hblk]; simp)))
    have hbd : (v.ptr, size * v.cap.toNat) ∉ d := not_mem_of_prefix hF hpre (by rw [hblk]; simp)
    refine D.free_leaf hfree hon hd hwf ⟨hm', hc, hst⟩ his.2.1 his.2.2.1
      (his.2.2.2 (.rsp, .ptr 0 0) (by simp)) (his.2.2.2 (.rdi, .load 0 (p + 8) 8) (by simp))
      hptr (by rw [D.live]; exact KeccakGkr.mem_eraseAll (hon.held.live _ hbm).1 hbd)
      fun st'' σ''' hpc'' D'' _ ↦ cont st'' σ''' hpc'' (by rw [hblk]; exact D'')

/-- **The six groups**, from group `g`'s head. -/
theorem groups_run (hpl : Placed ExecuteMem.code k) (hfree : FreeSpec c.rt c.S)
    (hon : On c s L me) {R : MachineState → Prop} :
    ∀ f g (st : MachineState) σ', g + f = 6 → st.pc = Host.addrOf (k + grpPc g) →
      Dropping c s NoX me (preFree s g) σ' st.data →
      (∀ st' σ'', st'.pc = Host.addrOf (k + 7803) →
        Dropping c s NoX me (preFree s 6) σ'' st'.data → Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st := by
  intro f
  induction f with
  | zero =>
    intro g st σ' hg hpc D cont
    obtain rfl : g = 6 := by omega
    exact cont st σ' hpc D
  | succ f ih =>
    intro g st σ' hg hpc D cont
    have hH : errH g = grpPc g := by
      have : g < 6 := by omega
      interval_cases g <;> rfl
    have hN : errN g = grpPc (g + 1) := by
      have : g < 6 := by omega
      interval_cases g <;> rfl
    exact group_run hpl hfree hon (by omega) (hH ▸ hpc) D fun st' σ'' hpc' D' ↦
      ih (g + 1) st' σ'' (by omega) (hN ▸ hpc') D' cont

end

public section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- **`Pieces.err`**: from `ErrSt`, the run's taken parts freed, the return in `WalkMemPost`'s error
branch, given `free`'s contract. -/
theorem err_piece {K : MemWalkKit} {rt : Runtime} {S : Nat} (hpl : Placed ExecuteMem.code k)
    (hfree : FreeSpec rt S) :
    ∀ (c : Ctx) a L st, c.K = K → c.rt = rt → c.S = S → ErrSt k c a L st →
      Eventually (step1 Host.exe) (fun st ↦ Ret c a st ∨ AtStop st) st := by
  intro c a L st _ hrt hS h
  subst hrt hS
  obtain ⟨hpc, s, eb, hon, acc, herr, ⟨e, hwe⟩, heb⟩ := h
  obtain ⟨hF, hFs, hbl⟩ := errFree_facts hon.held
  have hP6 : preFree s 6 <+: errFree s := (List.prefix_append _ _).trans (List.prefix_append _ _)
  have hss := hon.slots
  refine groups_run hpl hfree hon 6 0 st s.σ rfl hpc (hon.dropping) fun st1 σ1 hpc1 D1 ↦ ?_
  -- The profile: `None`, nothing freed.
  have hd6 : ∀ x ∈ preFree s 6, x ∈ s.blocks := fun x hx ↦ hFs x (hP6.subset hx)
  have hwf1 := D1.wf hon (ex := []) (ret := (Host.addrOf (k + 7811)).toBitVec) (by simp) (by simp)
  have hm1 := D1.dmatch (ret := (Host.addrOf (k + 7811)).toBitVec) (ws := []) (by simp)
  have hprof := D1.load_slot hon hd6 (o := 1384) (n := 8) (v := 2 ^ 64 - 1) (by omega)
    (hon.slot (w := (1384, 8, 2 ^ 64 - 1)) (by simp [slotWords]))
    (ex := []) (ret := (Host.addrOf (k + 7811)).toBitVec)
  refine walk_meets hpl profWalk hwf1 rfl (by simp [callsTo, profSp]) hpc1 hm1
    fun sp hsp lf st2 his hl ↦ ?_
  obtain ⟨hm2, hc2, hst2⟩ := hl
  have hP : cProf.eval (c.denv st1.data [] (Host.addrOf (k + 7811)).toBitVec) = true := by
    simp only [cProf, SBool.eval, Sym.eval]
    rw [show (c.denv st1.data [] (Host.addrOf (k + 7811)).toBitVec).load 0 1392 8 =
      BitVec.ofNat 64 (2 ^ 64 - 1) from hprof]
    decide
  simp only [profSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  swap
  · exact absurd ((cond1 his hc2 rfl).symm.trans hP) (by decide)
  have D2 := D1.of_leaf hwf1 his hm2 rfl (by simp)
  -- The bytecode counts, then the taken streams.
  have hpreC : preFree s 6 ++ s.hc.block 4 <+: errFree s := List.prefix_append _ _
  refine tail_free (size := 4) hpl hfree hon (countsSp_eq ▸ countsWalk) (by omega) (by omega)
    (hon.slot (w := (1432, 8, s.hc.cap.toNat)) (by simp [slotWords]))
    (hon.slot (w := (1376, 8, s.hc.ptr.toNat)) (by simp [slotWords])) hpreC
    (leaf_pc his rfl hst2) D2 fun st3 σ3 hpc3 D3 ↦ ?_
  refine tail_free (size := 40) hpl hfree hon (streamsSp_eq ▸ streamsWalk) (by omega) (by omega)
    (hon.slot (w := (1440, 8, s.hs.cap.toNat)) (by simp [slotWords]))
    (hon.slot (w := (1272, 8, s.hs.ptr.toNat)) (by simp [slotWords])) (List.prefix_refl _)
    hpc3 D3 fun st4 σ4 hpc4 D4 ↦ ?_
  -- The epilogue.
  have hdA : ∀ x ∈ errFree s, x ∈ s.blocks := hFs
  have hwf4 := D4.wf hon (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec) (by simp) (by simp)
  have hm4 := D4.dmatch (ret := (Host.addrOf (k + 0)).toBitVec) (ws := []) (by simp)
  refine walk_meets (r := 0) hpl epiWalk hwf4 rfl (by simp [callsTo, epiSp]) hpc4 hm4
    fun sp hsp lf st5 his hl ↦ ?_
  obtain ⟨hm5, -, hst5⟩ := hl
  simp only [epiSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  subst hsp
  have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq_ro hwf4 his.2.2.1
  have hreg5 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ ([(.rbx, .load 0 2640 8), (.r12, .load 0 2648 8),
      (.r13, .load 0 2656 8), (.r14, .load 0 2664 8), (.r15, .load 0 2672 8),
      (.rbp, .load 0 2680 8), (.rsp, .ptr 0 2696)] : List (Reg64 × Sym)) →
      reg st5.data r = v.eval (c.denv st4.data [] (Host.addrOf (k + 0)).toBitVec) := fun hr ↦ his.reg hm5 hr
  have hsaved : ∀ {o : Nat} {x : BitVec 64} {r : Reg64},
      (r, Sym.load 0 (o + 8) 8) ∈ ([(.rbx, .load 0 2640 8), (.r12, .load 0 2648 8),
        (.r13, .load 0 2656 8), (.r14, .load 0 2664 8), (.r15, .load 0 2672 8),
        (.rbp, .load 0 2680 8), (.rsp, .ptr 0 2696)] : List (Reg64 × Sym)) →
      WordAt st.data.dmem (c.slot o) 8 x.toNat → o + 8 ≤ 2688 → st5.data.regs.get64 r = x := by
    intro o x r hr hw ho
    refine (hreg5 hr).trans ?_
    rw [D4.load_slot hon hdA ho hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsv : ∀ r, calleeSaved r = true → st5.data.regs.get64 r = c.m0.regs.get64 r := by
    have h1 := hsaved (o := 2632) (r := .rbx) (by simp) hss.2.2.1 (by omega)
    have h2 := hsaved (o := 2640) (r := .r12) (by simp) hss.2.2.2.1 (by omega)
    have h3 := hsaved (o := 2648) (r := .r13) (by simp) hss.2.2.2.2.1 (by omega)
    have h4 := hsaved (o := 2656) (r := .r14) (by simp) hss.2.2.2.2.2.1 (by omega)
    have h5 := hsaved (o := 2664) (r := .r15) (by simp) hss.2.2.2.2.2.2.1 (by omega)
    have h6 := hsaved (o := 2672) (r := .rbp) (by simp) hss.2.2.2.2.2.2.2.1 (by omega)
    intro r hr
    cases r <;> simp [calleeSaved] at hr
    · exact h1
    all_goals first | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
  have heF : preFree s 6 ++ s.hc.block 4 ++ s.hs.block 40 = errFree s := rfl
  rw [heF] at D4
  obtain ⟨hRt, hown, hswap, hhand⟩ := ends_post hon acc D4 hdA (mf := st5.data) hd5 hsv heb
    (bl' := s.hm.blocks s.mem ++ s.hk.block lanesBytes) hbl
  have hnoErr : ∀ x ∈ errFree s, x ∉ s.hm.blocks s.mem := fun x hx hm ↦
    ((hbl x).mp (List.mem_append_left _ hm)).2 hx
  have hfx : ∀ {r : Region}, r ∈ c.fixedRegs.tail → ∀ p, InRange r.1 r.2 p →
      st5.data.dmem.get? p = st.data.dmem.get? p := fun hr p hp ↦ by
    rw [hd5]; exact D4.fixed_eq hon hdA hr hp id
  refine .done _ (.inl ⟨?_, ?_, σ4, _, eb, tableNew a.tb0 s.tb, s.tb, hRt,
    hm5.df.trans D4.df, hown, hswap, hhand, ?_⟩)
  · rw [his.2.1] at hst5
    rw [hst5]
    show Int64.ofBitVec ((Sym.load 0 (2680 + 8) 8).eval (c.denv st4.data [] (Host.addrOf (k + 0)).toBitVec)) = _
    rw [D4.load_slot hon hdA (by omega) hss.2.2.2.2.2.2.2.2, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Int64.ofBitVec_toBitVec]
  · show reg st5.data .rsp = _
    rw [hreg5 (r := .rsp) (v := .ptr 0 2696) (by simp),
      show (Sym.ptr 0 2696 : Sym) = Sym.ptr 0 ((2696 : Nat) : Int) from rfl,
      eval_ptr (show (c.denv st4.data [] (Host.addrOf (k + 0)).toBitVec).regions[0]? = some c.frameReg from rfl)]
    show c.R - 8#64 + BitVec.ofNat 64 2696 = rspOf c.m0 + 8#64
    unfold Ctx.R
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    congr 1
  · rw [hwe]
    refine ⟨errAt_of_agree herr fun p hp ↦ hfx (r := (c.res, walkResBytes)) (by simp [Ctx.fixedRegs]) p hp,
      runTaken_of_agree hon.held.places fun p hp ↦ hfx (r := (c.ra, runBytes)) (by simp [Ctx.fixedRegs]) p hp,
      s.hm, s.mem, s.hk, s.ks.size, ?_,
      ProverX64V3Clmul.Hints.VecHdrAt.of_agree hon.held.lanes fun p hp ↦
        hfx (r := (c.la, 24)) (by simp [Ctx.fixedRegs]) p hp, rfl⟩
    have := D4.memFull hon hdA hnoErr
    rw [← hd5] at this
    exact this

end

#guard_axioms err_piece

end ProverX64V3Clmul.Execute.WalkMem
