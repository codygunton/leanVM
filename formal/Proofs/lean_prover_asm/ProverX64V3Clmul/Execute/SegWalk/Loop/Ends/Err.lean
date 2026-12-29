module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.Exit
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.ErrWalks
import Mathlib.Tactic.IntervalCases
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s error exit (x86-64): `Pieces.err`

From `ErrSt` (`.LBB520_1616`, 10251): the error is in the result; the exit frees, from the loop's
frame, each table of rows' chunks' buffers (through R15, `free`'s address) and its outer buffer
(the last table first), the bytecode counts' and the taken streams' buffers (the profile is
`None`), and returns. The blocks it frees, in order, are `errFree s`; the loop's other blocks are
the Keccak steps' (`s.lb`), and the segment's are untouched.

The objects at the end hold the `Run`'s placeholders (`Held.places`: no streams, no counts, six
empty tables, the profile `None`), the segment (its rows `0`, which `SegAt` does not read) and the
Keccak steps; `HeapLaws.heap_close` closes the heap, owning the segment's blocks and the steps'. The
memory at the end is the loop's, whose own cells the segment's pages still hold: a segment that
gives up leaves every own cell holding a cell.

- `group_run`: group `g` of the frees, from `DroppingH` with `preFree s g` given back to
  `preFree s (g + 1)`, by induction on the chunks left;
- `err_piece`: `Pieces.err`, given the heap's laws, under a run whose budget the callees' stack holds.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr tableNew TableMem)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.KeccakGkr (Frame InBlocks not_inRange_of_apart')
open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets callsTo cZ cT cDec cZ_eval cT_eval
  ofNat_eq_zero denv_meetsE leaf_pc cond1 cond2 wordAt_ofNat_zero not_mem_of_prefix NoX denv_load)

/-! ## The blocks the exit frees -/

@[expose] public section

/-- Group `g`'s table of rows: `5 - g`. -/
def grpT (g : Nat) : Nat := 5 - g

/-- A table's blocks in the order its drop frees them: the chunks', then the outer `Vec`'s. -/
def rowFree (t : Nat) (x : RowTable) : List Region :=
  x.chunks.flatMap (·.1.block (rowBytes t)) ++ x.outer.block 24

/-- Group `g`'s blocks. -/
def grpFree (s : LS) (g : Nat) : List Region := rowFree (grpT g) (s.rs (grpT g))

/-- The first `g` groups' blocks. -/
def preFree (s : LS) (g : Nat) : List Region := (List.range g).flatMap (grpFree s)

/-- **The blocks the error exit frees**, in order: the six groups', the bytecode counts', the
taken streams'. -/
def errFree (s : LS) : List Region := preFree s 6 ++ s.hc.block 4 ++ s.hs.block 40

/-- A free of a `Vec`'s buffer if its capacity (slot `o`) is not `0`, the pointer at slot `p`. -/
def optSp (o p nxt : Nat) : List LSpec :=
  [⟨[(cZ (.load 0 (o + 8) 8), true)], .at nxt, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cZ (.load 0 (o + 8) 8), false)], .callAt (.load 1 0 8) nxt, [⟨0, 0, 8, .retAddr⟩],
      [(.rsp, .ptr 0 0), (.rdi, .load 0 (p + 8) 8)]⟩]

end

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

theorem countsSp_eq : countsSp = optSp 1336 1112 10415 := rfl
theorem streamsSp_eq : streamsSp = optSp 1344 824 10421 := rfl

theorem errSlot_eq : ∀ g < 6, errSlot g = rowsOff (grpT g) + 8 := by decide

/-- **The error exit's blocks**: without repeats, the loop's, and the loop's others are the Keccak
steps'. -/
theorem errFree_facts [Kraken.Labels] {c : Ctx} {s : LS} {d : DataMem} (H : Held c s d) :
    (errFree s).Nodup ∧ (∀ x ∈ errFree s, x ∈ s.blocks) ∧
      ∀ b, b ∈ s.lb ↔ b ∈ s.blocks ∧ b ∉ errFree s := by
  have hP : List.Perm (errFree s) (rowBlocks s.rs ++ s.hc.block 4 ++ s.hs.block 40) := by
    rw [List.perm_iff_count]
    intro x
    simp [errFree, preFree, grpFree, grpT, rowFree, rowBlocks, RowTable.blocks, List.range_succ,
      List.count_append, List.count_flatMap]
    omega
  have hQ : List.Perm s.blocks ((rowBlocks s.rs ++ s.hc.block 4 ++ s.hs.block 40) ++ s.lb) := by
    rw [List.perm_iff_count]
    intro x
    simp only [LS.blocks, List.count_append]
    omega
  have hnd : s.blocks.Nodup :=
    Ends.nodup_of_apart (List.pairwise_append.mp H.disj.2).2.1 H.pos
  have hn : ((rowBlocks s.rs ++ s.hc.block 4 ++ s.hs.block 40) ++ s.lb).Nodup := hQ.nodup_iff.mp hnd
  refine ⟨hP.nodup_iff.mpr (hn.sublist (List.sublist_append_left _ _)),
    fun x hx ↦ hQ.mem_iff.mpr (List.mem_append_left _ (hP.mem_iff.mp hx)), fun b ↦ ⟨fun hb ↦
      ⟨hQ.mem_iff.mpr (List.mem_append_right _ hb), fun hf ↦
        List.disjoint_of_nodup_append hn (hP.mem_iff.mp hf) hb⟩, fun ⟨hb, hf⟩ ↦ ?_⟩⟩
  rcases List.mem_append.mp (hQ.mem_iff.mp hb) with h | h
  · exact absurd (hP.mem_iff.mpr h) hf
  · exact h

end

/-! ## A group -/

public section
variable [Host] {k : Nat} {c : Ctx} {s : LS} {me : MachineData} {E : RunCfg}

/-- `free`'s address. -/
abbrev freeAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! "free").toBitVec

/-- **Group `g` of the frees**, from its head to the next, its blocks given back, R15 `free`'s
address throughout. -/
theorem group_run (hpl : NativeRustcX64.Placed SegmentsSegment.code k) (hX : ExitIn E c s me) {g : Nat} (hg : g < 6) {σ' : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + errH g)) (hr15 : reg st.data .r15 = freeAddr)
    (D : DroppingH c s NoX me (preFree s g) σ' st.data) {Q : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + errN g) → reg st'.data .r15 = freeAddr →
      DroppingH c s NoX me (preFree s (g + 1)) σ'' st'.data → Eventually E.tr Q st') :
    Eventually E.tr Q st := by
  have hon := hX.on
  obtain ⟨hF, hFs, -⟩ := errFree_facts hon.held
  have GW := groupWalks g hg
  have B := hon.base
  have hF8 : frameRegBytes = 2808 := rfl
  have hP6 : preFree s 6 <+: errFree s := (List.prefix_append _ _).trans (List.prefix_append _ _)
  have hpre : ∀ e, e <+: grpFree s g → preFree s g ++ e <+: errFree s := fun e he ↦
    ((List.prefix_append_right_inj _).mpr he).trans
      ((preFree_succ s g ▸ preFree_prefix s (by omega : g + 1 ≤ 6)).trans hP6)
  have hmemF : ∀ e, e <+: errFree s → ∀ y ∈ e, y ∈ s.blocks := fun e he y hy ↦ hFs y (he.subset hy)
  set t := grpT g with htdef
  have ht : t < 6 := by simp only [htdef, grpT]; omega
  set x := s.rs t with hx
  set sz := rowBytes t with hsz
  have hgf : grpFree s g = x.chunks.flatMap (·.1.block sz) ++ x.outer.block 24 := rfl
  -- The table's words in the frame, and its chunks' headers.
  have hrow : RowTableAt me.dmem (c.R + BitVec.ofNat 64 (rowsOff t)) x := (hon.held.rows.tables t ht).toRowTableAt
  have hslot : errSlot g = rowsOff t + 8 := errSlot_eq g hg
  have hro : rowsOff t + 32 ≤ 1456 := by
    have : ∀ t < 6, rowsOff t + 32 ≤ 1456 := by decide
    exact this t ht
  have wcap : WordAt me.dmem (c.R + BitVec.ofNat 64 (rowsOff t)) 8 x.outer.cap.toNat := hrow.outer.1
  have wptr : WordAt me.dmem (c.R + BitVec.ofNat 64 (rowsOff t + 8)) 8 x.outer.ptr.toNat := by
    rw [← add_ofNat]; exact hrow.outer.2.1
  have wlen : WordAt me.dmem (c.R + BitVec.ofNat 64 (rowsOff t + 16)) 8 x.chunks.length := by
    rw [← add_ofNat]; exact hrow.outer.2.2.1
  have hlencap : x.chunks.length ≤ x.outer.cap.toNat := hrow.outer.2.2.2
  -- The outer `Vec`'s block.
  set ob : Region := (x.outer.ptr, 24 * x.outer.cap.toNat) with hob
  have hobg : x.outer.cap ≠ 0 → x.outer.block 24 = [ob] := fun hc ↦ by
    simp only [VecHdr.block, hc, ite_false, hob]
  -- **The outer free**, from `errO g`.
  have hout : ∀ (st : MachineState) σ'', st.pc = Host.addrOf (k + errO g) →
      reg st.data .r15 = freeAddr →
      DroppingH c s NoX me (preFree s g ++ x.chunks.flatMap (·.1.block sz)) σ'' st.data →
      reg st.data .rbx = x.outer.ptr → Eventually E.tr Q st := by
    intro st σ'' hpc hr15 D hrbx
    have hd : ∀ y ∈ preFree s g ++ x.chunks.flatMap (·.1.block sz), y ∈ s.blocks :=
      hmemF _ (hpre _ (by rw [hgf]; exact List.prefix_append _ _))
    have hwf := D.wf B hd (ex := []) (ret := (Host.addrOf (k + errN g)).toBitVec) (by simp) (by simp)
    have hm := D.dmatch (F := frameRegBytes) (ret := (Host.addrOf (k + errN g)).toBitVec) (ws := [])
      (by simp)
    have hcap := D.load_slot B hd (o := rowsOff t) (by omega) wcap
      (ex := []) (ret := (Host.addrOf (k + errN g)).toBitVec)
    rw [← hslot] at hcap
    refine denv_meetsE hX.ok hX.frame hpl GW.outer (by simp) (by simp) hwf rfl (by simp [callsTo, outerSp]) hpc hm
      fun sp hsp lf st' his hl ↦ ?_
    obtain ⟨hm', hc, hst⟩ := hl
    have hr15' : (.r15, .reg .r15) ∈ sp.regs → reg st'.data .r15 = freeAddr := fun hm15 ↦
      (his.reg hm' hm15).trans hr15
    simp only [outerSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl
    · have hc' := cond1 his hc rfl
      rw [cZ_eval, hcap, decide_eq_true_iff, wordAt_ofNat_zero wcap] at hc'
      have hc0 : x.outer.cap = 0 := BitVec.eq_of_toNat_eq (by simpa using hc')
      refine cont st' σ'' (leaf_pc his rfl hst) (hr15' (by simp)) ?_
      rw [preFree_succ, hgf, show x.outer.block 24 = [] by simp [VecHdr.block, hc0], List.append_nil]
      exact D.of_leaf hwf his hm' rfl (by simp)
    · have hc' := cond1 his hc rfl
      rw [cZ_eval, hcap, decide_eq_false_iff_not, wordAt_ofNat_zero wcap] at hc'
      have hc0 : x.outer.cap ≠ 0 := fun e ↦ hc' (by rw [e]; rfl)
      have hblk := hobg hc0
      have hobm : ob ∈ s.blocks := hmemF _ (hpre _ (List.prefix_refl _)) ob
        (by rw [hgf, hblk]; simp)
      have hobd : ob ∉ preFree s g ++ x.chunks.flatMap (·.1.block sz) :=
        not_mem_of_prefix hF (e := [ob]) (by
          rw [List.append_assoc, ← hblk, ← hgf]; exact hpre _ (List.prefix_refl _)) (by simp)
      refine D.free_leafE hX.ok hX.rt hX.budget hX.stk B hd hwf ⟨hm', hc, hst⟩ his.2.1 D.free_got his.2.2.1
        (his.2.2.2 (.rsp, .ptr 0 0) (by simp)) (his.2.2.2 (.rdi, .reg .rbx) (by simp))
        (x := .reg .rbx) (b := ob) hrbx hobm
        (by rw [D.live]; exact KeccakGkr.mem_eraseAll (hon.held.live ob hobm).1 hobd) (hX.thaw D.toDropping hd hobm)
        fun st2 σ2 hpc2 D2 hsv ↦ cont st2 σ2 hpc2 ((hsv .r15 rfl).trans (hr15' (by simp))) ?_
      rw [preFree_succ, hgf, hblk, ← List.append_assoc]
      exact D2
  -- **A chunk's free**, from the body at `errB g` to the step at `errI g`.
  have hstep : ∀ i (st : MachineState) σ'', i < x.chunks.length →
      st.pc = Host.addrOf (k + errB g) → reg st.data .r15 = freeAddr →
      DroppingH c s NoX me (preFree s g ++ (x.chunks.take i).flatMap (·.1.block sz)) σ'' st.data →
      reg st.data .r12 = x.outer.ptr + BitVec.ofNat 64 (24 * i) + 8#64 →
      (∀ st' σ''', st'.pc = Host.addrOf (k + errI g) → reg st'.data .r15 = freeAddr →
        DroppingH c s NoX me (preFree s g ++ (x.chunks.take (i + 1)).flatMap (·.1.block sz)) σ'''
          st'.data →
        reg st'.data .rbx = reg st.data .rbx → reg st'.data .r14 = reg st.data .r14 →
        reg st'.data .r12 = reg st.data .r12 → Eventually E.tr Q st') →
      Eventually E.tr Q st := by
    intro i st σ'' hi hpc hr15 D hr12 k'
    have wc := (hrow.chunks i hi).1
    have wp := (hrow.chunks i hi).2.1
    have hcapc : x.chunks[i].1.cap.toNat = chunkRows := hrow.caps i hi
    set hdr := x.outer.ptr + BitVec.ofNat 64 (24 * i) with hhdr
    set ch := x.chunks[i] with hchd
    have h00 : (0 : BitVec 64).toNat = 0 := rfl
    have hc0 : x.outer.cap ≠ 0 := fun e ↦ by
      have h1 : x.chunks.length ≤ (0 : BitVec 64).toNat := by rw [← e]; exact hlencap
      rw [h00] at h1; omega
    have hblk := hobg hc0
    have hsplit : x.chunks.take (i + 1) = x.chunks.take i ++ [ch] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
    have hchc : ch.1.cap ≠ 0 := fun e ↦ by
      have h1 := hcapc; rw [e, h00] at h1; exact absurd h1 (by decide)
    have hchb : ch.1.block sz = [(ch.1.ptr, sz * ch.1.cap.toNat)] := by
      simp only [VecHdr.block, hchc, ite_false]
    have hcf : x.chunks.flatMap (·.1.block sz) = (x.chunks.take (i + 1)).flatMap (·.1.block sz) ++
        (x.chunks.drop (i + 1)).flatMap (·.1.block sz) := by
      rw [← List.flatMap_append, List.take_append_drop]
    have hgrp : grpFree s g = (x.chunks.take i).flatMap (·.1.block sz) ++
        (ch.1.block sz ++ ((x.chunks.drop (i + 1)).flatMap (·.1.block sz) ++ x.outer.block 24)) := by
      rw [hgf, hcf, hsplit]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc]
    have hpg : preFree s g ++ (x.chunks.take i).flatMap (·.1.block sz) ++
        (ch.1.block sz ++ ((x.chunks.drop (i + 1)).flatMap (·.1.block sz) ++ x.outer.block 24)) <+:
        errFree s := by
      rw [List.append_assoc, ← hgrp]; exact hpre _ (List.prefix_refl _)
    have hd : ∀ y ∈ preFree s g ++ (x.chunks.take i).flatMap (·.1.block sz), y ∈ s.blocks :=
      hmemF _ ((List.prefix_append _ _).trans hpg)
    have hobm : ob ∈ s.blocks := hmemF _ hpg ob (by rw [hblk]; simp)
    have hobd : ob ∉ preFree s g ++ (x.chunks.take i).flatMap (·.1.block sz) :=
      not_mem_of_prefix hF hpg (by rw [hblk]; simp)
    set b : Region := (ch.1.ptr, sz * ch.1.cap.toNat) with hbd
    have hbm : b ∈ s.blocks := hmemF _ hpg b (by rw [hchb]; simp)
    have hbnd : b ∉ preFree s g ++ (x.chunks.take i).flatMap (·.1.block sz) :=
      not_mem_of_prefix hF hpg (by rw [hchb]; simp)
    -- The chunk's header, in the outer block.
    obtain ⟨-, hmapo, hnwo⟩ := hon.held.live ob hobm
    have hin : ∀ u < 16, InRange ob.1 ob.2 (hdr + BitVec.ofNat 64 u) := fun u hu ↦
      ProverX64V3Clmul.Hints.inRange_off (by show 24 * i + u < 24 * x.outer.cap.toNat; omega)
    have hkeep : ∀ u < 16, st.data.dmem.get? (hdr + BitVec.ofNat 64 u) =
        me.dmem.get? (hdr + BitVec.ofNat 64 u) := fun u hu ↦
      D.block_eq B hd hobm hobd (hin u hu) id
    have wc' : WordAt st.data.dmem hdr 8 ch.1.cap.toNat := wc.of_agree fun u hu ↦ hkeep u (by omega)
    have wp' : WordAt st.data.dmem (hdr + 8#64) 8 ch.1.ptr.toNat := wp.of_agree fun u hu ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkeep _ (by omega)
    have hnwo' : x.outer.ptr.toNat + 24 * x.outer.cap.toNat ≤ 2 ^ 64 := hnwo
    have hhdrN : hdr.toNat = x.outer.ptr.toNat + 24 * i :=
      KeccakGkr.toNat_add_of_lt (by omega)
    have hap := B.frame ob hobm
    have hwf := D.wf B hd (ex := [(hdr, 16)]) (ret := (Host.addrOf (k + errR g)).toBitVec)
      (by simp) fun e he ↦ by
        simp only [List.mem_singleton] at he
        subst he
        refine ⟨fun u hu ↦ ?_, ?_, ?_⟩
        · rw [hkeep u hu]
          have := hmapo _ (hin u hu)
          rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this
        · show hdr.toNat + 16 ≤ 2 ^ 64
          omega
        · show Apart (c.R - 8#64) frameRegBytes hdr 16
          unfold Apart at hap ⊢
          rw [hhdrN]
          have : ob.1.toNat = x.outer.ptr.toNat := rfl
          have : ob.2 = 24 * x.outer.cap.toNat := rfl
          omega
    have hm := D.cmatch (F := frameRegBytes) (ret := (Host.addrOf (k + errR g)).toBitVec) hr12
    have hb2 : (Ends.denv frameRegBytes c.R st.data [(hdr, 16)] (Host.addrOf (k + errR g)).toBitVec).regions[2]? =
        some (hdr, 16) := rfl
    have hcapE := denv_load (Env.base_eq hb2) (o := 0)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact wc')
    have hptrE := denv_load (Env.base_eq hb2) (o := 8) wp'
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hptrE
    refine denv_meetsE hX.ok hX.frame hpl GW.body (by simp) (fun e he q hq ↦ ?_) hwf rfl (by simp [callsTo, bodySp]) hpc hm
      fun sp hsp lf st' his hl ↦ ?_
    · rw [List.mem_singleton.1 he] at hq
      exact ((hX.has D.toDropping hd hobm hobd).at_range (by
        have h1 : InRange (x.outer.ptr + BitVec.ofNat 64 (24 * i)) 16 q := hq
        exact ProverX64V3Clmul.Hints.inRange_sub (by show 24 * i + 16 ≤ 24 * x.outer.cap.toNat; omega) h1)).1
    obtain ⟨hm', hc, hst⟩ := hl
    have hcap0 : ¬ (cZ (.load 2 0 8)).eval
        (Ends.denv frameRegBytes c.R st.data [(hdr, 16)] (Host.addrOf (k + errR g)).toBitVec) = true := by
      rw [cZ_eval, hcapE, decide_eq_true_iff, wordAt_ofNat_zero wc', hcapc]; decide
    simp only [bodySp, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl
    · exact absurd (cond1 his hc rfl) hcap0
    · refine D.free_leafE hX.ok hX.rt hX.budget hX.stk B hd hwf ⟨hm', hc, hst⟩ his.2.1
        ((his.reg hm' (r := .r15) (v := .reg .r15) (by simp)).symm.trans ?_) his.2.2.1
        (his.2.2.2 (.rsp, .ptr 0 0) (by simp)) (his.2.2.2 (.rdi, .load 2 8 8) (by simp))
        (b := b) hptrE hbm
        (by rw [D.live]; exact KeccakGkr.mem_eraseAll (hon.held.live b hbm).1 hbnd) (hX.thaw D.toDropping hd hbm)
        fun st2 σ2 hpc2 D2 hsv ↦ ?_
      · exact (his.reg hm' (r := .r15) (v := .reg .r15) (by simp)).trans hr15
      have hr15' : reg st2.data .r15 = freeAddr := (hsv .r15 rfl).trans
        ((his.reg hm' (r := .r15) (v := .reg .r15) (by simp)).trans hr15)
      have D2' : DroppingH c s NoX me (preFree s g ++ (x.chunks.take (i + 1)).flatMap (·.1.block sz))
          σ2 st2.data := by
        rw [hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hchb,
          ← List.append_assoc]
        exact D2
      have hrbx2 : reg st2.data .rbx = reg st.data .rbx :=
        (hsv .rbx rfl).trans (his.reg hm' (r := .rbx) (v := .reg .rbx) (by simp))
      have hr142 : reg st2.data .r14 = reg st.data .r14 :=
        (hsv .r14 rfl).trans (his.reg hm' (r := .r14) (v := .reg .r14) (by simp))
      have hr122 : reg st2.data .r12 = reg st.data .r12 := by
        refine (hsv .r12 rfl).trans ((his.reg hm' (v := .ptr 2 8) (by simp)).trans ?_)
        rw [hr12, show (Sym.ptr 2 8 : Sym) = Sym.ptr 2 ((8 : Nat) : Int) from rfl, eval_ptr hb2]
      -- the return, to the step
      have hd2 : ∀ y ∈ preFree s g ++ (x.chunks.take (i + 1)).flatMap (·.1.block sz), y ∈ s.blocks :=
        hmemF _ (hpre _ (by
          rw [hgf]
          exact List.prefix_append_of_prefix (by
            conv_rhs => rw [← List.take_append_drop (i + 1) x.chunks]
            rw [List.flatMap_append]; exact List.prefix_append _ _)))
      have hwf2 := D2'.wf B hd2 (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec) (by simp) (by simp)
      have hm2 := D2'.dmatch (F := frameRegBytes) (ret := (Host.addrOf (k + 0)).toBitVec) (ws := [])
        (by simp)
      refine denv_meetsE hX.ok hX.frame hpl GW.ret (by simp) (by simp) hwf2 rfl (by simp [callsTo, retSp]) hpc2 hm2
        fun sp' hsp' lf' st3 his' hl' ↦ ?_
      obtain ⟨hm3, -, hst3⟩ := hl'
      simp only [retSp, List.mem_cons, List.not_mem_nil, or_false] at hsp'
      subst hsp'
      exact k' st3 σ2 (leaf_pc his' rfl hst3)
        ((his'.reg hm3 (r := .r15) (v := .reg .r15) (by simp)).trans hr15')
        (D2'.of_leaf hwf2 his' hm3 rfl (by simp))
        (((his'.reg hm3 (r := .rbx) (v := .reg .rbx) (by simp))).trans hrbx2)
        (((his'.reg hm3 (r := .r14) (v := .reg .r14) (by simp))).trans hr142)
        (((his'.reg hm3 (r := .r12) (v := .reg .r12) (by simp))).trans hr122)
  -- **The step to the next chunk**, from `errI g`.
  have hinc : ∀ i (st : MachineState) σ'', i < x.chunks.length →
      st.pc = Host.addrOf (k + errI g) → reg st.data .r15 = freeAddr →
      DroppingH c s NoX me (preFree s g ++ (x.chunks.take (i + 1)).flatMap (·.1.block sz)) σ''
        st.data →
      reg st.data .rbx = x.outer.ptr → reg st.data .r14 = BitVec.ofNat 64 (x.chunks.length - i) →
      reg st.data .r12 = x.outer.ptr + BitVec.ofNat 64 (24 * i) + 8#64 →
      (i + 1 < x.chunks.length → ∀ st' σ''', st'.pc = Host.addrOf (k + errB g) →
        reg st'.data .r15 = freeAddr →
        DroppingH c s NoX me (preFree s g ++ (x.chunks.take (i + 1)).flatMap (·.1.block sz)) σ'''
          st'.data →
        reg st'.data .rbx = x.outer.ptr →
        reg st'.data .r14 = BitVec.ofNat 64 (x.chunks.length - (i + 1)) →
        reg st'.data .r12 = x.outer.ptr + BitVec.ofNat 64 (24 * (i + 1)) + 8#64 →
        Eventually E.tr Q st') →
      Eventually E.tr Q st := by
    intro i st σ'' hi hpc hr15 D hrbx hr14 hr12 k'
    have hd : ∀ y ∈ preFree s g ++ (x.chunks.take (i + 1)).flatMap (·.1.block sz), y ∈ s.blocks :=
      hmemF _ (hpre _ (by
        rw [hgf]
        exact List.prefix_append_of_prefix (by
          conv_rhs => rw [← List.take_append_drop (i + 1) x.chunks]
          rw [List.flatMap_append]; exact List.prefix_append _ _)))
    have hwf := D.wf B hd (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec) (by simp) (by simp)
    have hm := D.dmatch (F := frameRegBytes) (ret := (Host.addrOf (k + 0)).toBitVec) (ws := [])
      (by simp)
    have hlt : x.chunks.length < 2 ^ 64 := by
      have := LoopEnv.lt_of_wordAt wlen; simpa using this
    have hr14E : (Sym.bin .sub .W64 (.reg .r14) (.lit 1)).eval
        (Ends.denv frameRegBytes c.R st.data [] (Host.addrOf (k + 0)).toBitVec) =
        BitVec.ofNat 64 (x.chunks.length - (i + 1)) := by
      show BinOp.apply .sub .W64 (reg st.data .r14) (BitVec.ofNat 64 1) = _
      rw [hr14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [eq_comm, BitVec.eq_sub_iff_add_eq, ← BitVec.ofNat_add]
      congr 1
      omega
    have hr12E : (Sym.bin .add .W64 (.lit 24) (.reg .r12)).eval
        (Ends.denv frameRegBytes c.R st.data [] (Host.addrOf (k + 0)).toBitVec) =
        x.outer.ptr + BitVec.ofNat 64 (24 * (i + 1)) + 8#64 := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .r12) = _
      rw [hr12]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_succ, BitVec.ofNat_add]
      abel
    refine denv_meetsE hX.ok hX.frame hpl GW.inc (by simp) (by simp) hwf rfl (by simp [callsTo, incSp]) hpc hm
      fun sp hsp lf st' his hl ↦ ?_
    obtain ⟨hm', hc, hst⟩ := hl
    simp only [incSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl <;>
    have hrbx' : reg st'.data .rbx = x.outer.ptr :=
      (his.reg hm' (r := .rbx) (v := .reg .rbx) (by simp)).trans hrbx <;>
    have hr15' : reg st'.data .r15 = freeAddr :=
      (his.reg hm' (r := .r15) (v := .reg .r15) (by simp)).trans hr15
    · have hc' := cond1 his hc rfl
      rw [cDec, cZ_eval, hr14E, decide_eq_true_iff, ofNat_eq_zero (by omega)] at hc'
      refine hout st' σ'' (leaf_pc his rfl hst) hr15' ?_ hrbx'
      rw [← List.take_of_length_le (l := x.chunks) (i := i + 1) (by omega)]
      exact D.of_leaf hwf his hm' rfl (by simp)
    · have hc' := cond1 his hc rfl
      rw [cDec, cZ_eval, hr14E, decide_eq_false_iff_not, ofNat_eq_zero (by omega)] at hc'
      exact k' (by omega) st' σ'' (leaf_pc his rfl hst) hr15' (D.of_leaf hwf his hm' rfl (by simp))
        hrbx' ((his.reg hm' (by simp)).trans hr14E) ((his.reg hm' (by simp)).trans hr12E)
  -- **The chunks' loop**, by induction on the chunks left.
  have hloop : ∀ f i (st : MachineState) σ'', i + f + 1 = x.chunks.length →
      st.pc = Host.addrOf (k + errB g) → reg st.data .r15 = freeAddr →
      DroppingH c s NoX me (preFree s g ++ (x.chunks.take i).flatMap (·.1.block sz)) σ'' st.data →
      reg st.data .rbx = x.outer.ptr → reg st.data .r14 = BitVec.ofNat 64 (x.chunks.length - i) →
      reg st.data .r12 = x.outer.ptr + BitVec.ofNat 64 (24 * i) + 8#64 →
      Eventually E.tr Q st := by
    intro f
    induction f with
    | zero =>
      intro i st σ'' hf hpc hr15 D hrbx hr14 hr12
      exact hstep i st σ'' (by omega) hpc hr15 D hr12 fun st' σ''' hpc' hr15' D' e1 e2 e3 ↦
        hinc i st' σ''' (by omega) hpc' hr15' D' (e1.trans hrbx) (e2.trans hr14) (e3.trans hr12)
          fun h1 ↦ absurd h1 (by omega)
    | succ f ih =>
      intro i st σ'' hf hpc hr15 D hrbx hr14 hr12
      exact hstep i st σ'' (by omega) hpc hr15 D hr12 fun st' σ''' hpc' hr15' D' e1 e2 e3 ↦
        hinc i st' σ''' (by omega) hpc' hr15' D' (e1.trans hrbx) (e2.trans hr14) (e3.trans hr12)
          fun _ st'' σ4 hpc'' hr15'' D'' r1 r2 r3 ↦ ih (i + 1) st'' σ4 (by omega) hpc'' hr15'' D'' r1 r2 r3
  -- **The head.**
  have hd0 : ∀ y ∈ preFree s g, y ∈ s.blocks :=
    hmemF _ ((List.prefix_append _ _).trans (hpre _ (List.prefix_refl _)))
  have hwf := D.wf B hd0 (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec) (by simp) (by simp)
  have hm := D.dmatch (F := frameRegBytes) (ret := (Host.addrOf (k + 0)).toBitVec) (ws := [])
    (by simp)
  have hlen := D.load_slot B hd0 (o := rowsOff t + 16) (by omega) wlen
    (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec)
  have hptr := D.load_slot B hd0 (o := rowsOff t + 8) (by omega) wptr
    (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec)
  rw [show rowsOff t + 16 + 8 = errSlot g + 16 by omega] at hlen
  rw [show rowsOff t + 8 + 8 = errSlot g + 8 by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hptr
  refine denv_meetsE hX.ok hX.frame hpl GW.head (by simp) (by simp) hwf rfl (by simp [callsTo, headSp]) hpc hm
    fun sp hsp lf st' his hl ↦ ?_
  obtain ⟨hm', hc, hst⟩ := hl
  simp only [headSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl <;>
  have hr15' : reg st'.data .r15 = freeAddr :=
    (his.reg hm' (r := .r15) (v := .reg .r15) (by simp)).trans hr15
  · have hc' := cond1 his hc rfl
    rw [cT_eval, hlen, decide_eq_true_iff, wordAt_ofNat_zero wlen] at hc'
    have hnil : x.chunks = [] := List.eq_nil_of_length_eq_zero hc'
    refine hout st' σ' (leaf_pc his rfl hst) hr15' ?_ ((his.reg hm' (by simp)).trans hptr)
    rw [hnil, List.flatMap_nil, List.append_nil]
    exact D.of_leaf hwf his hm' rfl (by simp)
  · have hc' := cond1 his hc rfl
    rw [cT_eval, hlen, decide_eq_false_iff_not, wordAt_ofNat_zero wlen] at hc'
    refine hloop (x.chunks.length - 1) 0 st' σ' (by omega) (leaf_pc his rfl hst) hr15' ?_
      ((his.reg hm' (by simp)).trans hptr) ((his.reg hm' (by simp)).trans hlen) ?_
    · rw [List.take_zero, List.flatMap_nil, List.append_nil]
      exact D.of_leaf hwf his hm' rfl (by simp)
    · rw [his.reg hm' (v := .bin .add .W64 (.load 0 (errSlot g + 8) 8) (.lit 8)) (by simp)]
      show BinOp.apply .add .W64 ((Sym.load 0 (errSlot g + 8) 8).eval _) (BitVec.ofNat 64 8) = _
      rw [hptr]
      simp [BinOp.apply, ext, low]

end

/-! ## The tail and the end -/

public section

theorem errN_succ (g : Nat) : errN g = errH (g + 1) := by unfold errN errH; omega

/-- The `Run`'s placeholder `RowSet` and the steps' blocks: the objects' blocks after the error
exit. -/
theorem heapBlocks_empty (h : SegHdrs) (lb : List Region) :
    heapBlocks ⟨0#64, 8#64⟩ ⟨0#64, 4#64⟩ h (fun _ ↦ emptyRowTable) lb = h.blocks ++ lb := by
  simp [heapBlocks, VecHdr.block, rowBlocks, RowTable.blocks, emptyRowTable]

variable [Host] {k : Nat} {c : Ctx} {s : LS} {me : MachineData} {E : RunCfg}

/-- **A tail free**: the `Vec` `v` (capacity at slot `o`, pointer at `p`) freed if it owns a block,
the next of the exit's blocks. -/
theorem tail_free (hpl : NativeRustcX64.Placed SegmentsSegment.code k) (hX : ExitIn E c s me) {i nxt o p : Nat} {v : VecHdr} {size : Nat}
    (hw : ∃ lv, run SegmentsSegment.code exJt [nxt] i errS = some lv ∧
      meets lv (optSp o p nxt) = true)
    (ho : o + 16 ≤ 2808) (hp : p + 16 ≤ 2808)
    (wo : WordAt me.dmem (c.slot o) 8 v.cap.toNat) (wp : WordAt me.dmem (c.slot p) 8 v.ptr.toNat)
    {d : List Region} (hpre : d ++ v.block size <+: errFree s) {σ' : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (D : DroppingH c s NoX me d σ' st.data)
    {Q : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + nxt) →
      DroppingH c s NoX me (d ++ v.block size) σ'' st'.data → Eventually E.tr Q st') :
    Eventually E.tr Q st := by
  have hon := hX.on
  obtain ⟨hF, hFs, -⟩ := errFree_facts hon.held
  have B := hon.base
  have hF8 : frameRegBytes = 2808 := rfl
  have hd : ∀ x ∈ d, x ∈ s.blocks := fun x hx ↦ hFs x (hpre.subset (List.mem_append_left _ hx))
  have hwf := D.wf B hd (ex := []) (ret := (Host.addrOf (k + nxt)).toBitVec) (by simp) (by simp)
  have hm := D.dmatch (F := frameRegBytes) (ret := (Host.addrOf (k + nxt)).toBitVec) (ws := [])
    (by simp)
  have hcap := D.load_slot B hd (by omega) wo (ex := []) (ret := (Host.addrOf (k + nxt)).toBitVec)
  have hptr := D.load_slot B hd (by omega) wp (ex := []) (ret := (Host.addrOf (k + nxt)).toBitVec)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hptr
  refine denv_meetsE hX.ok hX.frame hpl hw (by simp) (by simp) hwf rfl (by simp [callsTo, optSp]) hpc hm fun sp hsp lf st' his hl ↦ ?_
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
    refine D.free_leafE hX.ok hX.rt hX.budget hX.stk B hd hwf ⟨hm', hc, hst⟩ his.2.1 D.free_got his.2.2.1
      (his.2.2.2 (.rsp, .ptr 0 0) (by simp)) (his.2.2.2 (.rdi, .load 0 (p + 8) 8) (by simp))
      hptr hbm (by rw [D.live]; exact KeccakGkr.mem_eraseAll (hon.held.live _ hbm).1 hbd) (hX.thaw D.toDropping hd hbm)
      fun st'' σ''' hpc'' D'' _ ↦ cont st'' σ''' hpc'' (by rw [hblk]; exact D'')

/-- **The six groups**, from group `g`'s head. -/
theorem groups_run (hpl : NativeRustcX64.Placed SegmentsSegment.code k) (hX : ExitIn E c s me) {Q : MachineState → Prop} :
    ∀ f g (st : MachineState) σ', g + f = 6 → st.pc = Host.addrOf (k + errH g) →
      reg st.data .r15 = freeAddr → DroppingH c s NoX me (preFree s g) σ' st.data →
      (∀ st' σ'', st'.pc = Host.addrOf (k + 10401) →
        DroppingH c s NoX me (preFree s 6) σ'' st'.data → Eventually E.tr Q st') →
      Eventually E.tr Q st := by
  intro f
  induction f with
  | zero =>
    intro g st σ' hg hpc _ D cont
    obtain rfl : g = 6 := by omega
    exact cont st σ' hpc D
  | succ f ih =>
    intro g st σ' hg hpc hr15 D cont
    exact group_run hpl hX (by omega) hpc hr15 D fun st' σ'' hpc' hr15' D' ↦
      ih (g + 1) st' σ'' (by omega) (errN_succ g ▸ hpc') hr15' D' cont

end

/-! ## `Pieces.err` -/

public section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {E : RunCfg}

/-- **The error exit from 10251**: the run's taken parts and rows freed, returned in
`SegWalkPost`'s error branch, the objects the loop's memory (whose own cells the pages hold), the
`Run`'s placeholders, the segment and the steps. -/
theorem err_main (hpl : NativeRustcX64.Placed SegmentsSegment.code k) (hlaws : HeapLaws c.K c.LK)
    (hE : E.Ok) (hb : E.rt.budget ≤ c.hS) (hCI : CallIn E c a) {st : MachineState} (h : ErrSt k c a st) :
    Eventually E.tr (fun st ↦ Ret c a st ∨ E.Stp st) st := by
  obtain ⟨hpc, s, eb, hon, acc, herr, ⟨e, hwe⟩, heb, hownS⟩ := h
  have hX := hCI.exitIn hE hb hon acc
  obtain ⟨hF, hFs, hlb⟩ := errFree_facts hon.held
  have B := hon.base
  have hF8 : frameRegBytes = 2808 := rfl
  have hP6 : preFree s 6 <+: errFree s := (List.prefix_append _ _).trans (List.prefix_append _ _)
  have hss := hon.slots
  refine groups_run hpl hX 6 0 st s.σ rfl hpc hon.r15 B.droppingH fun st1 σ1 hpc1 D1 ↦ ?_
  -- The profile: `None`, nothing freed.
  have hd6 : ∀ x ∈ preFree s 6, x ∈ s.blocks := fun x hx ↦ hFs x (hP6.subset hx)
  have hwf1 := D1.wf B hd6 (ex := []) (ret := (Host.addrOf (k + 10409)).toBitVec) (by simp) (by simp)
  have hm1 := D1.dmatch (F := frameRegBytes) (ret := (Host.addrOf (k + 10409)).toBitVec) (ws := [])
    (by simp)
  have hprof := D1.load_slot B hd6 (o := 1120) (n := 8) (v := 2 ^ 64 - 1) (by omega)
    (hon.slot (w := (1120, 8, 2 ^ 64 - 1)) (by simp [slotWords]))
    (ex := []) (ret := (Host.addrOf (k + 10409)).toBitVec)
  refine denv_meetsE hX.ok hX.frame hpl profWalk (by simp) (by simp) hwf1 rfl (by simp [callsTo, profSp]) hpc1 hm1
    fun sp hsp lf st2 his hl ↦ ?_
  obtain ⟨hm2, hc2, hst2⟩ := hl
  have hP : cProf.eval (Ends.denv frameRegBytes c.R st1.data [] (Host.addrOf (k + 10409)).toBitVec) =
      true := by
    simp only [cProf, SBool.eval, Sym.eval]
    rw [show (Ends.denv frameRegBytes c.R st1.data [] (Host.addrOf (k + 10409)).toBitVec).load 0
      1128 8 = BitVec.ofNat 64 (2 ^ 64 - 1) from hprof]
    decide
  simp only [profSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  swap
  · exact absurd ((cond1 his hc2 rfl).symm.trans hP) (by decide)
  have D2 := D1.of_leaf hwf1 his hm2 rfl (by simp)
  -- The bytecode counts, then the taken streams.
  have hpreC : preFree s 6 ++ s.hc.block 4 <+: errFree s := List.prefix_append _ _
  refine tail_free (size := 4) hpl hX (countsSp_eq ▸ countsWalk) (by omega) (by omega)
    (hon.slot (w := (1336, 8, s.hc.cap.toNat)) (by simp [slotWords]))
    (hon.slot (w := (1112, 8, s.hc.ptr.toNat)) (by simp [slotWords])) hpreC
    (leaf_pc his rfl hst2) D2 fun st3 σ3 hpc3 D3 ↦ ?_
  refine tail_free (size := 40) hpl hX (streamsSp_eq ▸ streamsWalk) (by omega) (by omega)
    (hon.slot (w := (1344, 8, s.hs.cap.toNat)) (by simp [slotWords]))
    (hon.slot (w := (824, 8, s.hs.ptr.toNat)) (by simp [slotWords])) (List.prefix_refl _)
    hpc3 D3 fun st4 σ4 hpc4 D4 ↦ ?_
  -- The epilogue.
  have hdA : ∀ x ∈ errFree s, x ∈ s.blocks := hFs
  have hwf4 := D4.wf B hdA (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec) (by simp) (by simp)
  have hm4 := D4.dmatch (F := frameRegBytes) (ret := (Host.addrOf (k + 0)).toBitVec) (ws := [])
    (by simp)
  refine denv_meetsE (r := 0) hX.ok hX.frame hpl epiWalk (by simp) (by simp) hwf4 rfl (by simp [callsTo, epiSp]) hpc4 hm4
    fun sp hsp lf st5 his hl ↦ ?_
  obtain ⟨hm5, -, hst5⟩ := hl
  simp only [epiSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  subst hsp
  have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq_ro hwf4 his.2.2.1
  -- The hole: left alone since the entry (`Acc.hole`), along the frees (`DroppingH.hole`).
  have hhk5 : HoleKept c.m0 st5.data :=
    acc.hole.trans fun p hp hn ↦ by rw [hd5]; exact D4.hole p hp hn
  have hsaved : ∀ {o : Nat} {x : BitVec 64} {r : Reg64},
      (r, Sym.load 0 (o + 8) 8) ∈ ([(.rbx, .load 0 2752 8), (.r12, .load 0 2760 8),
        (.r13, .load 0 2768 8), (.r14, .load 0 2776 8), (.r15, .load 0 2784 8),
        (.rbp, .load 0 2792 8), (.rsp, .ptr 0 2808)] : List (Reg64 × Sym)) →
      WordAt st.data.dmem (c.slot o) 8 x.toNat → o + 16 ≤ 2808 → st5.data.regs.get64 r = x := by
    intro o x r hr hw ho
    refine (his.reg hm5 hr).trans ?_
    rw [D4.load_slot B hdA (by omega) hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsv : ∀ r, calleeSaved r = true → st5.data.regs.get64 r = c.m0.regs.get64 r := by
    have h1 := hsaved (o := 2744) (r := .rbx) (by simp) hss.2.2.1 (by omega)
    have h2 := hsaved (o := 2752) (r := .r12) (by simp) hss.2.2.2.1 (by omega)
    have h3 := hsaved (o := 2760) (r := .r13) (by simp) hss.2.2.2.2.1 (by omega)
    have h4 := hsaved (o := 2768) (r := .r14) (by simp) hss.2.2.2.2.2.1 (by omega)
    have h5 := hsaved (o := 2776) (r := .r15) (by simp) hss.2.2.2.2.2.2.1 (by omega)
    have h6 := hsaved (o := 2784) (r := .rbp) (by simp) hss.2.2.2.2.2.2.2.1 (by omega)
    intro r hr
    cases r <;> simp [calleeSaved] at hr
    · exact h1
    all_goals first | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
  have heF : preFree s 6 ++ s.hc.block 4 ++ s.hs.block 40 = errFree s := rfl
  rw [heF] at D4
  -- The segment's blocks are none of the freed.
  have hsegF : ∀ b ∈ s.h.blocks, b ∉ errFree s := fun b hb hbf ↦ by
    have hbl := hFs b hbf
    have hap := hon.held.seg_block (mem_segRegions hb) hbl
    have := hon.held.pos b hbl
    unfold Apart at hap
    omega
  set bl' := heapBlocks ⟨0#64, 8#64⟩ ⟨0#64, 4#64⟩ s.h (fun _ ↦ emptyRowTable) s.lb with hbl'
  have hbl'e : bl' = s.h.blocks ++ s.lb := heapBlocks_empty s.h s.lb
  have hmemb : ∀ b, b ∈ bl' ↔ (b ∈ s.h.blocks ∨ b ∈ s.blocks) ∧ b ∉ errFree s := by
    intro b
    rw [hbl'e, List.mem_append, hlb]
    constructor
    · rintro (hb | ⟨hb, hbf⟩)
      · exact ⟨.inl hb, hsegF b hb⟩
      · exact ⟨.inr hb, hbf⟩
    · rintro ⟨hb | hb, hbf⟩
      · exact .inl hb
      · exact .inr ⟨hb, hbf⟩
  obtain ⟨hRt, hown, hswap, hhand⟩ := hon.ends acc D4.toDropping hdA (mf := st5.data) hd5 hsv
    (fun b hb hm ↦ heb b hb (List.mem_append_left _ hm)) hmemb
  -- Bytes the exit kept: the fixed regions but the frame.
  have hfx : ∀ {r : Region}, r ∈ c.fixedRegs.tail → ∀ p, InRange r.1 r.2 p →
      st5.data.dmem.get? p = st.data.dmem.get? p := fun {r} hr p hp ↦ by
    rw [hd5]
    have hrf := List.mem_of_mem_tail hr
    have hfa := hon.fixed_facts ⟨r, hrf, hp⟩
    exact D4.get_eq hfa.1 (hon.tail_not_cs hr hp) id
      (fun ⟨x, hx, hpx⟩ ↦ hon.held.not_both (Ctx.mem_regions_fixed hrf)
        (Ctx.mem_regions_block (hFs x hx)) (hon.held.fixed_block hrf (hFs x hx)) hp hpx) hfa.2.1
  have hra : (c.ra, runBytes) ∈ c.fixedRegs.tail := by simp [Ctx.fixedRegs]
  have hraw : ∀ {o n v : Nat}, o + n ≤ runBytes → WordAt st.data.dmem (c.ra + BitVec.ofNat 64 o) n v →
      WordAt st5.data.dmem (c.ra + BitVec.ofNat 64 o) n v := fun hon' hw ↦
    ProverX64V3Clmul.Hints.WordAt.of_agreeIn hw hon' fun p hp ↦ hfx hra p hp
  obtain ⟨hp0, hp8, hp16, hp24, hp32, hp40, hprows, hp240⟩ := hon.held.places
  have hmapRa : Mapped st5.data.dmem c.ra runBytes := fun i hi ↦ by
    rw [hfx hra _ (ProverX64V3Clmul.Hints.inRange_off0 hi)]
    exact hon.held.mapped (c.ra, runBytes) (by simp [Ctx.fixedRegs]) i hi
  set d := st5.data.dmem with hd
  have hw' : ∀ {o n : Nat}, o + n ≤ runBytes →
      WordAt d (c.ra + BitVec.ofNat 64 o) n (wordOf d (c.ra + BitVec.ofNat 64 o) n) :=
    fun hle ↦ ⟨fun i hi ↦ by rw [add_ofNat]; exact hmapRa _ (by omega), rfl⟩
  -- **The `Run`**: its placeholders.
  set r0 : ProverAsm.Model.Execute.Run :=
    ⟨wordOf d (c.ra + 272#64) 4, wordOf d (c.ra + 276#64) 4, wordOf d (c.ra + 280#64) 4,
      wordOf d (c.ra + 264#64) 8, #[], fun _ ↦ 0⟩ with hr0
  have hrunAt : RunAt d c.ra ⟨0#64, 8#64⟩ (fun _ ↦ (0#64, 0)) ⟨0#64, 4#64⟩ 0 r0 := by
    refine ⟨hw' (o := 272) (by decide), hw' (o := 276) (by decide), hw' (o := 280) (by decide),
      hw' (o := 264) (by decide), ⟨?_, ?_, ?_, le_refl _⟩, fun i hi ↦ absurd hi (by simp [hr0]),
      ⟨?_, ?_, ?_, le_refl _⟩, fun i hi ↦ absurd hi (by omega)⟩
    · have := hraw (o := 0) (n := 8) (by decide) (by rw [BitVec.add_zero]; exact hp0)
      rw [BitVec.add_zero] at this; exact this
    · exact hraw (o := 8) (by decide) hp8
    · exact hraw (o := 16) (by decide) hp16
    · exact hraw (o := 24) (by decide) hp24
    · rw [add_ofNat]; exact hraw (o := 32) (by decide) hp32
    · rw [add_ofNat]; exact hraw (o := 40) (by decide) hp40
  -- **The segment**, its rows `0`.
  have hseg := Dropping.segFull D4.toDropping hon hdA
  rw [← hd5] at hseg
  -- **The segment's own cells**, the start's own ranges.
  have hcells5 : ∀ kk < pageCells * c.n, segOwn a.x0.2.2.1 kk = true →
      CellAt d (cellAddr c.pg kk) (s.mem.mem.cells kk) := fun kk hkk hown0 ↦ by
    have hc := Dropping.cells D4.toDropping hon hdA hkk (by
      unfold segOwn at hown0 ⊢
      rw [hownS]
      exact hown0)
    rwa [← hd5] at hc
  set g' : ProverAsm.Model.Segments.Segment := { s.mem.seg with rows := fun _ ↦ 0 } with hg'
  have hS := hseg.seg
  have hsegAt : SegAt d c.sa s.h.x g' :=
    ⟨hS.events, hS.event, hS.fixups, hS.fixup, hS.pending, hS.seeds, hS.overlay, hS.links, hS.own,
      hS.next, hS.used, hS.parLo, hS.counts, hS.abandoned⟩
  have hblk5 : ∀ {p : BitVec 64}, InRegions s.lb p → d.get? p = st.data.dmem.get? p :=
    fun ⟨b, hb, hpb⟩ ↦ by
      have hbb := LS.lb_blocks hb
      have hbf := ((hlb b).mp hb).2
      rw [hd5]
      exact D4.block_eq B hdA hbb hbf hpb id
  have hla5 : ∀ p, InRange c.la 24 p → d.get? p = st.data.dmem.get? p :=
    fun p hp ↦ hfx (r := (c.la, 24)) (by simp [Ctx.fixedRegs]) p hp
  have hlanes5 : c.LK.Lanes d c.la s.ks s.lb :=
    c.LK.lanes_frame _ _ _ _ _ hon.held.lanes fun p hp ↦ hp.elim (hla5 p) hblk5
  have hparts : HeapParts c.LK d c.ra c.sa c.la g' s.ks s.h.x s.h (fun _ ↦ emptyRowTable) s.lb :=
    { hx := rfl
      seedsGen := hseg.seedsGen
      overGen := hseg.overGen
      linksGen := hseg.linksGen
      cache := hseg.cache
      pending := hseg.pending
      nbump := hseg.nbump
      linkVecs := hseg.linkVecs
      rows := fun t ht ↦ RowTableAt.move (hprows t ht)
        (fun i hi ↦ by
          rw [add_ofNat]
          exact hfx hra _ (ProverX64V3Clmul.Hints.inRange_off0 (show 48 + 32 * t + i < runBytes by
            unfold runBytes; omega)))
        fun p ⟨b, hb, _⟩ ↦ by simp [emptyRowTable, VecHdr.block] at hb
      counts := fun _ _ ↦ rfl
      prof := hraw (o := 240) (by decide) hp240
      lanes := hlanes5 }
  have hheap := hlaws.heap_close _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrunAt hsegAt hparts acc.empty
  -- **The blocks after**: the segment's and the steps', the error's, `TABLE`'s new ones.
  have hnd1 : (s.h.blocks ++ s.lb).Nodup := by
    have hd := hon.held.heap_disjoint hon.on.held.pos
    refine (Ends.nodup_of_apart hd.1.2 hd.2).sublist ?_
    exact List.Sublist.append ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
      (List.Sublist.refl _)
  have hndAll : (bl' ++ eb ++ tableNew a.tb0 s.tb).Nodup := by
    rw [hbl'e, List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd1, Ends.ErrAt.nodup herr, fun x hx y hy e ↦ ?_⟩, hon.tableNew_nodup, fun x hx y hy e ↦ ?_⟩
    · subst e
      rcases List.mem_append.mp hx with hx | hx
      · exact heb x hy (by simp [hx])
      · exact heb x hy (by simp [LS.lb_blocks hx])
    · subst e
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hon.tableNew_not_seg hy hx
        · exact hon.tableNew_not_block hy (LS.lb_blocks hx)
      · exact heb x hx (by simp [hy])
  have hret : WordAt st.data.dmem (c.slot 2792) 8 (retOf c.m0).toBitVec.toNat := hss.2.2.2.2.2.2.2.2
  refine .done _ (.inl ⟨?_, ?_, σ4, .error e, ((s.mem.mem, a.x0.1.2), (r0, g', s.ks)),
    bl', eb, tableNew a.tb0 s.tb, s.tb, hwe, hRt, hm5.df.trans D4.df, hown,
    ⟨⟨⟨0#64, 8#64⟩, fun _ ↦ (0#64, 0), ⟨0#64, 4#64⟩, 0, hrunAt, by decide,
      fun i hi ↦ absurd hi (by simp [hr0])⟩, ⟨s.h.x, hsegAt⟩, c.LK.lanes_hdr _ _ _ _ hlanes5,
      hheap, hseg.pages, hseg.g⟩,
    hswap, Ends.disjoint_of_live hRt.apart (fun x hx ↦ (hswap x).mpr (.inr hx)) hndAll,
    fun b hb ↦ ?_, hhand, fun tb htb ↦ ?_, ?_, hcells5, hhk5⟩)
  · rw [his.2.1] at hst5
    rw [hst5]
    show Int64.ofBitVec ((Sym.load 0 (2792 + 8) 8).eval
      (Ends.denv frameRegBytes c.R st4.data [] (Host.addrOf (k + 0)).toBitVec)) = _
    rw [D4.load_slot B hdA (by omega) hret, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Int64.ofBitVec_toBitVec]
  · show reg st5.data .rsp = _
    rw [his.reg hm5 (r := .rsp) (v := .ptr 0 2808) (by simp),
      show (Sym.ptr 0 2808 : Sym) = Sym.ptr 0 ((2808 : Nat) : Int) from rfl,
      eval_ptr (show (Ends.denv frameRegBytes c.R st4.data [] (Host.addrOf (k + 0)).toBitVec).regions[0]? =
        some (c.R - 8#64, frameRegBytes) from rfl)]
    show c.R - 8#64 + BitVec.ofNat 64 2808 = rspOf c.m0 + 8#64
    unfold Ctx.R
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    congr 1
  · rw [hbl'e] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hon.on.held.pos b hb
    · exact hon.held.pos b (LS.lb_blocks hb)
  · obtain rfl := Hints.dlog_unique acc.start.2.2.2.2 htb fun _ _ ↦ rfl
    have htab := Dropping.table D4.toDropping hon hdA
    rw [← hd5] at htab
    refine ⟨htab, acc.table, rfl, fun hb hbt b' hb' ↦ ?_⟩
    rw [hbt] at htab
    exact ProverX64V3Clmul.Hints.TableBuilt.blocks_pos htab.2.2.2.2.2 hb'
  · exact Ends.errAt_of_agree herr fun p hp ↦ hfx (r := (c.res, walkResBytes))
      (by simp [Ctx.fixedRegs]) p hp

end

public section
variable [Host] {k : Nat} {E : RunCfg}

/-- **`Pieces.err`**: from `ErrSt`, the run's taken parts and rows freed, the return in
`SegWalkPost`'s error branch, given the heap's laws, under a run whose budget the callees' stack holds (with the callees' stack
below the walk's frame). -/
theorem err_piece {K : WalkKit ProverAsm.Model.Hints.GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}
    (hpl : NativeRustcX64.Placed SegmentsSegment.code k) (hlaws : HeapLaws K LK)
    (hE : E.Ok) (hb : E.rt.budget ≤ S - (walkFrame + 8)) :
    ∀ (c : Ctx) a st, c.Is K LK rt S → CallIn E c a → ErrSt k c a st →
      Eventually E.tr (fun st ↦ Ret c a st ∨ E.Stp st) st := by
  rintro c a st ⟨rfl, rfl, rfl, rfl⟩ hCI h
  exact err_main hpl hlaws hE hb hCI h

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
