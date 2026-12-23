module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.Exit
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.ErrWalks
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s error exit (x86-64): `Pieces.err`

From `ErrSt` (`.LBB520_1616`, 10251): the error is in the result; the exit frees, from the loop's
frame, each table of rows' chunks' buffers (through R15, `free`'s address) and its outer buffer
(the last table first), the bytecode counts' and the taken streams' buffers (the profile is
`None`), and returns. The blocks it frees, in order, are `errFree s`; the loop's other blocks are
the Keccak steps' (`s.lb`), and the segment's are untouched.

The objects at the end hold the `Run`'s placeholders (`Held.places`: no streams, no counts, six
empty tables, the profile `None`), the segment (its rows `0`, which `SegAt` does not read) and the
Keccak steps; `HeapLaws.heap_close` closes the heap, owning the segment's blocks and the steps'.

- `group_run`: group `g` of the frees, from `Dropping` with `preFree s g` given back to
  `preFree s (g + 1)`, by induction on the chunks left;
- `err_piece`: `Pieces.err`, given the heap's laws and `free`'s contract.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr tableNew TableMem)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.KeccakGkr (Frame InBlocks not_inRange_of_apart')
open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets callsTo cZ cT cDec cZ_eval cT_eval
  ofNat_eq_zero walk_meets leaf_pc cond1 cond2 wordAt_ofNat_zero not_mem_of_prefix NoX denv_load)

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
variable [Host] {k : Nat} {c : Ctx} {s : LS} {me : MachineData}

/-- `free`'s address. -/
abbrev freeAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! "free").toBitVec

/-- **Group `g` of the frees**, from its head to the next, its blocks given back, R15 `free`'s
address throughout. -/
theorem group_run (hpl : Placed SegmentsSegment.code k) (hfree : FreeSpec c.rt c.hS)
    (hon : On c s me) {g : Nat} (hg : g < 6) {σ' : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + errH g)) (hr15 : reg st.data .r15 = freeAddr)
    (D : Dropping c s NoX me (preFree s g) σ' st.data) {Q : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + errN g) → reg st'.data .r15 = freeAddr →
      Dropping c s NoX me (preFree s (g + 1)) σ'' st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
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
  have hrow : RowTableAt me.dmem (c.R + BitVec.ofNat 64 (rowsOff t)) x := hon.held.rows.tables t ht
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
      Dropping c s NoX me (preFree s g ++ x.chunks.flatMap (·.1.block sz)) σ'' st.data →
      reg st.data .rbx = x.outer.ptr → Eventually (step1 Host.exe) Q st := by
    intro st σ'' hpc hr15 D hrbx
    have hd : ∀ y ∈ preFree s g ++ x.chunks.flatMap (·.1.block sz), y ∈ s.blocks :=
      hmemF _ (hpre _ (by rw [hgf]; exact List.prefix_append _ _))
    have hwf := D.wf B (ex := []) (ret := (Host.addrOf (k + errN g)).toBitVec) (by simp) (by simp)
    have hm := D.dmatch (F := frameRegBytes) (ret := (Host.addrOf (k + errN g)).toBitVec) (ws := [])
      (by simp)
    have hcap := D.load_slot B hd (o := rowsOff t) (by omega) wcap
      (ex := []) (ret := (Host.addrOf (k + errN g)).toBitVec)
    rw [← hslot] at hcap
    refine walk_meets hpl GW.outer hwf rfl (by simp [callsTo, outerSp]) hpc hm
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
      refine D.free_leaf hfree B hd hwf ⟨hm', hc, hst⟩ his.2.1 D.free_got his.2.2.1
        (his.2.2.2 (.rsp, .ptr 0 0) (by simp)) (his.2.2.2 (.rdi, .reg .rbx) (by simp))
        (x := .reg .rbx) (b := ob) hrbx
        (by rw [D.live]; exact KeccakGkr.mem_eraseAll (hon.held.live ob hobm).1 hobd)
        fun st2 σ2 hpc2 D2 hsv ↦ cont st2 σ2 hpc2 ((hsv .r15 rfl).trans (hr15' (by simp))) ?_
      rw [preFree_succ, hgf, hblk, ← List.append_assoc]
      exact D2
  -- **A chunk's free**, from the body at `errB g` to the step at `errI g`.
  have hstep : ∀ i (st : MachineState) σ'', i < x.chunks.length →
      st.pc = Host.addrOf (k + errB g) → reg st.data .r15 = freeAddr →
      Dropping c s NoX me (preFree s g ++ (x.chunks.take i).flatMap (·.1.block sz)) σ'' st.data →
      reg st.data .r12 = x.outer.ptr + BitVec.ofNat 64 (24 * i) + 8#64 →
      (∀ st' σ''', st'.pc = Host.addrOf (k + errI g) → reg st'.data .r15 = freeAddr →
        Dropping c s NoX me (preFree s g ++ (x.chunks.take (i + 1)).flatMap (·.1.block sz)) σ'''
          st'.data →
        reg st'.data .rbx = reg st.data .rbx → reg st'.data .r14 = reg st.data .r14 →
        reg st'.data .r12 = reg st.data .r12 → Eventually (step1 Host.exe) Q st') →
      Eventually (step1 Host.exe) Q st := by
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
    have hwf := D.wf B (ex := [(hdr, 16)]) (ret := (Host.addrOf (k + errR g)).toBitVec)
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
    refine walk_meets hpl GW.body hwf rfl (by simp [callsTo, bodySp]) hpc hm
      fun sp hsp lf st' his hl ↦ ?_
    obtain ⟨hm', hc, hst⟩ := hl
    have hcap0 : ¬ (cZ (.load 2 0 8)).eval
        (Ends.denv frameRegBytes c.R st.data [(hdr, 16)] (Host.addrOf (k + errR g)).toBitVec) = true := by
      rw [cZ_eval, hcapE, decide_eq_true_iff, wordAt_ofNat_zero wc', hcapc]; decide
    simp only [bodySp, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl
    · exact absurd (cond1 his hc rfl) hcap0
    · refine D.free_leaf hfree B hd hwf ⟨hm', hc, hst⟩ his.2.1
        ((his.reg hm' (r := .r15) (v := .reg .r15) (by simp)).symm.trans ?_) his.2.2.1
        (his.2.2.2 (.rsp, .ptr 0 0) (by simp)) (his.2.2.2 (.rdi, .load 2 8 8) (by simp))
        (b := b) hptrE
        (by rw [D.live]; exact KeccakGkr.mem_eraseAll (hon.held.live b hbm).1 hbnd)
        fun st2 σ2 hpc2 D2 hsv ↦ ?_
      · exact (his.reg hm' (r := .r15) (v := .reg .r15) (by simp)).trans hr15
      have hr15' : reg st2.data .r15 = freeAddr := (hsv .r15 rfl).trans
        ((his.reg hm' (r := .r15) (v := .reg .r15) (by simp)).trans hr15)
      have D2' : Dropping c s NoX me (preFree s g ++ (x.chunks.take (i + 1)).flatMap (·.1.block sz))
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
      have hwf2 := D2'.wf B (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec) (by simp) (by simp)
      have hm2 := D2'.dmatch (F := frameRegBytes) (ret := (Host.addrOf (k + 0)).toBitVec) (ws := [])
        (by simp)
      refine walk_meets hpl GW.ret hwf2 rfl (by simp [callsTo, retSp]) hpc2 hm2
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
      Dropping c s NoX me (preFree s g ++ (x.chunks.take (i + 1)).flatMap (·.1.block sz)) σ''
        st.data →
      reg st.data .rbx = x.outer.ptr → reg st.data .r14 = BitVec.ofNat 64 (x.chunks.length - i) →
      reg st.data .r12 = x.outer.ptr + BitVec.ofNat 64 (24 * i) + 8#64 →
      (i + 1 < x.chunks.length → ∀ st' σ''', st'.pc = Host.addrOf (k + errB g) →
        reg st'.data .r15 = freeAddr →
        Dropping c s NoX me (preFree s g ++ (x.chunks.take (i + 1)).flatMap (·.1.block sz)) σ'''
          st'.data →
        reg st'.data .rbx = x.outer.ptr →
        reg st'.data .r14 = BitVec.ofNat 64 (x.chunks.length - (i + 1)) →
        reg st'.data .r12 = x.outer.ptr + BitVec.ofNat 64 (24 * (i + 1)) + 8#64 →
        Eventually (step1 Host.exe) Q st') →
      Eventually (step1 Host.exe) Q st := by
    intro i st σ'' hi hpc hr15 D hrbx hr14 hr12 k'
    have hwf := D.wf B (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec) (by simp) (by simp)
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
    refine walk_meets hpl GW.inc hwf rfl (by simp [callsTo, incSp]) hpc hm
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
      Dropping c s NoX me (preFree s g ++ (x.chunks.take i).flatMap (·.1.block sz)) σ'' st.data →
      reg st.data .rbx = x.outer.ptr → reg st.data .r14 = BitVec.ofNat 64 (x.chunks.length - i) →
      reg st.data .r12 = x.outer.ptr + BitVec.ofNat 64 (24 * i) + 8#64 →
      Eventually (step1 Host.exe) Q st := by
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
  have hwf := D.wf B (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec) (by simp) (by simp)
  have hm := D.dmatch (F := frameRegBytes) (ret := (Host.addrOf (k + 0)).toBitVec) (ws := [])
    (by simp)
  have hlen := D.load_slot B hd0 (o := rowsOff t + 16) (by omega) wlen
    (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec)
  have hptr := D.load_slot B hd0 (o := rowsOff t + 8) (by omega) wptr
    (ex := []) (ret := (Host.addrOf (k + 0)).toBitVec)
  rw [show rowsOff t + 16 + 8 = errSlot g + 16 by omega] at hlen
  rw [show rowsOff t + 8 + 8 = errSlot g + 8 by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hptr
  refine walk_meets hpl GW.head hwf rfl (by simp [callsTo, headSp]) hpc hm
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

end ProverX64V3Clmul.Execute.SegWalk.Loop
