module

public import ProverAsm.Layout.FillJob.Block.Arith.Facts
public import ProverAsm.Layout.FillJob.Block.Arith.Start
public import ProverAsm.Layout.FillJob.Block.Arith.Walks
public import ProverAsm.Layout.FillJob.Block.RowEnd

/-!
# `Arith`'s block closure: from the start

`hd_step`: from the start (`hd`, `AtHd`) the guard `32 t < nRows`: past it, the end with the padding block
(`blockOut` of a task past the trace's rows); else the block's row count `cnt` (`Blk.cnt`, positive), and the first
row's head (`loopC`, `AtLoop`), its chunk's `Vec` a region of the bytes the claims read.
-/

namespace ProverAsm.Layout.FillJob.Block.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 eq64 ult64)

@[expose] public section

section
variable [Kraken.Labels] (isXor : Bool) (B : Blk)

/-- **The facts at the start**: the regions' bases, the start's memory, `32 t` (ghost 27), the trace rows' count
(49), the height (46), `-32 t` (47), the block's row count (48). -/
def AtHd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh (shape isXor) B g ∧ d = B.m0 ∧ g 27 = BitVec.ofNat 64 B.start ∧
    (g 49).toNat = fillRows (.arith isXor) B.a.trace ∧ (g 46).toNat = B.a.height ∧
    g 47 = BitVec.ofNat 64 ((2 ^ 64 - B.start) % 2 ^ 64) ∧ (g 48).toNat = min runRows (B.a.height - B.start)

end

/-- A leaf's frame check, for either table. -/
theorem fo {isXor : Bool} {b : Bool} {S : SState} (h : frameOk1 b S = true) : (shape isXor).frameOk b S = true := by
  cases isXor <;> exact h

/-- The row's head has the shared layout. -/
theorem loop_cut (isXor : Bool) : LoopCut (shape isXor) loopC := ⟨by cases isXor <;> decide, rfl, rfl, rfl⟩

section
variable [Host] {k : Nat} {B : Blk} {isXor : Bool}

/-- **The stop calls' cuts** (`stopSites`): each reaches its stop. -/
theorem stop_site (hp : Placed code k) {d : Nat} (hd : d ∈ stopSites) : StopAt (shape isXor) B k d := by
  simp only [stopSites, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact stopAt hp wStop841 fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩
  · exact stopAt hp wStop861 fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩
  · exact stopAt hp wStop877 fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩

/-- The edge from the start to the first row's head (`wHd`'s third leaf). -/
abbrev σHd : List (Nat × Sym) := σHd_2

/-- **From the start**: the end with the padding block, or the first row's head. -/
theorem hd_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k B.m0 8 (B.Out (shape isXor)) (fun _ _ => False) hd (AtHd isXor B) g st) :
    Eventually (B.tr (shape isXor)) (fun st' => Done (shape isXor) B k FillJobArith.arithTl st' ∨
      ∃ g', At2 k B.m0 8 (B.Out (shape isXor)) (fun _ _ => False) loopC
        (AtLoop (shape isXor) B) g' st') st := by
  obtain ⟨hgh, hd0, h27, h49, h46, h47, h48⟩ := hA.p
  have hc : (shape isXor).IsCut hd = true := by cases isXor <;> decide
  have hcom : Com (shape isXor) B st.data := by rw [hd0]; exact com_start hpre
  have hbuf0 : BufAt st.data.dmem (B.bufA (shape isXor)) (padBuf (.arith isXor)) := by rw [hd0]; exact hpre.2.2.1
  have hcs : B.cnt (shape isXor) = min (min runRows (B.a.height - B.start)) (fillRows
      (.arith isXor) B.a.trace - B.start) := rfl
  have hst : B.start < B.a.height := hpre.2.2.2.1
  have hh : B.a.height < 2 ^ 64 := h46 ▸ (g 46).isLt
  have hn : fillRows (.arith isXor) B.a.trace < 2 ^ 64 := h49 ▸ (g 49).isLt
  have h27n : (g 27).toNat = B.start := by rw [h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ev : ∀ j, (Sym.var j).eval (hd.envAt k g st.data) = g j := fun _ => rfl
  obtain ⟨⟨f0, -⟩, f2⟩ := by simpa only [Bool.and_eq_true] using wHd_frame
  replace f0 := fo (isXor := isXor) f0
  replace f2 := fo (isXor := isXor) f2
  refine At2.walkR (B.lift (shape isXor)) hp hA (cut_in hpre hS8 hc hA) (cuts := [127, 730])
      (jt := jumpTable code) wHd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc0, hpc⟩ => ?_, fun st' ⟨hm, hc1, hpc⟩ => ?_, fun st' ⟨hm, hc2, hpc⟩ => ?_, trivial⟩
  · -- `32 t ≥ nRows`: the padding block
    have hle : fillRows (.arith isXor) B.a.trace ≤ B.start := by
      have := hc0.1
      simp only [SBool.eval, ev, ult64, eq64, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      rcases this with h | h
      · omega
      · have := congrArg BitVec.toNat h
        omega
    refine .done _ (.inl (.inl ⟨hpc, post_leaf hpre hS8 hc hA hcom hm f0 wHd_rsp ?_
        (fun _ h => absurd h List.not_mem_nil)⟩))
    have hout : blockOut (shape isXor).kind B.a B.t = padBuf (.arith isXor) := by
      show blockOut (.arith isXor) B.a B.t = _
      unfold blockOut
      simp only [show ¬ B.t * runRows < fillRows (.arith isXor) B.a.trace by simp only [Blk.start] at hle; omega,
          ite_false]
    rw [hout]
    exact buf_leaf hpre hc hA hbuf0 hm f0
  · -- an empty block: none, the block holds a row
    exfalso
    have hlt : B.start < fillRows (.arith isXor) B.a.trace := by
      have := hc1.2.1
      simp only [SBool.eval, ev, ult64, eq64, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        at this
      have h2 : g 49 ≠ g 27 := this.2
      have : (g 49).toNat ≠ (g 27).toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
      omega
    have h0 := hc1.1
    simp only [SBool.eval, Sym.eval, eq64, and64, sub64, ult64, beq_iff_eq] at h0
    have hsub : (g 49 - g 27).toNat = fillRows (.arith isXor) B.a.trace - B.start := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
    have := congrArg BitVec.toNat h0
    split at this <;> simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    · change (g 48).toNat = 0 at this
      simp only [runRows] at h48
      omega
    · change (g 49 - g 27).toNat = 0 at this
      omega
  · -- the first row's head
    have hlt : B.start < fillRows (.arith isXor) B.a.trace := by
      have := hc2.2.1
      simp only [SBool.eval, ev, ult64, eq64, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        at this
      have h2 : g 49 ≠ g 27 := this.2
      have : (g 49).toNat ≠ (g 27).toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
      omega
    set E := hd.envAt k g st.data with hE
    have e36 : (gOf σHd_2 E 36).toNat = B.cnt (shape isXor) := by
      have h46' : g 46 = BitVec.ofNat 64 B.a.height := BitVec.eq_of_toNat_eq (by rw [h46, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hh])
      have h49' : g 49 = BitVec.ofNat 64 (fillRows (.arith isXor) B.a.trace) := BitVec.eq_of_toNat_eq (by
        rw [h49, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
      have a1 : (g 47 + g 46).toNat = B.a.height - B.start := by
        rw [h47, h46']; exact add_neg_toNat (by omega) hh
      have a2 : (g 47 + g 49).toNat = fillRows (.arith isXor) B.a.trace - B.start := by
        rw [h47, h49']; exact add_neg_toNat (by omega) hn
      show (if (!CmpOp.apply .ult .W64 (if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 47) (g 46))
          (BinOp.apply .add .W64 (g 47) (g 49)) = true then BinOp.apply .add .W64 (g 47) (g 46)
          else BinOp.apply .add .W64 (g 47) (g 49)) (BitVec.ofNat 64 32)) = true then BitVec.ofNat 64 32
        else (if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 47) (g 46))
          (BinOp.apply .add .W64 (g 47) (g 49)) = true then BinOp.apply .add .W64 (g 47) (g 46)
          else BinOp.apply .add .W64 (g 47) (g 49))).toNat = _
      rw [ite_not_ult, ite_ult, add64, add64, a1, a2, BitVec.toNat_ofNat, hcs]
      simp only [runRows]
      omega
    have hcnt : 0 < B.cnt (shape isXor) := by
      rw [hcs]
      simp only [runRows]
      omega
    have hs27 : (BitVec.ofNat 64 0 + g 27).toNat = B.start := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.zero_add, h27n]
    refine .done _ (.inr ⟨_, enter_loop hpre hS8 (rowsAt_reads hpre.2.1) (by cases isXor <;> exact le_rfl) hc
        (loop_cut isXor) hA hcom hgh hm hpc wHd_edges f2 hcnt
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      rfl (by show g 27 = _; exact h27) e36 ?_ ?_⟩)
    · show BinOp.apply .add .W64 (E.load 4 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 0) (g 27)) (BitVec.ofNat 64 14))
        (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 0) (g 27))
          (BitVec.ofNat 64 14)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [add64, add64, mul64, mul64, add64, shr14, chunk_off, hs27, Nat.add_zero]
    · -- the buffer: the padding block
      show BufAt _ _ (padBuf (.arith isXor))
      exact buf_leaf hpre hc hA hbuf0 hm f2

end

end

end ProverAsm.Layout.FillJob.Block.Arith
