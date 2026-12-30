module

public import ProverAsm.Layout.FillJob.Block.Set.Loop
public import ProverAsm.Commit.X64.LeafHash.Basic

/-!
# `SET`'s block closure: the row's load

`row_step`: from the row's load (`rowC`, `AtRow`) the row's `pc` (a panic past the program) and the `Op`'s tag
check (`opC`, `AtOp`), the program's `Op` at the row's `pc` a new read-only region of read bytes.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 eq64 ult64)

@[expose] public section

/-- `48 pc`, as the code computes it (`leaq (%rbx,%rbx,2)`, `shlq $4`). -/
theorem opOff_eq (pc : Nat) :
    BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 pc)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 pc) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (48 * pc) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, shiftCount, shiftMask, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul,
    BitVec.toNat_add]
  omega

section
variable [Host] {k : Nat} {B : Blk}

/-- **The row's load**: a stop, or the `Op`'s tag check. -/
theorem row_step (hst : B.Stops) (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k B.m0 8 (B.Out shape) (fun _ _ => False) rowC
      (AtRow B) g st) :
    Eventually (B.tr shape) (fun st' => Done shape B k FillPieces.setTl st' ∨
      ∃ g', At2 k B.m0 8 (B.Out shape) (fun _ _ => False) opC
        (AtOp B) g' st' ∧ g' 26 = g 26) st := by
  obtain ⟨hgh, hcom, j, hrow, hra⟩ := hA.p
  have hc : shape.IsCut rowC = true := by decide
  refine At2.walkR (B.lift shape) hp hA (cut_in hpre hS8 hc hA) (cuts := cuts) (jt := jumpTable code) wRow ⟨trivial,
      trivial, trivial⟩ ?_
  have r0 := wRow_stops
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  obtain ⟨hsr, hnwR, hrR⟩ := hra
  set E := rowC.envAt k g st.data with hE
  set g' := gOf σRow_1 E with hg'
  -- the program, in the restricted memory
  obtain ⟨-, -, -, -, ⟨pb, hpbR, hlenR, hops⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  have hpbE : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 56) pb.toNat := by
    rw [g20]; exact usize_cut hpre hS8 hc hA hpbR
  have hlenE : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 64) B.a.prog.size := by
    rw [g20]; exact usize_cut hpre hS8 hc hA hlenR
  have hl56 : E.load 3 56 8 = pb := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 20) (n := 96) rfl hpbE, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hl64 : E.load 3 64 8 = BitVec.ofNat 64 B.a.prog.size :=
    ProverAsm.Bus.X64.Coarsen.load_usize (b := g 20) (n := 96) rfl hlenE
  have hpc64 : (row B j).pc < 2 ^ 64 := by
    rw [← hsr.1.2]; exact ProverAsm.Commit.X64.LeafHash.wordOf_lt _ _ (by decide)
  have hl70 : E.load 7 0 4 = BitVec.ofNat 64 (row B j).pc := by
    refine ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) ?_
    rw [show E.base 7 = g 23 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hsr.1
  have hlen64 : B.a.prog.size < 2 ^ 64 := hlenR.1
  -- the rows' instructions refute the check of the `pc`
  have hi : B.start + j < fillRows .set B.a.trace := by
    have h1 := hrow.2.1
    have h2 : B.cnt shape ≤ fillRows .set B.a.trace - B.start := Nat.min_le_right _ _
    omega
  have hle : (leS (.load 3 64 8) (.load 7 0 4)).eval E = decide (B.a.prog.size ≤ (row B j).pc) :=
    leCond_eval hl64 hl70 hlen64 hpc64
  refine ⟨fun st' h => (panic_leaf hst hpre hS8 hc hA h.1 r0 (stop_site hp (by decide)) h.2.2 fun hf =>
      absurd (hf .set _ hi).1 (Nat.not_lt_of_le (of_decide_eq_true (hle.symm.trans h.2.1.1)))).monoR
        fun _ h => .inl (.inr h),
    fun st' ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
  have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, f1⟩ := by simpa only [Bool.and_eq_true] using wRow_frame
  have hpcl : (row B j).pc < B.a.prog.size := by
    have := hc1.1
    simp only [SBool.eval, Sym.eval, ult64, eq64, hl64, hl70, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at this
    obtain ⟨h1, h2⟩ := this
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64, Nat.mod_eq_of_lt (by omega)] at h1
    have : B.a.prog.size ≠ (row B j).pc := fun h => h2 (by rw [h])
    omega
  have hopR := hops (row B j).pc hpcl
  have e25 : g' 25 = off pb (48 * (row B j).pc) := by
    show BinOp.apply .add .W64 (E.load 3 56 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.load 7 0 4)
      (BinOp.apply .mul .W64 (E.load 7 0 4) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
    rw [add64, hl56, hl70, opOff_eq]
  have e54 : g' 54 = g' 25 := rfl
  have e90 : g' 90 = g 23 := by
    have hal := hA.m.aliases (.bin .add .W64 (.var 37) (.var 51)) 7 0 (by rfl)
    rw [show E.base 7 = g 23 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
    show BinOp.apply .add .W64 (g 51) (g 37) = g 23
    rw [← hal]
    show BinOp.apply .add .W64 (g 51) (g 37) = BinOp.apply .add .W64 (g 37) (g 51)
    rw [add64, add64, BitVec.add_comm]
  have hopReads : ∀ i < 48, B.a.reads (off pb (48 * (row B j).pc) + BitVec.ofNat 64 i) := fun i hi =>
    mem_of_restrictTo (hopR.1 i hi)
  have hrd : ∀ b n, (opC.regions g')[7]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
      ∀ i < n, InRegions (fillEnvRegions .set B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
        B.a.reads (b + BitVec.ofNat 64 i) := by
    intro b n hb
    have hb' : (some (g' 25, 48) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [e25]
    exact ⟨by decide, hopR.2.1, fun i hi => .inr (hopReads i hi)⟩
  -- the `Op` at the leaf
  have hopD : OpAt st'.data.dmem (off pb (48 * (row B j).pc)) B.a.prog[(row B j).pc] := by
    obtain ⟨-, -, -, -, ⟨pb', hpb', -, hops'⟩, -⟩ := ctx_leaf hpre hS8 hc hA hm f1
    have hpbD := usize_leaf' hpre hS8 hc hA hm f1 hpbR
    rw [usize_unique hpbD hpb']
    exact hops' _ hpcl
  have hc' : shape.IsCut opC = true := by decide
  refine .done _ (.inr ⟨g', hA.next (B := opC) hm hpc (σ := σRow_1) (p := 7) (lim := dirtyAll) wRow_edges
    (fresh_reads hpre hS8 hc' hk (by decide) rfl (by have h := base17 hA; exact h) hrd)
    (fun q hq => ?_) (fun q hq => ?_)
    (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl (fun q hq => hq) a h
      fun _ h => h)
    ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hc hA hcom hm f1, j,
      ⟨hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1, buf_leaf hpre hc hA hrow.2.2.2.2 hm f1⟩,
      rowAt_agree ⟨hsr, hnwR, hrR⟩ (fun _ h => reads_move hpre hS8 hc hA hm f1 h), e90,
      by show g' 38 = _; exact hl70, e54,
      ⟨hpcl, by show OpAt _ (g' 25) _; rw [e25]; exact hopD,
          by show ∀ i < 48, B.a.reads (g' 25 + BitVec.ofNat 64 i); rw [e25]; exact hopReads⟩⟩, rfl⟩)
  · -- the aliases: the row, the `Op` twice
    simp only [opC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show g' 90 = g 23 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, e90]
    · show BinOp.apply .add .W64 (g' 52) (g' 53) = g' 25 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      rfl
    · show g' 54 = g' 25 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      exact e54
  · -- `j < 32`
    simp only [opC, jB, List.mem_singleton] at hq
    subst hq
    show (g 26).toNat < 32
    have := hrow.1
    have := hrow.2.1
    have : B.cnt shape ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega

end

end

end ProverAsm.Layout.FillJob.Block.Set
