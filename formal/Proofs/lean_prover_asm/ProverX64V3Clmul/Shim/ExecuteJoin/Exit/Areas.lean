import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Steps
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: what its blocks read (x86-64)

`Now.blkArea`, `Now.ioArea`, `Now.gotArea`: a part of a block still to give back, of the output or its buffer, and `free`'s GOT slot, as regions beside the frame. `Now.blkWord`, `Now.frmWord`: their words are the start's.
`keepB`: the registers that a block keeps.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Blk Within wordOf_eq_of eq0 toNat_ofNat_word)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call entryFrame)

/-- The block keeps the registers `rs` of its start state `S0`. -/
def keepB (S0 : SState) (rs : List Reg64) (S' : SState) : Bool := rs.all fun r ↦ decide (S'.reg r = S0.reg r) && (S0.reg r).isSome

theorem keepB_reg [Kraken.Labels] {env : Env} {S0 S' : SState} {rs : List Reg64} {m m' : MachineData} (h : keepB S0 rs S' = true) (hm : Match env S0 m) (hm' : Match env S' m') : ∀ r ∈ rs, m'.regs.get64 r = m.regs.get64 r := fun r hr ↦ by
  have := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this.2
  exact (hm'.regs r v (this.1.trans hv)).trans (hm.regs r v hv).symm

/-- A word is the number that its bits are. -/
theorem ofNat_word (d : DataMem) (a : BitVec 64) : (BitVec.ofNat 64 (wordOf d a 8)).toNat = wordOf d a 8 := toNat_ofNat_word d a

/-- The comparison of a word of memory with zero. -/
theorem word_eq0 (d : DataMem) (a : BitVec 64) : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (wordOf d a 8)) (BitVec.ofNat 64 0) = decide (wordOf d a 8 = 0) := by
  rw [eq0, toNat_ofNat_word]

section
variable [Host] {c : Call} {σ σ1 σ' : RtState} {m m1 m' : MachineData} {all d ds : List Blk} {X : BitVec 64 → Prop} {q : BitVec 64} {k : Nat} {st : MachineState} {R : MachineState → Prop}

theorem Now.blkArea (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) {b : Blk} (hb : b ∈ all) (hd : b ∉ d) {a : BitVec 64} {n : Nat} (hw : Within a n b.1 b.2) (hn : 0 < n) : Area c m (a, n) := by
  have hl := N.pt.rt.2.1.2.2 b (N.mem S hb hd)
  have hnw := hw.noWrap hl.2.1
  exact N.pt.area S.legal (hw.mapped hl.2.1 fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hq
    exact hl.1 i hi) hnw hn fun q hq h ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hq
    exact S.off b hb _ (hw.inRange hl.2.1 hi) (.inl h)

theorem Now.blkWord (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) {b : Blk} (hb : b ∈ all) (hd : b ∉ d) {a : BitVec 64} {n : Nat} (hw : Within a n b.1 b.2) : wordOf m.dmem a n = wordOf m1.dmem a n :=
  have hl := N.pt.rt.2.1.2.2 b (N.mem S hb hd)
  wordOf_eq_of fun _ hi ↦ N.blk S hb hd (hw.inRange hl.2.1 hi)

/-- A word of the frame that no step writes. -/
theorem Now.frmWord (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) {o n : Nat} (ho : o + n ≤ 976) (hX : ∀ i < n, ¬ X (c.base + BitVec.ofNat 64 (o + i))) :
    wordOf m.dmem (c.base + BitVec.ofNat 64 o) n = wordOf m1.dmem (c.base + BitVec.ofNat 64 o) n :=
  wordOf_eq_of fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact N.frm S (by omega) (hX i hi)

/-- A part of the output or its buffer. -/
theorem Now.ioArea (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) {a : BitVec 64} {n : Nat} (hw : NoWrap a n) (hn : 0 < n) (h : ∀ i < n, Io c (a + BitVec.ofNat 64 i)) : Area c m (a, n) :=
  N.pt.area S.legal (fun i hi ↦ (N.pt.obj _ (.inr (h i hi))).1) hw hn fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hq
    exact io_stk S.legal (h i hi)

/-- `free`'s GOT slot. -/
theorem Now.gotArea (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) : Area c m (gotAddr "free", 8) ∧ wordOf m.dmem (gotAddr "free") 8 = (addrOf "free").toNat := by
  obtain ⟨hw, hnw, -⟩ := N.pt.rt.2.2.1 "free" (by decide)
  refine ⟨N.pt.area S.legal hw.1 hnw (Nat.succ_pos 7) fun q hq h ↦ ?_, hw.2⟩
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hq
  exact obj_got S.legal (.inl h) "free" (by decide) i hi rfl

omit [Host] in
/-- A call keeps the callee-saved registers. -/
theorem saved_sub {rs : List Reg64} (h : (rs.all calleeSaved) = true) {m m' : MachineData} (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) : ∀ r ∈ rs, m'.regs.get64 r = m.regs.get64 r :=
  fun r hr ↦ hs r (List.all_eq_true.mp h r hr)

/-- The start state of a block whose regions are the frame and `rest`, with the registers and aliases `kr`, `al`. -/
theorem Now.start (N : Now c σ1 m1 all X d σ m) {rest : List Blk} {sz : List Nat} {kr : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)} (hs : sz = rest.map (·.2)) (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (En c m rest)) kr)
    (ha : AllOf (fun p ↦ p.1.eval (En c m rest) = (En c m rest).base p.2.1 + BitVec.ofInt 64 p.2.2) al) : Match (En c m rest) (init (976 :: sz) ((.rsp, .ptr 0 0) :: kr) [] [] al) m := by
  subst hs
  have hr : ∀ l : List Blk, RegionsOk (l.map (·.2)) l := fun l ↦ by
    induction l with
    | nil => trivial
    | cons _ _ ih => exact ⟨rfl, ih⟩
  exact match_ofMachine (regions := (c.base, 976) :: rest) (sregions := 976 :: rest.map (·.2)) (known := (.rsp, .ptr 0 0) :: kr) (labels := []) (bounds := []) ⟨rfl, hr rest⟩ ⟨N.pt.sp, hk⟩ trivial trivial ha

end

end ProverX64V3Clmul.Shim.ExecuteExit
