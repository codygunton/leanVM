module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Product
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Facts
import ProverAsm.Heavy

/-!
# Walks that read the reduction's table and vector registers (x86-64)

`tS`: the state of a walk from a place: the frame, the reduction's table (region `1`), the word `1` of four bytes (region `2`), the GOT slot of `f` (region `3`), the two words of each vector register in `vr`. `LRun.tMatch`: the machine at a
place is so.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (bdOk bdOk_spec redB red_mem red_words)
open LeanVM.Protocol.Compile

@[expose] public section

/-- The three regions past the frame. -/
def tRs [Kraken.Labels] (f : Label) : List (BitVec 64 × Nat) := [((Kraken.label! ".LCPI228_3").toBitVec, 16), ((Kraken.label! ".LCPI228_33").toBitVec, 4), (gotAddr f, 8)]

/-- The state of a walk. -/
def tS (f : Label) (known : List (Reg64 × Sym)) (os : List Nat) (vr : List RegMm) : SState :=
  { fS [16, 4, 8] known (alignFact 1 16 :: al16 os) [(".LCPI228_3", 1), (".LCPI228_33", 2)] [(.label (f ++ "@GOTPCREL"), 3, 0)] with
    known := [⟨1, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨1, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩, ⟨2, 0, 4, .lit 1⟩, ⟨3, 0, 8, .label f⟩]
    vregs := vr.map fun r ↦ (r, [.vreg r 0, .vreg r 1]) }

/-- The environment of a walk. -/
abbrev tE [Kraken.Labels] (c : LCall) (f : Label) (d : MachineData) (ret : BitVec 64) : Env := LEnv d c.dc (tRs f) [1, 2, 3] ret

/-- The vector register is zero above its two first words. -/
def Hi0 (d : MachineData) (r : RegMm) : Prop := ∃ a b, XmmAt d r a b

end

public section

theorem one_mem : (".LCPI228_33", [(1 : UInt8), 0, 0, 0]) ∈ proveImageAll.tables := by decide +kernel

theorem one_bytes : ∀ i < 4, ([1, 0, 0, 0] : List UInt8)[i]? = some (Sym.byteOf (BitVec.ofNat 64 1) i) := by decide +kernel

variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData} {f : Label}

theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.tRegs (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 16#64) (hdf : d.df = false) (hf : f ∈ runtimeSyms) : ∀ e ∈ tRs f, Reg1 c.dc d e := fun e hm ↦ by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact (h.const he red_mem.1).reg he (by decide)
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact (h.const he one_mem).reg he (by decide)
    · rw [List.mem_singleton.mp hm]
      exact ((h.lst he (r := 16) hr hdf).regGot hf).1

theorem ev_xorS (a b : Sym) (env : Env) : (Sym.bin .xor .W64 a b).eval env = a.eval env ^^^ b.eval env := by
  show BinOp.apply .xor .W64 _ _ = _
  simp [BinOp.apply]

/-- The environment's words of a vector register. -/
theorem ev_vreg {env : Env} {r : RegMm} {j : Nat} {a b : BitVec 64} (hz : env.zmms r = d.zmms.get512 r) (h : XmmAt d r a b) (hj : 64 * j < 512) : (Sym.vreg r j).eval env = [a, b].getD j 0 := by
  rw [← h j hj, ← hz]; rfl

/-- **The machine at a place is as the walk starts.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.tMatch (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 16#64) (hdf : d.df = false) (hf : f ∈ runtimeSyms) {known : List (Reg64 × Sym)} {os : List Nat} {vr : List RegMm} {ret : BitVec 64}
    (ho : (al16 os).all bdOk = true) (hk : ∀ p ∈ known, d.regs.get64 p.1 = p.2.eval (tE c f d ret)) (hv : ∀ r ∈ vr, Hi0 d r) : Match (tE c f d ret) (tS f known os vr) d := by
  have b1 : (tE c f d ret).base 1 = (Kraken.label! ".LCPI228_3").toBitVec := Env.base_eq (n := 16) rfl
  have b2 : (tE c f d ret).base 2 = (Kraken.label! ".LCPI228_33").toBitVec := Env.base_eq (n := 4) rfl
  have b3 : (tE c f d ret).base 3 = gotAddr f := Env.base_eq (n := 8) rfl
  have G := ((h.lst he (r := 16) hr hdf).regGot hf).2
  have K := h.const he red_mem.1
  have K1 := h.const he one_mem
  have al : (Kraken.label! ".LCPI228_3").toBitVec.toNat % 16 = 0 := he.link.align _ red_mem.2
  have kb : ∀ {t : Label × List UInt8} (_ : ConstAt c bl pv σc d (Kraken.label! t.1).toBitVec t.2) (i : Nat) {y : UInt8}, t.2[i]? = some y → d.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) = some y := fun {t} K i {y} hy ↦ by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hy
    exact K.bytes i hi
  have hm : Match (tE c f d ret) (fS [16, 4, 8] known (alignFact 1 16 :: al16 os) [(".LCPI228_3", 1), (".LCPI228_33", 2)] [(.label (f ++ "@GOTPCREL"), 3, 0)]) d := by
    unfold fS
    refine match_ofMachine_ro ?_ ⟨hr, allOf_of hk⟩ ⟨b1, b2, trivial⟩ (allOf_of fun q hq ↦ ?_) ⟨((congrArg (· + BitVec.ofInt 64 0) b3).trans (BitVec.add_zero _)).symm, trivial⟩
    · exact ⟨rfl, rfl, rfl, rfl, trivial⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · show ((Sym.bin .and .W64 (.ptr 1 0) (.lit 15)).eval (tE c f d ret)).toNat < 1
        have e : (Sym.bin .and .W64 (.ptr 1 0) (.lit 15)).eval (tE c f d ret) = (Kraken.label! ".LCPI228_3").toBitVec &&& 15#64 := by
          show BinOp.apply .and .W64 ((tE c f d ret).base 1 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15) = _
          rw [b1]
          simp [BinOp.apply]
        rw [e, BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, al]
        exact Nat.one_pos
      · exact bdOk_spec he (List.all_eq_true.mp ho q hq) rfl
  refine { hm with known := fun w hw i hi ↦ ?_, vregs := fun r ls hl ↦ ?_ }
  · show d.dmem.get? _ = _
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [b1, Nat.zero_add]; exact kb K i (red_words.1 i hi)
    · rcases List.mem_cons.mp hw with rfl | hw
      · rw [b1]; exact kb K (8 + i) (red_words.2 i hi)
      · rcases List.mem_cons.mp hw with rfl | hw
        · rw [b2, Nat.zero_add]; exact kb K1 i (one_bytes i hi)
        · rw [List.mem_singleton.mp hw] at hi ⊢
          exact Skip.got_bytes b3 G i hi
  · obtain ⟨r', hr', e⟩ := List.mem_map.mp (vlookup_mem hl)
    cases e
    obtain ⟨a, b, hx⟩ := hv r hr'
    exact xmm_vecOk hx (ev_vreg rfl hx (by decide)) (ev_vreg rfl hx (by decide))

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.tMatch
