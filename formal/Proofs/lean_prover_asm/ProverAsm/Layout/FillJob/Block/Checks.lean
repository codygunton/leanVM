module

public import ProverAsm.Layout.FillJob.Block.SiteNext
public import ProverAsm.Layout.FillJob.Block.Op

/-!
# The fills' block closures: the checks that never fail

A row's code checks each index before its load. Three of these checks hold by the block's precondition alone, so their
panics are never reached: both `TABLES`' tables have `2^16` words (`tbl_dead`), the row's chunk is in the `Rows`
(`chunk_dead`), and the row is in its chunk (`entry_dead`).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)

@[expose] public section

section
variable [Host] {sh : Shape} {B : Blk} {k : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- `TABLES`' tables' lengths, loaded. -/
theorem tables_lens (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {c : Cut2} (hc : sh.IsCut c = true)
    (g22 : g 22 = addrOf gPowTablesLabel) (hd : BlockMem B.S sh.frameSize B.m0 st.data.dmem) :
    (c.envAt k g st.data).load 5 16 8 = BitVec.ofNat 64 (2 ^ 16) ∧
      (c.envAt k g st.data).load 5 40 8 = BitVec.ofNat 64 (2 ^ 16) :=
  ⟨tables_load (b := BitVec.ofNat 64 (2 ^ 16)) hc g22 (tables_len hpre hS8 hd (t := 0) (by decide)) rfl,
    tables_load (b := BitVec.ofNat 64 (2 ^ 16)) hc g22 (tables_len hpre hS8 hd (t := 1) (by decide)) rfl⟩

end

/-- The test `x / 2^16 = 0` on the high half. -/
theorem hi0_eval [Kraken.Labels] {env : Env} {hi : Sym} {x : Nat} (hh : hi.eval env = BitVec.ofNat 64 (x / 2 ^ 16))
    (hlt : x < 2 ^ 32) (h : (SBool.cmp .eq .W32 hi (.lit 0)).eval env = true) : x < 2 ^ 16 := by
  simp only [SBool.eval, Sym.eval, hh, CmpOp.apply, low, Width.bits, beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

/-- A panic at a bound check of `TABLES`' buffers for the index `e`, its high half `hi`: a length read is not above the
index in its table. -/
def tblStop (e hi : Sym) (cs : List (SBool × Bool)) : Bool :=
  (cs.contains (.cmp .eq .W32 hi (.lit 0), true) && cs.contains (leS (.load 5 16 8) e, true)) ||
    cs.contains (leS (.load 5 16 8) (loIx e), true) || cs.contains (leS (.load 5 40 8) hi, true)

/-- **The bound checks of `TABLES`' buffers never fail**: both tables have `2^16` words. -/
theorem tbl_dead [Kraken.Labels] {env : Env} (h0 : env.load 5 16 8 = BitVec.ofNat 64 (2 ^ 16))
    (h1 : env.load 5 40 8 = BitVec.ofNat 64 (2 ^ 16)) {e hi : Sym} {x : Nat} (he : e.eval env = BitVec.ofNat 64 x)
    (hh : hi.eval env = BitVec.ofNat 64 (x / 2 ^ 16)) (hx : x < 2 ^ 32) {cs : List (SBool × Bool)}
    (hcs : CondsOk env cs) (h : tblStop e hi cs = true) : False := by
  have hc : ∀ q ∈ cs, q.1.eval env = q.2 := fun q hq => mem_of_allOf hcs hq
  have hlo : (loIx e).eval env = BitVec.ofNat 64 (x % 2 ^ 16) := BitVec.eq_of_toNat_eq (by
    rw [loIx_eval he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x % 2 ^ 16) (by omega)])
  simp only [tblStop, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
  rcases h with (⟨h2, h3⟩ | h3) | h3
  · have := hi0_eval hh hx (hc _ h2)
    have := of_decide_eq_true ((leCond_eval (a := .load 5 16 8) h0 he (by decide) (by omega)).symm.trans (hc _ h3))
    omega
  · have := of_decide_eq_true ((leCond_eval (a := .load 5 16 8) h0 hlo (by decide) (by omega)).symm.trans (hc _ h3))
    omega
  · have := of_decide_eq_true ((leCond_eval (a := .load 5 40 8) h1 hh (by decide) (by omega)).symm.trans (hc _ h3))
    omega

/-- **A row's chunk is in the `Rows`**: the check of `i / 2^14` against the chunks' count never fails. -/
theorem chunk_dead [Kraken.Labels] {env : Env} {s l : Sym} {i n : Nat} (hs : s.eval env = BitVec.ofNat 64 i)
    (hi : i < 2 ^ 64) (hl : l.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (h : i / 2 ^ 14 < n)
    (hc : (SBool.not (.cmp .ult .W64 (.bin .shr .W64 s (.lit 14)) l)).eval env = true) : False := by
  simp only [SBool.eval, Sym.eval, hs, hl, shr14, ProverAsm.Bus.X64.Coarsen.ult64, Bool.not_eq_true',
    decide_eq_false_iff_not, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn] at hc
  exact hc h

/-- **A row is in its chunk**: the check of `i mod 2^14` against the chunk's length never fails. -/
theorem entry_dead [Kraken.Labels] {env : Env} {s l : Sym} {i n : Nat} (hs : s.eval env = BitVec.ofNat 64 i)
    (hl : l.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (h : i % 2 ^ 14 < n)
    (hc : (SBool.not (.cmp .ult .W64 (.bin .and .W32 s (.lit 16383)) l)).eval env = true) : False := by
  have e : (BinOp.apply .and .W32 (BitVec.ofNat 64 i) (BitVec.ofNat 64 16383)).toNat = i % 2 ^ 14 := by
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show 16383 % 2 ^ 64 % 2 ^ 32 = 2 ^ 14 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [SBool.eval, Sym.eval, hs, hl, ProverAsm.Bus.X64.Coarsen.ult64, Bool.not_eq_true',
    decide_eq_false_iff_not, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hc
  exact hc h

end

end ProverAsm.Layout.FillJob.Block
