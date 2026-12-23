module

public import ProverAsm.Bus.X64.Balance.SamplesStep

/-!
# `leaf::prove_balance`: the samples' aligned slots

The frame's slots at `272(%rsp)` and `1216(%rsp)` are 16-aligned (`alignS_ok`), RSP 8 above a multiple of 16 at
the entry.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.LeafLayout ProverAsm.Bus.X64
open ProverAsm.Model.Bus.Balance
open ProverAsm.Statement.TranscriptTier (FsAt RcAt rcSize duplexStack duplexed DuplexSpec DuplexPre)
open ProverAsm.Transcript.X64Tier (LimbsAt sampledN_ground sampledN_duplex getD_sampledN_succ getD_sampledN_last
  sampled_none limbsAt_of)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

local notation "rcAddr" => ProverAsm.Statement.TranscriptTier.rcAddr

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {m0 : MachineData}

/-- The challenge's slot at `o` of region 0. -/
abbrev outA (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o

/-- A 16-aligned frame slot meets `alignFactAt`. -/
theorem alignAt_ok {env : Env} {o : Nat} (h : (env.base 0 + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0) :
    ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := by
  simp only [alignFactAt, Sym.eval, BinOp.apply]
  generalize env.base 0 + BitVec.ofInt 64 (o : Int) = x at h ⊢
  simp [ext, low, Width.bits]
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The frame's aligned slots meet `alignS`, RSP 8 above a multiple of 16 at the entry. -/
theorem alignS_ok {env : Env} (hb : env.base 0 = rspOf m0 - BitVec.ofNat 64 fsz) (h8 : (rspOf m0).toNat % 16 = 8)
    (hR : fsz ≤ (rspOf m0).toNat) : ∀ q ∈ alignS, (q.1.eval env).toNat < q.2 := by
  have hfz : fsz = 2464 := rfl
  have hlt := (rspOf m0).isLt
  have key : ∀ o : Nat, o < 2000 → o % 16 = 8 → (env.base 0 + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0 := fun o ho h16 => by
    rw [hb, BitVec.ofInt_natCast, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega),
      toNat_sub_ofNat (by omega)]
    omega
  intro q hq
  simp only [alignS, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact alignAt_ok (key 280 (by decide) (by decide))
  · exact alignAt_ok (key 1224 (by decide) (by decide))

end

end

end ProverAsm.Bus.X64.Balance
