module

public import ProverAsm.Bus.X64.Table.Prove.RoundKeep
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Spread.Walks
import all ProverAsm.Bus.X64.Table.Prove.Spread.Walks
import ProverAsm.Heavy

/-!
# The challenge's limbs are spread (3402 to 3499)

`spread`: from the drawn challenge to the head of the loop that binds it, no table bound. The code computes the factor `1 + zeta[m] + rk` of the active tables' weights and the numbers of the loop.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Spread

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

set_option Elab.async false

/-- The ranges that the walk writes. -/
abbrev lim : List (Nat × Nat) := [(896, 904), (2176, 2184), (544, 552), (2208, 2216), (2240, 2248), (1728, 1744), (1376, 1392), (1760, 1776)]

/-- **From the drawn challenge to the loop that binds it.** -/
public theorem spread [Host] {c : TCall} {k r : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} (he : Entry c)
    (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 3402 (DrawnCut c r σ' lines P d rk sp bytes pv) (At k 3499 (BindCut c r 0 σ' lines P d rk sp bytes pv)) := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.rounds.body.keptC H
  obtain ⟨-, h6, hl⟩ := he.drawn_sizes h.words.lt h.run
  have hh := he.half_lt r
  let z := c.a.zeta.getD (varAt c.a r) 0
  let H2 : BitVec 64 := BitVec.ofNat 64 (2 ^ varAt c.a r)
  have hH : H2.toNat = 2 ^ varAt c.a r := ofNat_word (by omega)
  let vs : List (BitVec 64) := [(F192.ofE z).c0, (F192.ofE z).c1, (F192.ofE z).c2, P.tables, (F192.ofE rk).c2, (F192.ofE rk).c1, (F192.ofE rk).c0, H2]
  have hrs : drawnT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  refine table_walk (st := ⟨m, _⟩) H hk h.rounds.body.rbp hp wDrawn hrs trivial trivial rfl rfl ⟨h.r14, h.r15, h.r12, h.rbx, trivial⟩
    ⟨frame_in H hrs (.ofNat h.rounds.words1.tables.2.2), frame_in H hrs (.of h.rounds.words1.tables.2.1 rfl), frame_in H hrs (.of h.drawn.limbs.2.2 rfl), frame_in H hrs (.of h.drawn.limbs.2.1 rfl),
      frame_in H hrs (.of h.drawn.limbs.1 rfl), frame_in H hrs (.ofNat h.words.half), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := [(1760, 16), (1376, 16), (1728, 16)]) rfl (by decide)
    ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, lim, depth c.m0, by decide +kernel, by omega, fun st1 hl1 _ k1 s1 ↦ .done _ (.inl ⟨hl1.2.2, ?_⟩)⟩, trivial⟩
  have tw := fun {o v} (hx : hasWord drawnT wDrawn.S0 0 (o + 8) v = true) ↦ tmpl_word H hrs hl1 (o := o) (v := v) hx
  have rg := fun {q v} (hx : wDrawn.S0.reg q = some v) ↦ tmpl_reg hl1 hx
  have hpv : ∀ b ∈ pv.block 1, b ∈ P.blocks c.a.n ++ pv.block 1 := fun _ hb ↦ List.mem_append_right _ hb
  have hR := h.rounds.stay (h.rounds.body.stay he H s1 k1 hpv) s1 h6.le hl.le fun _ hb ↦ List.mem_append_left _ hb
  let env := drawnT.envAt k (gh c vs) m
  -- The limbs of the factor.
  obtain ⟨a0, a1, a2⟩ := limbs_add (1 + z) rk
  obtain ⟨b0, b1, b2⟩ := limbs_add 1 z
  obtain ⟨o0, o1, o2⟩ := limbs_one
  have f0 : (Sym.bin .xor .W64 (.bin .xor .W64 (.var 19) (.var 25)) (.lit 1)).eval env = (F192.ofE (1 + z + rk)).c0 := by
    show BinOp.xor.apply .W64 (BinOp.xor.apply .W64 (F192.ofE z).c0 (F192.ofE rk).c0) 1#64 = _
    rw [xor64, xor64, a0, b0, o0]
    ac_rfl
  have f1 : (Sym.bin .xor .W64 (.var 20) (.var 24)).eval env = (F192.ofE (1 + z + rk)).c1 := by
    show BinOp.xor.apply .W64 (F192.ofE z).c1 (F192.ofE rk).c1 = _
    rw [xor64, a1, b1, o1, BitVec.zero_xor]
  have f2 : (Sym.bin .xor .W64 (.var 21) (.var 23)).eval env = (F192.ofE (1 + z + rk)).c2 := by
    show BinOp.xor.apply .W64 (F192.ofE z).c2 (F192.ofE rk).c2 = _
    rw [xor64, a2, b2, o2, BitVec.zero_xor]
  have fx : ∀ a b : Sym, (Sym.bin .xor .W64 a b).eval env = a.eval env ^^^ b.eval env := fun a b ↦ xor64 _ _
  have shr : ∀ i : Nat, i < 64 → (BinOp.shr.apply .W64 H2 (BitVec.ofNat 64 i)).toNat = 2 ^ varAt c.a r / 2 ^ i := fun i hi ↦ by rw [shr64 _ hi, BitVec.toNat_ushiftRight, hH, Nat.shiftRight_eq_div_pow]
  refine ⟨by decide, h.run, ?_, h.words.stay s1, h.drawn.stay s1, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, rg (v := .lit 10293942005418276) (by decide +kernel), ?_, ?_, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩⟩
  · rw [show boundTo c.a r 0 d rk = (roundMsg c.a.zeta (varAt c.a r) d).2.1 from rfl]
    exact hR
  · have := tw (o := 2240) (v := .bin .shr .W64 (.var 26) (.lit 4)) (by decide +kernel)
    rwa [show ((Sym.bin .shr .W64 (.var 26) (.lit 4)).eval env).toNat = _ from shr 4 (by decide)] at this
  · have := tw (o := 2208) (v := .bin .add .W64 (.bin .shr .W64 (.var 26) (.lit 4)) (.bin .shr .W64 (.var 26) (.lit 4))) (by decide +kernel)
    have e : ((Sym.bin .add .W64 (.bin .shr .W64 (.var 26) (.lit 4)) (.bin .shr .W64 (.var 26) (.lit 4))).eval env).toNat = 2 * (2 ^ varAt c.a r / 16) := by
      show (BinOp.add.apply .W64 (BinOp.shr.apply .W64 H2 (BitVec.ofNat 64 4)) (BinOp.shr.apply .W64 H2 (BitVec.ofNat 64 4))).toNat = _
      rw [add64, BitVec.toNat_add, shr 4 (by decide)]
      omega
    rwa [e] at this
  · have := tw (o := 2176) (v := .bin .shr .W64 (.var 26) (.lit 1)) (by decide +kernel)
    rwa [show ((Sym.bin .shr .W64 (.var 26) (.lit 1)).eval env).toNat = _ from shr 1 (by decide)] at this
  · have := tw (o := 544) (v := .ite (.not (.cmp .ult .W64 (.lit 8) (.var 26))) (.bin .sub .W64 (.lit 8) (.var 26)) (.lit 0)) (by decide +kernel)
    have e : ((Sym.ite (.not (.cmp .ult .W64 (.lit 8) (.var 26))) (.bin .sub .W64 (.lit 8) (.var 26)) (.lit 0)).eval env).toNat = 8 - 2 ^ varAt c.a r := by
      show (if (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 8) H2) = true then BinOp.sub.apply .W64 (BitVec.ofNat 64 8) H2 else BitVec.ofNat 64 0).toNat = _
      have h8 : (BitVec.ofNat 64 8).toNat = 8 := rfl
      rw [ult64, sub64, h8, hH]
      split
      · rename_i hx
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [hH, h8]; omega), hH, h8]
      · rename_i hx
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hx
        show 0 = _
        omega
    rwa [e] at this
  · have := tw (o := 896) (v := .bin .add .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.lit 2))) (by decide +kernel)
    have e : ((Sym.bin .add .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.lit 2))).eval env).toNat = 24 * 2 ^ varAt c.a r := by
      show (BinOp.add.apply .W64 (BinOp.mul.apply .W64 H2 8#64) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 H2 8#64) 2#64)).toNat = _
      have e8 : (H2 * 8#64).toNat = 2 ^ varAt c.a r * 8 := by rw [BitVec.toNat_mul, hH]; exact Nat.mod_eq_of_lt (by show _ * 8 < _; omega)
      rw [add64, mul64, mul64, BitVec.toNat_add, e8, BitVec.toNat_mul, e8, show (2#64 : BitVec 64).toNat = 2 from rfl]
      omega
    rwa [e] at this
  · refine (rg (q := .r15) (v := .var 22) (by decide +kernel)).trans ?_
    exact (BitVec.add_zero _).symm
  · exact (rg (q := .r12) (v := .bin .add .W64 (.var 22) (.lit 1344)) (by decide +kernel)).trans (add64 _ _)
  · have := tw (o := 1376) (v := .bin .xor .W64 (.bin .xor .W64 (.var 19) (.var 25)) (.lit 1)) (by decide +kernel)
    rwa [show Sym.eval _ _ = _ from f0] at this
  · have := tw (o := 1384) (v := .bin .xor .W64 (.var 20) (.var 24)) (by decide +kernel)
    rw [show Sym.eval _ _ = _ from f1] at this
    rwa [show tf c.m0 1376 + 8#64 = gf c.m0 1384 from (gf_add c.m0 1376 8).symm]
  · have := tw (o := 1760) (v := .bin .xor .W64 (.var 21) (.var 23)) (by decide +kernel)
    rwa [show Sym.eval _ _ = _ from f2] at this
  · have := tw (o := 1768) (v := .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.var 19) (.var 25)) (.lit 1)) (.bin .xor .W64 (.var 20) (.var 24))) (by decide +kernel)
    rw [show Sym.eval _ _ = _ from (fx _ _).trans (by rw [f0, f1])] at this
    rwa [show tf c.m0 1760 + 8#64 = gf c.m0 1768 from (gf_add c.m0 1760 8).symm]
  · have := tw (o := 1728) (v := .bin .xor .W64 (.bin .xor .W64 (.var 21) (.var 23)) (.bin .xor .W64 (.bin .xor .W64 (.var 19) (.var 25)) (.lit 1))) (by decide +kernel)
    rwa [show Sym.eval _ _ = _ from (fx _ _).trans (by rw [f2, f0, BitVec.xor_comm])] at this
  · have := tw (o := 1736) (v := .bin .xor .W64 (.bin .xor .W64 (.var 21) (.var 23)) (.bin .xor .W64 (.var 20) (.var 24))) (by decide +kernel)
    rw [show Sym.eval _ _ = _ from (fx _ _).trans (by rw [f2, f1, BitVec.xor_comm])] at this
    rwa [show tf c.m0 1728 + 8#64 = gf c.m0 1736 from (gf_add c.m0 1728 8).symm]

#guard_axioms spread

end ProverAsm.Bus.X64.Table.Prove.Spread
