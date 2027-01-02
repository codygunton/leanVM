module

public import ProverAsm.Bus.X64.Table.Prove.RoundKeep
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Head.Walks
import all ProverAsm.Bus.X64.Table.Prove.Head.Walks
import ProverAsm.Heavy

/-!
# The head of a round (1303 to 1331)

`head`: from the head of the loop over the rounds to the head of the loop over the tables' messages, no table done. The code computes the numbers of the round's variable. Its test of the variable against the bus's
point fails: the point has a coordinate for each round.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Head

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

set_option Elab.async false

/-- The ranges that the walk writes. -/
abbrev lim : List (Nat × Nat) := [(256, 264), (1944, 1952), (576, 584), (152, 160), (680, 688), (536, 544), (1928, 1936), (1664, 1680)]

/-- The round's variable, as the code computes it. -/
abbrev varS : Sym := .bin .add .W64 (.var 19) (.un .not .W64 (.var 20))

/-- Three times the variable. -/
abbrev tripleS : Sym := .bin .add .W64 varS (.bin .mul .W64 varS (.lit 2))

/-- The variable as a shift. -/
abbrev shiftS : Sym := .bin .and .W32 (.un .not .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 20)) (.var 19))) (.lit 63)

/-- The variable's value, from the numbers of rounds. -/
abbrev varV (N R : BitVec 64) : BitVec 64 := BinOp.add.apply .W64 N (UnOp.not.apply .W64 R)

/-- Three times it. -/
abbrev tripleV (N R : BitVec 64) : BitVec 64 := BinOp.add.apply .W64 (varV N R) (BinOp.mul.apply .W64 (varV N R) (BitVec.ofNat 64 2))

/-- The shift. -/
abbrev shiftV (N R : BitVec 64) : BitVec 64 := BinOp.and.apply .W32 (UnOp.not.apply .W32 (BinOp.sub.apply .W32 (UnOp.trunc.apply .W32 R) N)) (BitVec.ofNat 64 63)

/-- The code's numbers of round `r`. -/
theorem nums : ∀ n < 56, ∀ r < n, varV (BitVec.ofNat 64 n) (BitVec.ofNat 64 r) = BitVec.ofNat 64 (n - 1 - r) ∧ tripleV (BitVec.ofNat 64 n) (BitVec.ofNat 64 r) = BitVec.ofNat 64 (3 * (n - 1 - r)) ∧
    BinOp.mul.apply .W64 (tripleV (BitVec.ofNat 64 n) (BitVec.ofNat 64 r)) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (24 * (n - 1 - r)) ∧ shiftV (BitVec.ofNat 64 n) (BitVec.ofNat 64 r) = BitVec.ofNat 64 (n - 1 - r) ∧
      BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (shiftV (BitVec.ofNat 64 n) (BitVec.ofNat 64 r)) = BitVec.ofNat 64 (2 ^ (n - 1 - r)) := by decide +kernel

/-- **From the head of a round to its first message.** -/
public theorem head [Host] {c : TCall} {k r : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} (he : Entry c)
    (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 1303 (RoundCut c r σ' lines P d sp bytes pv) (At k 1331 (MsgCut c r 0 σ' lines P d sp bytes pv)) := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.rounds.body.keptC H
  obtain ⟨h6, hl⟩ := he.sizes h.lt.le h.run
  have hn := he.small
  have hz : c.a.n ≤ c.a.zeta.length := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt := h.lt
  have hm : varAt c.a r = c.a.n - 1 - r := rfl
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums c.a.n hn r hlt
  rw [← hm] at n1 n2 n3 n4 n5
  let N : BitVec 64 := BitVec.ofNat 64 c.a.n
  let R : BitVec 64 := BitVec.ofNat 64 r
  let Z : BitVec 64 := BitVec.ofNat 64 c.a.zeta.length
  let vs : List (BitVec 64) := [N, R, reg c.m0 .rdx, Z, P.tables, (F192.ofE d.claim).c2, (F192.ofE d.k).c2]
  have hrs : headT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have wz := h.rounds.words2.zeta
  let env := headT.envAt k (gh c vs) m
  have hzl : c.a.zeta.length < 2 ^ 64 := by have := wz.len.2; rw [← this]; exact wordOf_lt_pow _ _ 8
  refine table_walk (st := ⟨m, _⟩) H hk h.rounds.body.rbp hp wHead hrs trivial trivial rfl rfl ⟨h.rdx, h.rbx, h.rcx, h.r15, h.rax, trivial⟩
    ⟨frame_in H hrs (.of h.rounds.words1.tables.2.1 rfl), frame_in H hrs (.ofNat h.rounds.words1.tables.2.2), frame_in H hrs (.of wz.ptr rfl), frame_in H hrs (.ofNat wz.len), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (bs := [(1664, 16)]) rfl (by decide) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, lim, depth c.m0, by decide +kernel, by omega, fun st1 hl1 _ _ _ ↦ ?_⟩, ⟨8, lim, depth c.m0, by decide +kernel, by omega, fun st1 hl1 _ k1 s1 ↦ .done _ (.inl ⟨hl1.2.2, ?_⟩)⟩, trivial⟩
  · have hx := hl1.2.1.1
    change (!CmpOp.ult.apply .W64 (varS.eval env) Z) = true at hx
    rw [show varS.eval env = _ from n1, ult64, ofNat_word (show varAt c.a r < 2 ^ 64 by omega), show Z.toNat = _ from ofNat_word hzl, decide_eq_true (by omega)] at hx
    cases hx
  have tw := fun {o v} (hx : hasWord headT wHead.S1 0 (o + 8) v = true) ↦ tmpl_word H hrs hl1 (o := o) (v := v) hx
  have rg := fun {q v} (hx : wHead.S1.reg q = some v) ↦ tmpl_reg hl1 hx
  have vz : ∀ q, vlookup q wHead.S1.vregs = some [.lit 0, .lit 0] → Mm st1.data q 0#64 0#64 := fun q hq ↦ by
    have := hl1.1.vregs q _ hq
    exact ⟨this 0 (by decide), this 1 (by decide)⟩
  have hpv : ∀ b ∈ pv.block 1, b ∈ P.blocks c.a.n ++ pv.block 1 := fun _ hb ↦ List.mem_append_right _ hb
  have hR := h.rounds.stay (h.rounds.body.stay he H s1 k1 hpv) s1 h6.le hl.le fun _ hb ↦ List.mem_append_left _ hb
  have h24 : reg c.m0 .rdx + BitVec.ofNat 64 (24 * varAt c.a r) = BinOp.add.apply .W64 (reg c.m0 .rdx) (BinOp.mul.apply .W64 (tripleS.eval env) (BitVec.ofNat 64 8)) := by
    rw [add64]
    exact congrArg _ n3.symm
  have q5 : (Sym.bin .shl .W64 (.lit 1) shiftS).eval env = BitVec.ofNat 64 (2 ^ varAt c.a r) := n5
  have q1 : varS.eval env = BitVec.ofNat 64 (varAt c.a r) := n1
  have q2 : tripleS.eval env = BitVec.ofNat 64 (3 * varAt c.a r) := n2
  have q4 : shiftS.eval env = BitVec.ofNat 64 (varAt c.a r) := n4
  have q3 : (Sym.bin .add .W64 (.var 21) (.bin .mul .W64 tripleS (.lit 8))).eval env = reg c.m0 .rdx + BitVec.ofNat 64 (24 * varAt c.a r) := h24.symm
  have e2 : (BitVec.ofNat 64 (2 ^ varAt c.a r)).toNat = 2 ^ varAt c.a r := ofNat_word (by have := he.half_lt r; omega)
  refine ⟨by decide, h.run, hR, ⟨hlt, ?_, ?_, ⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ⟨low_stay h.sums.k s1, low_stay h.sums.claim s1, low_stay h.sums.waiting.1 s1, s1.word (os := [1272]) (by decide) (by decide) h.sums.waiting.2⟩,
    rg (v := .var 25) (by decide +kernel), ?_, vz _ (by decide +kernel), ⟨?_, ?_⟩, vz _ (by decide +kernel)⟩
  · have := tw (o := 152) (v := .bin .shl .W64 (.lit 1) shiftS) (by decide +kernel)
    change ProverAsm.Runtime.WordAt _ _ 8 (Sym.eval env _).toNat at this
    rwa [q5, e2] at this
  · have := tw (o := 536) (v := .bin .add .W64 (.var 21) (.bin .mul .W64 tripleS (.lit 8))) (by decide +kernel)
    change ProverAsm.Runtime.WordAt _ _ 8 (Sym.eval env _).toNat at this
    rwa [q3] at this
  · have := tw (o := 680) (v := varS) (by decide +kernel)
    change ProverAsm.Runtime.WordAt _ _ 8 (Sym.eval env _).toNat at this
    rwa [q1, ofNat_word (show varAt c.a r < 2 ^ 64 by omega)] at this
  · have := tw (o := 1944) (v := shiftS) (by decide +kernel)
    change ProverAsm.Runtime.WordAt _ _ 8 (Sym.eval env _).toNat at this
    rwa [q4, ofNat_word (show varAt c.a r < 2 ^ 64 by omega)] at this
  · have := tw (o := 1928) (v := .var 20) (by decide +kernel)
    rwa [show Sym.eval _ (.var 20) = R from rfl, show R.toNat = r from ofNat_word (by omega)] at this
  · have := tw (o := 576) (v := tripleS) (by decide +kernel)
    change ProverAsm.Runtime.WordAt _ _ 8 (Sym.eval env _).toNat at this
    rwa [q2, ofNat_word (show 3 * varAt c.a r < 2 ^ 64 by omega)] at this
  · exact (rg (v := .bin .add .W64 (.var 21) (.bin .mul .W64 tripleS (.lit 8))) (by decide +kernel)).trans q3
  · exact (rg (v := varS) (by decide +kernel)).trans q1
  · exact (rg (v := .var 23) (by decide +kernel)).trans (BitVec.add_zero _).symm
  · exact (rg (v := .bin .add .W64 (.var 23) (.lit 1344)) (by decide +kernel)).trans (add64 _ _)
  · exact tw (o := 256) (v := .var 24) (by decide +kernel)
  · exact tw (o := 1664) (v := .lit 0) (by decide +kernel)
  · have := tw (o := 1672) (v := .lit 0) (by decide +kernel)
    rwa [show tf c.m0 1664 + 8#64 = gf c.m0 1672 from (gf_add c.m0 1664 8).symm]

#guard_axioms head

end ProverAsm.Bus.X64.Table.Prove.Head
