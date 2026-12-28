module

public import ProverX64V3Clmul.Hints.New.Blocks
import Common.Generator.PowN

/-!
# `GPow::new`: the powers' loop

The loop at `b4`–`b22` computes `g^i` for `i` from `1` to `63` by its bits (`g^(i mod 2^b)` after
bit `b`, times `g^(2^b)` when bit `b` is set) and stores it at the frame's `768 + 8 i`.

- `LC`: the loop's context (RSP `B`, the lookup at `la`, the state `d0` at the loop's entry);
  `LoopAt k L o i v`: at directive `o`, index `i`, `g`-power `v` in RCX, the powers below `i` stored.
- `head_step` (`b5`, `b6`, bit `0`), `bit_step` (a bit's three blocks, generic), `top_step` (`b22`),
  `store_step` (`b4`), and `loop`: from the head with index `i`, the loop's exit with the 64 powers.
-/

namespace ProverX64V3Clmul.Hints.NewProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Model.Hints LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowNew ProverAsm.FieldE ProverX64V3Clmul.Hints.ExtendProof
open ProverX64V3Clmul.Field.Inv (spillVec maskT)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open NativeRustcX64.Sym.Cfg (vlookup_mem)

public section

/-- The loop's multipliers are the powers `g^(2^b)`. -/
theorem kOf_pows : kOf (BitVec.ofNat 64 2) = g ∧ kOf (BitVec.ofNat 64 4) = g ^ 2 ∧
    kOf (BitVec.ofNat 64 16) = g ^ 4 ∧ kOf (BitVec.ofNat 64 256) = g ^ 8 ∧
    kOf (BitVec.ofNat 64 65536) = g ^ 16 ∧ kOf (BitVec.ofNat 64 4294967296) = g ^ 32 := by
  have pow (e w : Nat) (he : e < 2 ^ 64) (hw : powLoopN 64 1 2 e = w) :
      kOf (BitVec.ofNat 64 w) = g ^ e := by
    subst hw
    exact (K.pow_eq_ofBits_powLoopN 2 e he).symm
  exact ⟨rfl, pow 2 4 (by decide) (by decide +kernel), pow 4 16 (by decide) (by decide +kernel),
    pow 8 256 (by decide) (by decide +kernel), pow 16 65536 (by decide) (by decide +kernel),
    pow 32 4294967296 (by decide) (by decide +kernel)⟩

theorem kOf_one : kOf (BitVec.ofNat 64 1) = 1 := rfl



/-- **The loop's product** is `mul64`. -/
theorem eval_mulTS [Host] (env : Env) (hX : VecOk env lkLanes (n := 128) spillVec)
    (a b c : Sym) (hc : c.eval env = BitVec.ofNat 64 27) :
    (mulTS a b c).eval env = mul64 (a.eval env) (b.eval env) := by
  rw [← eval_mulTG env hX a b c hc]
  simp only [mulTS, mulTG, Sym.eval, BinOp.apply, low_W64, ext_W64]
  congr 1
  exact BitVec.xor_comm _ _

/-- The lanes of `vL` evaluate alike where the lookup's words load alike. -/
theorem vL_lanes_eq [Host] {env env' : Env} (h0 : env.load 0 0 8 = env'.load 0 0 8)
    (h8 : env.load 0 8 8 = env'.load 0 8 8) {p : RegMm × List Sym} (hp : p ∈ vL) (j : Nat) :
    (vlaneAt p.2 j).eval env = (vlaneAt p.2 j).eval env' := by
  have hall : ∀ s ∈ p.2, s.eval env = s.eval env' := by
    simp only [vL, lkLanes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Sym.eval, h0, h8]
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD]
  cases hs : p.2[j]? with
  | none => rfl
  | some s => exact hall s (List.mem_of_getElem? hs)

/-- The vector registers of the loop, in any environment whose region 0 is the lookup. -/
def VOK [Host] (la : BitVec 64) (d : MachineData) : Prop :=
  ∀ env : Env, env.base 0 = la → BytesAt env.mem0 la Field.Inv.spillBytes →
    ∀ p ∈ vL, VecOk env p.2 (d.zmms.get512 p.1)

theorem load_spill [Host] {env : Env} {la : BitVec 64} (hb : env.base 0 = la)
    (h : BytesAt env.mem0 la Field.Inv.spillBytes) :
    env.load 0 0 8 = BitVec.ofInt 64 (Int.ofBytes (Field.Inv.spillBytes.take 8)) ∧
      env.load 0 8 8 = BitVec.ofInt 64 (Int.ofBytes (Field.Inv.spillBytes.drop 8)) := by
  rw [← hb] at h
  refine ⟨Env.load_of_bytesAt (by decide) fun i hi ↦ ?_, Env.load_of_bytesAt (by decide) fun i hi ↦ ?_⟩
  · simp only [List.length_take] at hi
    rw [BitVec.add_zero, List.getElem_take]
    exact h i (by simp [Field.Inv.spillBytes]; omega)
  · simp only [List.length_drop] at hi
    rw [List.getElem_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h (8 + i) (by simp [Field.Inv.spillBytes] at hi ⊢; omega)

/-- `VOK` from the vector registers' lanes in one environment with the lookup. -/
theorem vok_of [Host] {la : BitVec 64} {d : MachineData} {env0 : Env} (hb0 : env0.base 0 = la)
    (hl0 : BytesAt env0.mem0 la Field.Inv.spillBytes)
    (h : ∀ p ∈ vL, VecOk env0 p.2 (d.zmms.get512 p.1)) : VOK la d := by
  intro env hb hl p hp j hj
  obtain ⟨a0, a8⟩ := load_spill hb0 hl0
  obtain ⟨b0, b8⟩ := load_spill hb hl
  rw [h p hp j hj]
  exact vL_lanes_eq (a0.trans b0.symm) (a8.trans b8.symm) hp j

/-- The test of bit `p` of AL. -/
theorem bit_eval [Host] {env : Env} {i p : Nat} (hrax : env.regs .rax = BitVec.ofNat 64 i)
    (hb : ∀ i < 64, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 i) (BitVec.ofNat 64 p))
      0#64 = decide (i % (2 * p) < p)) (hi : i < 64) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit p)) (.lit 0)).eval env =
      decide (i % (2 * p) < p) := by
  simp only [SBool.eval, Sym.eval, hrax]
  exact hb i hi

theorem lt_eval [Host] {env : Env} {i p : Nat} (hrax : env.regs .rax = BitVec.ofNat 64 i) (hi : i < 64)
    (hp : p < 2 ^ 64) : (SBool.cmp .ult .W64 (.reg .rax) (.lit p)).eval env = decide (i < p) := by
  simp only [SBool.eval, Sym.eval, hrax]
  exact ult_ofNat (by omega) hp

end

/-! ## The loop's states -/

@[expose] public section

/-- The loop's context: RSP, the lookup's address, the state at the loop's entry. -/
structure LC where
  run : RunCfg
  B : BitVec 64
  la : BitVec 64
  d0 : MachineData

/-- The context's facts. -/
structure LC.Ok [Host] (L : LC) : Prop where
  ok : L.run.Ok
  lkR : ∀ i < 16, ∀ d, L.run.Rd d (L.la + BitVec.ofNat 64 i)
  pwM : ∀ j < 512, L.run.Mine (L.B + BitVec.ofNat 64 (768 + j))
  la_eq : L.la = addrOf lookupLabel
  nw : L.B.toNat + 1280 ≤ 2 ^ 64
  map : ∀ j < 512, (L.d0.dmem.get? (L.B + BitVec.ofNat 64 (768 + j))).isSome
  lk : BytesAt L.d0.dmem L.la Field.Inv.spillBytes
  lk16 : L.la.toNat % 16 = 0
  lknw : L.la.toNat + 16 ≤ 2 ^ 64
  apart : L.la.toNat + 16 ≤ L.B.toNat + 768 ∨ L.B.toNat + 1280 ≤ L.la.toNat

/-- The word of `g^j`. -/
abbrev powA (L : LC) (j : Nat) : BitVec 64 := L.B + BitVec.ofNat 64 (768 + 8 * j)

/-- The powers' 512 bytes, as numbers. -/
def InPows (L : LC) (q : BitVec 64) : Prop :=
  L.B.toNat + 768 ≤ q.toNat ∧ q.toNat < L.B.toNat + 1280

/-- The powers below `n` stored. -/
def Powers (L : LC) (n : Nat) (d : DataMem) : Prop :=
  ∀ j < n, WordAt d (powA L j) 8 (g ^ j).lane.toNat

variable [Host]

/-- **In the loop**, at directive `o`, index `i`, RCX `v`. -/
structure LoopAt (k : Nat) (L : LC) (o i : Nat) (v : K) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + o)
  lt : i < 64
  rsp : rspOf st.data = L.B
  rax : reg st.data .rax = BitVec.ofNat 64 i
  rcx : kOf (reg st.data .rcx) = v
  regs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st.data r = reg L.d0 r
  vok : VOK L.la st.data
  df : st.data.df = false
  kept : Kept L.d0.dmem st.data.dmem
  same : SameOutside L.d0.dmem st.data.dmem (InPows L)
  pows : Powers L i st.data.dmem

/-- **The loop's exit** with the 64 powers. -/
structure LoopEnd (k : Nat) (L : LC) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b25Offset)
  rsp : rspOf st.data = L.B
  regs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st.data r = reg L.d0 r
  df : st.data.df = false
  kept : Kept L.d0.dmem st.data.dmem
  same : SameOutside L.d0.dmem st.data.dmem (InPows L)
  pows : Powers L 64 st.data.dmem

/-- The loop's environment at a state, index `i`. -/
abbrev envL (L : LC) (i : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(L.la, 16), (powA L i, 8)] (fun _ ↦ 0) 0

end

/-! ## A block of the loop -/

public section

variable [Host] {k : Nat} {L : LC}

theorem powA_toNat (hL : L.Ok) {j : Nat} (hj : j < 64) : (powA L j).toNat = L.B.toNat + 768 + 8 * j :=
  by rw [toNat_add_of_lt (by have := hL.nw; omega)]; omega

theorem powA_byte (hL : L.Ok) {j i : Nat} (hj : j < 64) (hi : i < 8) :
    (powA L j + BitVec.ofNat 64 i).toNat = L.B.toNat + 768 + 8 * j + i := by
  have := powA_toNat hL hj
  rw [toNat_add_of_lt (by have := hL.nw; omega), this]

theorem LoopAt.lk (hL : L.Ok) {o i : Nat} {v : K} {st : MachineState} (h : LoopAt k L o i v st) :
    BytesAt st.data.dmem L.la Field.Inv.spillBytes := fun j hj ↦ by
  have hj' : j < 16 := by simpa [Field.Inv.spillBytes] using hj
  rw [h.same _ fun ⟨h1, h2⟩ ↦ by
    rw [toNat_add_of_lt (by have := hL.lknw; omega)] at h1 h2
    have := hL.apart; omega]
  exact hL.lk j hj

theorem envL_wf (hL : L.Ok) {o i : Nat} {v : K} {st : MachineState} (h : LoopAt k L o i v st) :
    (envL L i st.data).WF := by
  have hlk := h.lk hL
  have he := powA_toNat hL h.lt
  have := hL.nw
  have := hL.apart
  have := hL.lknw
  have := h.lt
  have he' : (powA L i, 8).1.toNat = L.B.toNat + 768 + 8 * i := he
  refine Env.wf_of ⟨⟨fun j hj ↦ ?_, hL.lknw⟩, ⟨fun j hj ↦ ?_, by unfold NoWrap; omega⟩, trivial⟩ ?_
  · show (st.data.dmem.get? (L.la + BitVec.ofNat 64 j)).isSome = true
    rw [hlk j (by simpa [Field.Inv.spillBytes] using hj)]; rfl
  · show (st.data.dmem.get? (powA L i + BitVec.ofNat 64 j)).isSome = true
    rw [powA, add_off, show 768 + 8 * i + j = 768 + (8 * i + j) by omega]
    exact h.kept _ (hL.map _ (by omega))
  · simp only [envL, Env.ofMachine_regions, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true, Apart,
      IsEmpty.forall_iff, implies_true]
    omega

theorem envL_in (hL : L.Ok) {i : Nat} (hi : i < 64) (d : MachineData) : L.run.HasAll d.dmem [0] (envL L i d).regions :=
  .cons (.of_rd (by decide) fun j hj ↦ hL.lkR j hj _) (.cons (.of_mine fun j hj ↦ by
    rw [powA, ExtendProof.add_off, show 768 + 8 * i + j = 768 + (8 * i + j) by omega]
    exact hL.pwM _ (by omega)) .nil)

theorem loop_match (hL : L.Ok) {o i : Nat} {v : K} {st : MachineState} (h : LoopAt k L o i v st) :
    Match (envL L i st.data) loopS st.data := by
  have hlk := h.lk hL
  have hm := match_ofMachine (m := st.data) (regions := [(L.la, 16), (powA L i, 8)])
    (vars := fun _ ↦ 0) (ret := 0) (sregions := [16, 8]) (known := [])
    (labels := [(lookupLabel, 0)]) (bounds := [alignFact 0 16]) (aliases := [(eltS, 1, 0)])
    ⟨rfl, rfl, trivial⟩ trivial ⟨hL.la_eq, trivial⟩ ⟨align_eval hL.lk16, trivial⟩ ⟨?_, trivial⟩
  · exact { hm with vregs := fun r ls hr ↦ h.vok _ rfl hlk _ (vlookup_mem hr) }
  · show (Sym.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.bin .mul .W64 (.reg .rax) (.lit 8)))
      (.lit 768)).eval (envL L i st.data) = powA L i + BitVec.ofInt 64 0
    have e1 : (envL L i st.data).regs .rsp = L.B := h.rsp
    have e2 : (envL L i st.data).regs .rax = BitVec.ofNat 64 i := h.rax
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, e1, e2]
    rw [mul8_ofNat, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, powA, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.add_comm]

/-- **After a block that keeps the loop's state**: the same index, RCX `v'`, at `o'`. -/
theorem keeps_next (hL : L.Ok) {o i : Nat} {v : K} {st : MachineState} (h : LoopAt k L o i v st)
    {S' : SState} (hK : Keeps S') {st' : MachineState} (hm : Match (envL L i st.data) S' st'.data)
    (hdf : st'.data.df = st.data.df) {o' : Nat} (hpc : st'.pc = Host.addrOf (k + o')) {v' : K}
    (hv : kOf (reg st'.data .rcx) = v') : LoopAt k L o' i v' st' := by
  have hwf := envL_wf hL h
  unfold Keeps at hK
  obtain ⟨hK1, hK2, hK3⟩ := hK
  have hr : ∀ r ∈ loopKept, reg st'.data r = reg st.data r := fun r hr ↦ hm.regs _ _ (hK2 r hr)
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq hwf hK1
  refine ⟨hpc, h.lt, (hr .rsp (by simp [loopKept])).trans h.rsp,
    (hr .rax (by simp [loopKept])).trans h.rax, hv, fun r hr' ↦ ?_,
    vok_of (env0 := envL L i st.data) rfl (h.lk hL) fun p hp ↦ hm.vregs _ _ (hK3 p hp),
    hdf.trans h.df, hd ▸ h.kept, hd ▸ h.same, hd ▸ h.pows⟩
  rw [hr r (by simp only [loopKept, List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; tauto)]
  exact h.regs r hr'

/-- The lookup's lanes in the loop's environment. -/
theorem lk_ok (hL : L.Ok) {o i : Nat} {v : K} {st : MachineState} (h : LoopAt k L o i v st) :
    VecOk (envL L i st.data) lkLanes (n := 128) spillVec :=
  vecOk_spill _ (r := 0) (h.lk hL)

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {L : LC}

/-- `b5`, `b6`: bit `0`. -/
theorem head_step (hp : Placed code k) (hL : L.Ok) {i : Nat} {v : K}
    {st : MachineState} (h : LoopAt k L b5Offset i v st) :
    Eventually L.run.tr (LoopAt k L b7Offset i (g ^ (i % 2))) st := by
  have hwf := envL_wf hL h
  refine run_blkRo hL.ok [0] (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) q5_ro hwf rfl (envL_in hL h.lt _)
    (fun _ h ↦ by rw [q5_exit] at h; cases h) h.pc (loop_match hL h) fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q5_exit] at hpc1
  simp only [PcOk] at hpc1
  rw [bit_eval (p := 1) h.rax (by decide) h.lt] at hpc1
  by_cases hb : i % 2 < 1
  · simp only [hb, decide_true, ↓reduceIte] at hpc1
    refine .done _ (keeps_next hL h q5_keeps hm1 hdf1 (hpc1.trans (by rw [hp.label label_4_at, label_4_eq])) ?_)
    rw [show reg st1.data .rcx = _ from hm1.regs _ _ q5_rcx, show i % 2 = 0 by omega]
    rfl
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    refine run_blkRo hL.ok [0] (b6_in_code.trans hp.1 (List.cons_ne_nil _ _)) q6_ro hwf rfl (envL_in hL h.lt _)
      (fun _ h ↦ by rw [q6_exit] at h; cases h) (hpc1.trans (by rw [Nat.add_assoc, b5_next])) hm1
      fun st2 hm2 hpc2 hdf2 ↦ ?_
    rw [q6_exit] at hpc2
    refine .done _ (keeps_next hL h q6_keeps hm2 (hdf2.trans hdf1)
      (hpc2.trans (by rw [Nat.add_assoc, b6_next])) ?_)
    rw [show reg st2.data .rcx = _ from hm2.regs _ _ q6_rcx, eval_mulTS _ (lk_ok hL h) _ _ _ rfl, show i % 2 = 1 by omega]
    simp only [Sym.eval]
    rw [kOf_mul64, kOf_one, kOf_pows.1, one_mul, pow_one]

/-- **A bit's three blocks**, generic: `K` (`i < p`: on to the store), `T` (bit `p` clear: on to
`oN`), `M` (the product by `g^p`, on to `oN`). -/
theorem bit_step (hL : L.Ok) (h22 : Kraken.label! label_22 = Host.addrOf (k + b4Offset))
    {p c : Nat} {Kb Tb Mb : List Directive} {oK oT oM oN : Nat} {SK ST SM : SState} {lT : Label}
    (hKin : Kb.IsInfixAt Host.prog (k + oK))
    (hKx : exec Kb { loopS with roRegions := [0] } = some ({ SK with roRegions := [0] },
      .cond (.cmp .ult .W64 (.reg .rax) (.lit p)) label_22) ∧ SK.roRegions = [])
    (hKk : Keeps SK) (hKc : SK.reg .rcx = some (.reg .rcx)) (hKn : oK + Kb.length = oT)
    (hTin : Tb.IsInfixAt Host.prog (k + oT))
    (hTx : exec Tb { loopS with roRegions := [0] } = some ({ ST with roRegions := [0] },
      .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit p)) (.lit 0)) lT) ∧ ST.roRegions = [])
    (hTk : Keeps ST) (hTc : ST.reg .rcx = some (.reg .rcx)) (hTn : oT + Tb.length = oM)
    (hlT : Kraken.label! lT = Host.addrOf (k + oN))
    (hMin : Mb.IsInfixAt Host.prog (k + oM)) (hMx : exec Mb { loopS with roRegions := [0] } = some ({ SM with roRegions := [0] }, .fall) ∧ SM.roRegions = [])
    (hMk : Keeps SM) (hMc : SM.reg .rcx = some (mulTG lkLanes (.reg .rcx) (.lit c) (.lit 27)))
    (hMn : oM + Mb.length = oN)
    (hp : p ≤ 32) (hc : kOf (BitVec.ofNat 64 c) = g ^ p)
    (hbits : ∀ i < 64, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 i) (BitVec.ofNat 64 p))
      0#64 = decide (i % (2 * p) < p))
    (hclr : ∀ i < 64, i % (2 * p) < p → i % (2 * p) = i % p)
    (hset : ∀ i < 64, ¬ i % (2 * p) < p → i % (2 * p) = i % p + p)
    {i : Nat} {st : MachineState} (h : LoopAt k L oK i (g ^ (i % p)) st) :
    Eventually L.run.tr (fun st' ↦ LoopAt k L b4Offset i (g ^ i) st' ∨
      LoopAt k L oN i (g ^ (i % (2 * p))) st') st := by
  refine run_blkRo hL.ok [0] hKin hKx (envL_wf hL h) rfl (envL_in hL h.lt _) (fun _ h ↦ by cases h) h.pc (loop_match hL h)
    fun st1 hm1 hpc1 hdf1 ↦ ?_
  have hrcx1 : kOf (reg st1.data .rcx) = g ^ (i % p) := by
    rw [show reg st1.data .rcx = _ from hm1.regs _ _ hKc]; exact h.rcx
  simp only [PcOk] at hpc1
  rw [lt_eval h.rax h.lt (by omega)] at hpc1
  by_cases hlt : i < p
  · simp only [hlt, decide_true, ↓reduceIte] at hpc1
    refine .done _ (.inl (keeps_next hL h hKk hm1 hdf1 (hpc1.trans h22) ?_))
    rw [hrcx1, Nat.mod_eq_of_lt hlt]
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have h1 := keeps_next hL h hKk hm1 hdf1 (hpc1.trans (by rw [Nat.add_assoc, hKn])) hrcx1
  refine run_blkRo hL.ok [0] hTin hTx (envL_wf hL h1) rfl (envL_in hL h1.lt _) (fun _ h ↦ by cases h) h1.pc (loop_match hL h1)
    fun st2 hm2 hpc2 hdf2 ↦ ?_
  have hrcx2 : kOf (reg st2.data .rcx) = g ^ (i % p) := by
    rw [show reg st2.data .rcx = _ from hm2.regs _ _ hTc]; exact h1.rcx
  simp only [PcOk] at hpc2
  rw [bit_eval h1.rax hbits h.lt] at hpc2
  by_cases hb : i % (2 * p) < p
  · simp only [hb, decide_true, ↓reduceIte] at hpc2
    refine .done _ (.inr (keeps_next hL h1 hTk hm2 hdf2 (hpc2.trans hlT) ?_))
    rw [hrcx2, hclr i h.lt hb]
  simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
  have h2 := keeps_next hL h1 hTk hm2 hdf2 (hpc2.trans (by rw [Nat.add_assoc, hTn])) hrcx2
  refine run_blkRo hL.ok [0] hMin hMx (envL_wf hL h2) rfl (envL_in hL h2.lt _) (fun _ h ↦ by cases h) h2.pc (loop_match hL h2)
    fun st3 hm3 hpc3 hdf3 ↦ ?_
  refine .done _ (.inr (keeps_next hL h2 hMk hm3 hdf3 (hpc3.trans (by rw [Nat.add_assoc, hMn])) ?_))
  rw [show reg st3.data .rcx = _ from hm3.regs _ _ hMc, eval_mulTG _ (lk_ok hL h2) _ _ _ rfl,
    kOf_mul64]
  simp only [Sym.eval]
  rw [show kOf ((envL L i st2.data).regs .rcx) = _ from h2.rcx, hc, ← pow_add, hset i h.lt hb]

/-- `b22`: `i < 64`, on to the store. -/
theorem top_step (hp : Placed code k) (hL : L.Ok) {i : Nat} {st : MachineState}
    (h : LoopAt k L b22Offset i (g ^ (i % 64)) st) :
    Eventually L.run.tr (LoopAt k L b4Offset i (g ^ i)) st := by
  refine run_blkRo hL.ok [0] (b22_in_code.trans hp.1 (List.cons_ne_nil _ _)) k6_ro (envL_wf hL h) rfl (envL_in hL h.lt _)
    (fun _ h ↦ by rw [k_exits.2.2.2.2.2] at h; cases h) h.pc (loop_match hL h) fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [k_exits.2.2.2.2.2] at hpc1
  simp only [PcOk] at hpc1
  rw [lt_eval h.rax h.lt (by omega)] at hpc1
  simp only [h.lt, decide_true, ↓reduceIte] at hpc1
  refine .done _ (keeps_next hL h loop_keeps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hm1 hdf1
    (hpc1.trans (by rw [hp.label label_22_at, label_22_eq])) ?_)
  rw [show reg st1.data .rcx = _ from hm1.regs _ _ kt_rcx.2.2.2.2.2.2.2.2.2.2, ← Nat.mod_eq_of_lt h.lt]
  exact h.rcx

omit [Host] in
theorem written_b4 [Host] {i : Nat} {d : MachineData} {q : BitVec 64} (hw : Written (envL L i d) q4.out q) :
    (powA L i).toNat ≤ q.toNat ∧ q.toNat < (powA L i).toNat + 8 := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
  rw [q4_mem, List.mem_singleton] at hw
  subst hw
  simp only [envL, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- `b4`: the store of `g^i`, `i + 1`; the loop's exit at `64`. -/
theorem store_step (hp : Placed code k) (hL : L.Ok) {i : Nat} {st : MachineState}
    (h : LoopAt k L b4Offset i (g ^ i) st) :
    Eventually L.run.tr (fun st' ↦ LoopEnd k L st' ∨ ∃ v, LoopAt k L b5Offset (i + 1) v st')
      st := by
  have hwf := envL_wf hL h
  have := hL.nw
  have hlt := h.lt
  refine run_blkRo hL.ok [0] (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) q4_ro hwf rfl (envL_in hL h.lt _)
    (fun _ h ↦ by rw [q4_exit] at h; cases h) h.pc (loop_match hL h) fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q4_exit] at hpc1
  obtain ⟨hrax, hkr⟩ := q4_regs
  have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg L.d0 r :=
    fun r hr' ↦ by
      rw [show reg st1.data r = _ from hm1.regs _ _ (hkr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))]
      exact h.regs r hr'
  have hrsp : rspOf st1.data = L.B := (hm1.regs _ _ (hkr .rsp (by simp))).trans h.rsp
  have erax : reg st1.data .rax = BitVec.ofNat 64 (i + 1) := by
    rw [show reg st1.data .rax = _ from hm1.regs _ _ hrax]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (envL L i st.data).regs .rax = _ from h.rax, ← BitVec.ofNat_add]
  have hpa := powA_toNat hL hlt
  -- memory: only `g^i`'s word written
  have hout : ∀ q, ¬ ((powA L i).toNat ≤ q.toNat ∧ q.toNat < (powA L i).toNat + 8) →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hm1.get?_mem0 hwf fun hw ↦ hq (written_b4 hw)
  have hword : WordAt st1.data.dmem (powA L i) 8 (g ^ i).lane.toNat := by
    have := wordAt_write hm1 (r := 1) (o := 0) rfl (by decide) q4_word
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← h.rcx]
    exact this
  have hsame : SameOutside L.d0.dmem st1.data.dmem (InPows L) := fun q hq ↦ by
    rw [hout q fun ⟨h1, h2⟩ ↦ hq ⟨by omega, by omega⟩]
    exact h.same q hq
  have hpows : Powers L (i + 1) st1.data.dmem := fun j hj ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · refine (h.pows j hj).of_agree fun b hb ↦ hout _ fun ⟨h1, h2⟩ ↦ ?_
      rw [powA_byte hL (by omega) hb] at h1 h2
      omega
    · exact hword
  have hkept : Kept L.d0.dmem st1.data.dmem := fun q hq ↦ by
    have := hm1.kept hwf q
    exact this (h.kept q hq)
  simp only [PcOk] at hpc1
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 64)).eval (envL L i st.data) =
      decide (i + 1 = 64) := by
    simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (envL L i st.data).regs .rax = _ from h.rax, ← BitVec.ofNat_add]
    exact eq_ofNat (by omega) (by omega)
  rw [hc] at hpc1
  by_cases h64 : i + 1 = 64
  · simp only [h64, decide_true, ↓reduceIte] at hpc1
    exact .done _ (.inl ⟨hpc1.trans (by rw [hp.label label_23_at, label_23_eq]), hrsp, hr,
      hdf1.trans h.df, hkept, hsame, h64 ▸ hpows⟩)
  · simp only [h64, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact .done _ (.inr ⟨_, hpc1.trans (by rw [Nat.add_assoc, b4_next]), by omega, hrsp, erax, rfl,
      hr, vok_of (env0 := envL L i st.data) rfl (h.lk hL) fun p hp ↦ hm1.vregs _ _ (q4_vregs p hp),
      hdf1.trans h.df, hkept, hsame, hpows⟩)

/-- **The powers' loop**, from its head with index `i`. -/
theorem loop (hp : Placed code k) (hL : L.Ok) :
    ∀ n i (v : K) (st : MachineState), 64 - i = n → LoopAt k L b5Offset i v st →
      Eventually L.run.tr (LoopEnd k L) st := by
  have h22 : Kraken.label! label_22 = Host.addrOf (k + b4Offset) := by
    rw [hp.label label_22_at, label_22_eq]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := kOf_pows
  obtain ⟨ek1, ek2, ek3, ek4, ek5, -⟩ := k_exits
  obtain ⟨et1, et2, et3, et4, et5⟩ := t_exits
  obtain ⟨em1, em2, em3, em4, em5⟩ := m_exits
  obtain ⟨cm1, cm2, cm3, cm4, cm5⟩ := m_rcx
  obtain ⟨kk1, kt1, km1, kk2, kt2, km2, kk3, kt3, km3, kk4, kt4, km4, kk5, kt5, km5, -⟩ := loop_keeps
  obtain ⟨ck1, ct1, ck2, ct2, ck3, ct3, ck4, ct4, ck5, ct5, -⟩ := kt_rcx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i v st hn h
  have toStore : ∀ st', LoopAt k L b4Offset i (g ^ i) st' → Eventually L.run.tr (LoopEnd k L) st' :=
    fun st' h' ↦ (store_step hp hL h').bindR fun st'' h'' ↦
      h''.elim (fun e ↦ .done _ e) fun ⟨v', h3⟩ ↦ ih (64 - (i + 1)) (by have := h.lt; omega) _ _ _ rfl h3
  refine (head_step hp hL h).bindR fun s1 h1 ↦ ?_
  refine (bit_step (p := 2) hL h22 (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) (ek1 ▸ k1_ro) kk1 ck1
    b7_next (b8_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (et1 ▸ t1_ro) kt1 ct1 b8_next (by rw [hp.label label_7_at, label_7_eq])
    (b9_in_code.trans hp.1 (List.cons_ne_nil _ _)) (em1 ▸ m1_ro) km1 cm1 b9_next (by decide) e2
    (by decide) (by decide) (by decide) h1).bindR fun s2 h2 ↦ h2.elim (toStore s2) fun h2 ↦ ?_
  refine (bit_step (p := 4) hL h22 (b10_in_code.trans hp.1 (List.cons_ne_nil _ _)) (ek2 ▸ k2_ro) kk2 ck2
    b10_next (b11_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (et2 ▸ t2_ro) kt2 ct2 b11_next (by rw [hp.label label_10_at, label_10_eq])
    (b12_in_code.trans hp.1 (List.cons_ne_nil _ _)) (em2 ▸ m2_ro) km2 cm2 b12_next (by decide) e3
    (by decide) (by decide) (by decide) h2).bindR fun s3 h3 ↦ h3.elim (toStore s3) fun h3 ↦ ?_
  refine (bit_step (p := 8) hL h22 (b13_in_code.trans hp.1 (List.cons_ne_nil _ _)) (ek3 ▸ k3_ro) kk3 ck3
    b13_next (b14_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (et3 ▸ t3_ro) kt3 ct3 b14_next (by rw [hp.label label_13_at, label_13_eq])
    (b15_in_code.trans hp.1 (List.cons_ne_nil _ _)) (em3 ▸ m3_ro) km3 cm3 b15_next (by decide) e4
    (by decide) (by decide) (by decide) h3).bindR fun s4 h4 ↦ h4.elim (toStore s4) fun h4 ↦ ?_
  refine (bit_step (p := 16) hL h22 (b16_in_code.trans hp.1 (List.cons_ne_nil _ _)) (ek4 ▸ k4_ro) kk4 ck4
    b16_next (b17_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (et4 ▸ t4_ro) kt4 ct4 b17_next (by rw [hp.label label_16_at, label_16_eq])
    (b18_in_code.trans hp.1 (List.cons_ne_nil _ _)) (em4 ▸ m4_ro) km4 cm4 b18_next (by decide) e5
    (by decide) (by decide) (by decide) h4).bindR fun s5 h5 ↦ h5.elim (toStore s5) fun h5 ↦ ?_
  refine (bit_step (p := 32) hL h22 (b19_in_code.trans hp.1 (List.cons_ne_nil _ _)) (ek5 ▸ k5_ro) kk5 ck5
    b19_next (b20_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (et5 ▸ t5_ro) kt5 ct5 b20_next (by rw [hp.label label_19_at, label_19_eq])
    (b21_in_code.trans hp.1 (List.cons_ne_nil _ _)) (em5 ▸ m5_ro) km5 cm5 b21_next (by decide) e6
    (by decide) (by decide) (by decide) h5).bindR fun s6 h6 ↦ h6.elim (toStore s6) fun h6 ↦ ?_
  exact (top_step hp hL h6).bindR toStore

end

end ProverX64V3Clmul.Hints.NewProof
