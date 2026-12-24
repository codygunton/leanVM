module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Steps
public meta import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Cuts

/-!
# `Vec<F192>::extend_trusted`: from the entry

The entry's walk ends at `fin` (no triples), at `one` (fewer than eight, or the ranges overlapping,
which they do not), at `four` (eight or more), or at the call of `do_reserve_and_handle`, dead: the
count `n` is at most `cap - len` (`count_eq`, `gt_test` of `LayoutTables/Extend`).
-/

namespace ProverX64V3Clmul.Shim.Start.ExtendLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.LibcWitness (wordOf_lt)
open ProverAsm.Bus.X64.LayoutTables.Extend (nS nS_eval gt_test eqv_test slotS slotS_eval)
open ProverX64V3Clmul.Prove.DecodeClosure7Map

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- `cmpq $v, x` with `jb`: the branch is taken when `x` is below `v`. -/
theorem ult_test (x : Sym) (v : Nat) (hv : v < 2 ^ 64) {b : Bool}
    (h : (SBool.cmp .ult .W64 x (.lit v)).eval env = b) : b = true ↔ (x.eval env).toNat < v := by
  rw [← h]
  show CmpOp.apply .ult .W64 (x.eval env) (BitVec.ofNat 64 v) = true ↔ _
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, toNat_ofNat_lt hv]

end

/-- A difference of words, `a - b` for `b ≤ a`. -/
theorem ofNat_sub' {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv_lhs => rw [← Nat.sub_add_cancel h, ofNat_add']
  exact BitVec.add_sub_cancel _ _

/-- The dead call's arithmetic: `n ≤ cap - len`. -/
theorem dead_call_arith {n cap len : Nat} (h : cap - len < n) (hr : len + n ≤ cap) : False := by
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {vs : List UInt8}
  {m0 : MachineData}

/-- The entry's environment. -/
abbrev envE (k : Nat) (m0 : MachineData) : Env := entry.envAt k (g0 48 m0) m0

theorem envE_regions : (envE k m0).regions = [(frm m0, 56), (vecA m0, 24)] :=
  entry_regions 48 [(.rdi, 24)] 108 [] m0

/-- A word of the `Vec` at the entry. -/
theorem envE_load (j : Nat) :
    (envE k m0).load 1 (8 * j) 8 = BitVec.ofNat 64 (fieldOf m0.dmem (vecA m0) j) := by
  rw [load8, Env.base_eq (b := vecA m0) (n := 24) (by rw [envE_regions]; rfl)]
  rfl

theorem envE_rdx : (envE k m0).vars 3 = reg m0 .rdx := by
  show g0 48 m0 Reg64.rdx.idx = _
  rw [g0, entryG_low (by decide), fixedG_reg]

theorem envE_rsi : (envE k m0).vars 4 = srcB m0 := by
  show g0 48 m0 Reg64.rsi.idx = _
  rw [g0, entryG_low (by decide), fixedG_reg]

/-- The source's end, `src + N`. -/
theorem rdx_eq (F : Facts rt S σ vs m0) : reg m0 .rdx = srcB m0 + BitVec.ofNat 64 vs.length :=
  F.rdx

/-- The source's length as the entry computes it, `RDX - RSI`. -/
theorem sub_eval (F : Facts rt S σ vs m0) :
    (Sym.bin .sub .W64 (.var 3) (.var 4)).eval (envE k m0) = BitVec.ofNat 64 vs.length := by
  show BinOp.apply .sub .W64 ((envE k m0).vars 3) ((envE k m0).vars 4) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [envE_rdx, envE_rsi, rdx_eq F, BitVec.add_comm, BitVec.add_sub_cancel]

/-- **The count** at the entry: `n`. -/
theorem nS_val (F : Facts rt S σ vs m0) : nS.eval (envE k m0) = BitVec.ofNat 64 (nOf vs) := by
  have hN := F.N_eq
  have hlt := F.n_lt
  have hn : nOf vs = vs.length / 24 := rfl
  refine nS_eval (p := srcB m0) ?_ envE_rsi (by omega)
  rw [envE_rdx, rdx_eq F]
  show _ + BitVec.ofNat 64 vs.length = _ + BitVec.ofNat 64 (24 * (vs.length / 24))
  rw [← hN]

/-- An empty source: its two ends equal. -/
theorem nil_of_eq (F : Facts rt S σ vs m0) (h : (envE k m0).vars 4 = (envE k m0).vars 3) :
    vs.length = 0 := by
  have h3 := F.rdx
  have hlt : vs.length < 2 ^ 63 := by have := F.room; have := F.cap; have := F.mod; omega
  rw [envE_rdx, envE_rsi] at h
  rw [← h] at h3
  have h0 : BitVec.ofNat 64 vs.length = 0#64 := by
    have e : BitVec.ofNat 64 vs.length = srcB m0 + BitVec.ofNat 64 vs.length - srcB m0 := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [← h3, BitVec.sub_self] at e
    exact e
  have := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  exact this

/-- **`Com` at the entry**: nothing copied. -/
theorem com0 (F : Facts rt S σ vs m0) : Com rt σ vs m0 0 m0 :=
  ⟨F.fpre.1, ⟨F.fpre.2.1.2.1, F.fpre.2.1.2.2.1, F.fpre.2.1.2.2.2.2.1, fun _ h ↦ .inl h⟩,
    HoleKept.refl _, fun i hi ↦ absurd hi (by simp)⟩

/-- The entry's leaves write the frame. -/
theorem entry_cov (F : Facts rt S σ vs m0) {a : BitVec 64} (h : InLim (envE k m0) [(0, 0, 48)] a) :
    InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a :=
  cov_of (w := 0) F (by rw [envE_regions]; rfl) (fun b n hb ↦ by rw [envE_regions] at hb; cases hb)
    (by decide) h

/-- **The entry's leaf into `one`**, before element `0`. -/
theorem entry_one (F : Facts rt S σ vs m0) {st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH entry (fun _ d ↦ d.df = false) (g0 48 m0) ⟨m0, Host.addrOf k⟩)
    (hm : Match (envE k m0) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + one.i))
    (hok : edgeOk2 [(20, .load 1 8 8), (21, nS), (24, .load 1 16 8), (25, .lit 0),
      (22, elemAt (.var 4) (.lit 0)), (23, elemAt (.load 1 8 8) (.load 1 16 8))] entry one 2 Sy
      [(0, 0, 48)] = true)
    (hN : vs.length ≠ 0) : ∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH one (PO rt σ vs m0 0) g' st1 := by
  have hlim : writesWithin Sy [(0, 0, 48)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  refine ⟨_, into_one F hA hm hpc hok (fun a h ↦ entry_cov F h) ⟨?_, F.n_pos hN, rfl, ?_, nS_val F,
    ?_, rfl, ?_, ?_⟩⟩
  · exact com_step F hA hm hlim (com0 F) (fun a h ↦ entry_cov F h) fun i hi ↦ absurd hi (by simp)
  · exact envE_load (j := 1)
  · exact envE_load (j := 2)
  · show (elemAt (.var 4) (.lit 0)).eval (envE k m0) = _
    rw [elemAt_eval]
    show (envE k m0).vars 4 + BitVec.ofNat 64 0 * _ = _
    rw [envE_rsi, src_elem]
  · show (elemAt (.load 1 8 8) (.load 1 16 8)).eval (envE k m0) = _
    rw [elemAt_eval]
    show (envE k m0).load 1 (8 * 1) 8 + (envE k m0).load 1 (8 * 2) 8 * _ = _
    rw [envE_load, envE_load]
    exact dst_elem m0 0

/-- The four-element loop's count `R` as the code computes it. -/
abbrev RS : Sym := .bin .and .W64 (.lit mask4) nS

/-- **The entry's leaf into `four`**, before quadruple `0` of `R = n & mask4`. -/
theorem entry_four (F : Facts rt S σ vs m0) {st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH entry (fun _ d ↦ d.df = false) (g0 48 m0) ⟨m0, Host.addrOf k⟩)
    (hm : Match (envE k m0) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + four.i))
    (hok : edgeOk2 [(20, .load 1 8 8), (21, nS), (26, .lit 0), (27, slotS), (28, RS), (25, RS),
      (24, .bin .add .W64 RS (.load 1 16 8)), (22, .bin .add .W64 (.var 4) (.lit 0)),
      (23, .bin .add .W64 slotS (.lit 0))] entry four 2 Sy [(0, 0, 48)] = true)
    (h8 : 192 ≤ vs.length) :
    ∃ R g', At2 k m0 48 (OutE σ S m0 vs) NoH four (PF rt σ vs m0 R 0) g' st1 := by
  have hlim : writesWithin Sy [(0, 0, 48)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hN := F.N_eq
  have hn8 : 8 ≤ nOf vs := by show 8 ≤ vs.length / 24; omega
  have hlt := F.n_lt
  have hn : nOf vs = vs.length / 24 := rfl
  obtain ⟨hR1, hR2, hR3⟩ := mask4_props hn8 (by omega)
  have hlen : 24 * lenN m0 < 2 ^ 64 := by have := F.room; have := F.cap; omega
  have hRv : RS.eval (envE k m0) = BitVec.ofNat 64 (mask4 &&& nOf vs) := by
    show BinOp.apply .and .W64 (BitVec.ofNat 64 mask4) (nS.eval (envE k m0)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [nS_val F, BitVec.ofNat_and]
  have hdst : slotS.eval (envE k m0) = dstB m0 :=
    slotS_eval (envE_load (j := 1)) (envE_load (j := 2)) hlen
  refine ⟨mask4 &&& nOf vs, _, into_four F hA hm hpc hok (fun a h ↦ entry_cov F h)
    ⟨?_, by omega, hR1, hR2, envE_load (j := 1), nS_val F, hRv, ?_, rfl, hdst, ?_, ?_, ?_⟩⟩
  · exact com_step F hA hm hlim (com0 F) (fun a h ↦ entry_cov F h) fun i hi ↦ absurd hi (by simp)
  · show BinOp.apply .add .W64 (RS.eval (envE k m0)) ((envE k m0).load 1 (8 * 2) 8) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hRv, envE_load, ← ofNat_add', Nat.add_comm]
  · rw [Nat.mul_zero, Nat.sub_zero]
    exact hRv
  · show BinOp.apply .add .W64 ((envE k m0).vars 4) (BitVec.ofNat 64 0) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [envE_rsi]
  · show BinOp.apply .add .W64 (slotS.eval (envE k m0)) (BitVec.ofNat 64 0) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hdst]

/-- **The entry's leaf into `fin`**: no triples. -/
theorem entry_fin (F : Facts rt S σ vs m0) {st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH entry (fun _ d ↦ d.df = false) (g0 48 m0) ⟨m0, Host.addrOf k⟩)
    (hm : Match (envE k m0) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + fin.i))
    (hok : edgeOk2 [(24, .load 1 16 8)] entry fin 2 Sy [(0, 0, 48)] = true) (h0 : vs.length = 0) :
    ∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH fin (PE rt σ vs m0) g' st1 := by
  have hlim : writesWithin Sy [(0, 0, 48)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hn : nOf vs = 0 := by show vs.length / 24 = 0; rw [h0]
  refine ⟨_, into_fin F hA hm hpc hok (fun a h ↦ entry_cov F h) ⟨?_, ?_⟩⟩
  · exact com_step F hA hm hlim (com0 F) (fun a h ↦ entry_cov F h)
      fun i hi ↦ absurd hi (by rw [hn]; simp)
  · rw [hn]
    exact envE_load (j := 2)

end

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
