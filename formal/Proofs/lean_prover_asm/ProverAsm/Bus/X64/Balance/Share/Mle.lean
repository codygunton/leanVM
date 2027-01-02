module

public import ProverAsm.Bus.X64.Balance.Share.Kit
public import ProverAsm.Contract.Commit.MleEvalPar
import ProverAsm.Bus.X64.Balance.Length
import ProverAsm.Bus.X64.Balance.ShapeKit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# A column of the bytecode at `ζ`: what `mle_eval_par` asks in `leaf::prove_balance` (directive 5463)

- `AtEntry.inputRo`: a region of the inputs is only read.
- `AtEntry.mleRo`: the constants, vtables and `tls_index`es of `mle_eval_par`.
- `mle_pre_at`: `MleEvalParPre` at a call in the body, for a table of the inputs and the first coordinates of a held point.
- `mle_pre`: `MleEvalParPre` at the call, for a column of the bytecode and the first coordinates of a held point.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits)

set_option Elab.async false

@[expose] public section

/-- What `mle_eval_par` reads of the linked file. -/
def mleRo [Kraken.Labels] : List (BitVec 64 × Nat) := tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]

/-- Column `j` of the bytecode: its address, its words. -/
def colPtr (c : Call) (j : Nat) : BitVec 64 := off (BitVec.ofNat 64 (stackArg c.m0 4)) (8 * (j * 2 ^ c.a.L.logBytecode))
def colOf (c : Call) (j : Nat) : List K := (ProverAsm.Model.Bus.Balance.publicCols c.a.L.bytecode.toArray j).toList

end

public section

/-- A shorter region at the same address is apart from what the longer one is. -/
theorem apart_less {a b : BitVec 64} {n k m : Nat} (h : Apart a n b m) (hk : k ≤ n) : Apart a k b m := by
  unfold Apart at h ⊢
  omega

theorem apart_comm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 : MachineData} {ts : List (BitVec 64 × Nat)}

/-- Regions that are only read, one by one. -/
theorem roAt_list (h : ∀ r ∈ ts, RoAt S σ T pool wp tb cell sc blocks ps m0 [r]) : RoAt S σ T pool wp tb cell sc blocks ps m0 ts :=
  ⟨fun r hr ↦ (h r hr).map r (List.mem_singleton_self _), fun r hr ↦ (h r hr).off r (List.mem_singleton_self _), fun q ⟨r, hr, hq⟩ ↦ (h r hr).free q ⟨r, List.mem_singleton_self _, hq⟩⟩

end

section
variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData}

set_option quotPrecheck false in
/-- `RoAt` for this call. -/
local notation "Ro'" => RoAt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0

/-- **A region of the inputs** is only read, and off the stack arguments. -/
theorem AtEntry.inputRo (hE : AtEntry c) {b : BitVec 64} {n : Nat} (hn : 0 < n) (hw : NoWrap b n) (h : ∀ q, InRange b n q → c.a.inputs q) : Ro' [(b, n)] ∧ ∀ i < 64, ¬ InRange b n (off (off (rspOf c.m0) 8) i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hin⟩ := hE.call.pre
  have H := hE.home
  have hr := H.rsp
  refine ⟨⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun q ⟨r, hr, hq⟩ ↦ ?_⟩, fun i hi hq ↦ (hE.call.inputs.apart _ (h _ hq)).1 ⟨_, List.mem_cons_self, inRange_lt' hi⟩⟩
  · rw [List.mem_singleton.mp hr]
    exact fun i hi ↦ (hE.call.inputs.apart _ (h _ (inRange_lt' hi))).2.2.2
  · rw [List.mem_singleton.mp hr]
    refine ⟨⟨hw, Fragment.apart_of_disjoint hn (by omega) hw ?_ fun q hq hq' ↦ (hE.call.inputs.apart _ (h _ hq)).2.2.1 hq'⟩, fun l hl i hi hq ↦ hE.call.inputsGot _ (h _ hq) l hl i hi (inRange_self Nat.zero_lt_one)⟩
    unfold NoWrap
    rw [H.sub le_rfl]
    omega
  · rw [List.mem_singleton.mp hr] at hq
    have hx := h _ hq
    obtain ⟨f1, f2, -, -⟩ := hE.call.inputs.apart _ hx
    obtain ⟨f3, f4⟩ := hE.call.inputsOff _ hx
    exact ⟨f2, fun hy ↦ (inRegions_app.mp hy).elim (hin _ hx).2.2.1 fun ⟨r, hr, hi⟩ ↦ f1 ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hi⟩, f3, f4⟩

/-- **What `mle_eval_par` reads of the linked file** is only read. -/
theorem AtEntry.mleRo (hE : AtEntry c) : Ro' CutState.mleRo ∧ TablesAt c.m0 c.S oodTables ∧ VtablesAt c.m0.dmem (mleEvalVtables ++ fillEqVtables) ∧ TlsIndexAt c.m0.dmem (addrOf inTaskTlsIndexLabel) ∧
    TlsIndexAt c.m0.dmem (addrOf workerIdTlsIndexLabel) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨htab, -⟩, hvt, -, -, -, -, -, -, -, -, -, t1, t2, -⟩ := hE.call.pre
  have sub : ∀ t ∈ oodTables, t ∈ balanceRodata := by decide +kernel
  have hT : TablesAt c.m0 c.S oodTables := fun t ht ↦ htab t (sub t ht)
  refine ⟨roAt_list fun r hr ↦ ?_, hT, fun v hv ↦ hvt v ?_, t1, t2⟩
  swap
  · simp only [List.mem_append] at hv ⊢
    tauto
  rcases List.mem_append.mp hr with hr | hr
  swap
  · refine (hE.roAt (List.mem_append_left _ (List.mem_append_left _ hr)) ?_).1
    simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact t1.1
    · exact t2.1
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact (hE.roAt (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, sub t ht, rfl⟩))) (hT t ht).2.1).1
  · obtain ⟨⟨-, h1, h2⟩, h3, h4⟩ := hE.call.vtables
    have hm : r ∈ vtableRegions (dispatchVtables (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables)) := by
      simp only [vtableRegions, dispatchVtables, List.map_append, List.mem_append] at hr ⊢
      tauto
    have hreg := hE.call.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    obtain ⟨h5, h6, h7⟩ := h1 r hm
    refine ⟨fun r' hr' ↦ ?_, fun r' hr' ↦ ?_, fun q ⟨r', hr', hq⟩ ↦ ?_⟩
    · rw [List.mem_singleton.mp hr']
      exact (h3 r hm).1
    · rw [List.mem_singleton.mp hr']
      exact ⟨h5, h7⟩
    · rw [List.mem_singleton.mp hr'] at hq
      obtain ⟨i, hi, e⟩ := exists_off hq
      obtain ⟨h8, h9⟩ := hE.call.vtablesOff q ⟨r, hm, hq⟩
      refine ⟨e ▸ h6 i hi, fun hx ↦ (inRegions_app.mp hx).elim (fun hx ↦ h4 q hx ⟨r, hm, hq⟩) fun ⟨r'', hr'', hq''⟩ ↦ ?_, h8, h9⟩
      have hm' : r'' ∈ (reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0) := List.mem_cons_of_mem _ hr''
      exact not_both_of_apart (h2 r hm r'' (List.mem_cons_of_mem _ hm')) h5.1 (hreg r'' hm').1.1 hq hq''

/-- **The bytecode is an input.** -/
theorem AtEntry.bytecode_in (hE : AtEntry c) : NoWrap (BitVec.ofNat 64 (stackArg c.m0 4)) (8 * c.a.L.bytecode.length) ∧ ∀ q, InRange (BitVec.ofNat 64 (stackArg c.m0 4)) (8 * c.a.L.bytecode.length) q → c.a.inputs q := by
  have h := hE.call.inputs
  refine ⟨h.inputsAt.2.2.2.2.2.2.2.2.1.1, fun q hq ↦ Classical.byContradiction fun hn ↦ ?_⟩
  have hagree : ∀ p, c.a.inputs p → (c.m0.dmem.erase q).get? p = c.m0.dmem.get? p := fun p hp ↦ by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, Std.ExtHashMap.get?_eq_getElem?]
    split
    · rename_i he
      exact absurd (show c.a.inputs q by rw [show q = p from eq_of_beq he]; exact hp) hn
    · rfl
  obtain ⟨-, hb⟩ := (h.stable _ hagree).2.2.2.2.2.2.2.2.1
  obtain ⟨i, hi, e⟩ := exists_off hq
  have := hb i (by rw [length_flatMap K_length]; exact hi)
  rw [← e, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase_self] at this
  cases this

/-- The sizes of a column. -/
theorem AtEntry.col_len (hE : AtEntry c) {j : Nat} (hj : j < 16) : (colOf c j).length = 2 ^ c.a.L.logBytecode ∧ 8 * (j * 2 ^ c.a.L.logBytecode) + 8 * 2 ^ c.a.L.logBytecode ≤ 8 * c.a.L.bytecode.length := by
  have hl := hE.call.inputs.len
  have h16 : 2 ^ busBits = 16 := rfl
  have h1 : (j + 1) * 2 ^ c.a.L.logBytecode ≤ 16 * 2 ^ c.a.L.logBytecode := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  rw [h16, Nat.mul_comm] at hl
  have hq : c.a.L.bytecode.toArray.size >>> busBits = 2 ^ c.a.L.logBytecode := by
    rw [Nat.shiftRight_eq_div_pow, h16]
    show c.a.L.bytecode.length / 16 = _
    omega
  refine ⟨?_, by omega⟩
  simp only [colOf, ProverAsm.Model.Bus.Balance.publicCols, hq, Array.length_toList, Array.size_extract]
  show min _ c.a.L.bytecode.length - _ = _
  omega

/-- **A column of the bytecode is in the inputs.** -/
theorem AtEntry.col_in (hE : AtEntry c) {j : Nat} (hj : j < 16) : NoWrap (colPtr c j) (8 * 2 ^ c.a.L.logBytecode) ∧ ∀ q, InRange (colPtr c j) (8 * 2 ^ c.a.L.logBytecode) q → InRange (BitVec.ofNat 64 (stackArg c.m0 4)) (8 * c.a.L.bytecode.length) q := by
  obtain ⟨hw, -⟩ := hE.bytecode_in
  obtain ⟨-, h2⟩ := hE.col_len hj
  have hpos := Nat.two_pow_pos c.a.L.logBytecode
  have hw' := hw
  unfold NoWrap at hw'
  have hb : (colPtr c j).toNat = (BitVec.ofNat 64 (stackArg c.m0 4)).toNat + 8 * (j * 2 ^ c.a.L.logBytecode) := toNat_add_ofNat _ _ (by omega)
  have nw : NoWrap (colPtr c j) (8 * 2 ^ c.a.L.logBytecode) := by
    unfold NoWrap
    omega
  refine ⟨nw, fun q hq ↦ ?_⟩
  have := (inRange_iff nw).mp hq
  exact (inRange_iff hw).mpr (by omega)

/-- `κ` is a shift count. -/
theorem AtEntry.kappa_lt (hE : AtEntry c) : c.a.L.logBytecode < 62 := by
  have h1 := hE.bytecode_in.1
  have h2 := (hE.col_len (j := 15) (by decide)).2
  unfold NoWrap at h1
  by_contra hn
  have : 2 ^ 62 ≤ 2 ^ c.a.L.logBytecode := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **A region of the inputs is off the other data that `mle_eval_par` reads**, by the caller's clause (`h`, `BalanceCall.inputsRo`'s text). -/
theorem off_mleRo {q : BitVec 64} (h : ¬ InRegions (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables))) q) :
    ¬ InRegions CutState.mleRo q := fun hx ↦ h (by
  have tb : ∀ t ∈ oodTables, t ∈ balanceRodata := by decide +kernel
  obtain ⟨r, hr, hx⟩ := hx
  refine ⟨r, ?_, hx⟩
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, tb t ht, rfl⟩))
    · exact List.mem_append_right _ hr
  · exact List.mem_append_left _ (List.mem_append_left _ hr))

/-- **A column of the bytecode** is only read, and off the other data that `mle_eval_par` reads. -/
theorem AtEntry.colRo (hE : AtEntry c) {j : Nat} (hj : j < 16) : Ro' [(colPtr c j, 8 * 2 ^ c.a.L.logBytecode)] ∧ ∀ q, InRange (colPtr c j) (8 * 2 ^ c.a.L.logBytecode) q → ¬ InRegions CutState.mleRo q ∧ ¬ ThreadRo q := by
  obtain ⟨hw, hin⟩ := hE.bytecode_in
  obtain ⟨-, h2⟩ := hE.col_len hj
  have hpos := Nat.two_pow_pos c.a.L.logBytecode
  obtain ⟨hnw, sub⟩ := hE.col_in hj
  refine ⟨(hE.inputRo (by omega) hnw fun q hq ↦ hin q (sub q hq)).1, fun q hq ↦ ?_⟩
  obtain ⟨h3, h4⟩ := hE.call.inputsRo q (hin q (sub q hq))
  exact ⟨off_mleRo h3, h4⟩

/-- **The entry of `mle_eval_par`** in the body: a table `t` of the inputs at `p`, the first coordinates `pt` of a held point, the result at the frame's `o`. -/
theorem mle_pre_at (hE : AtEntry c) (hS : 2464 ≤ c.S) (hb : Body c σ' lines own 8 m) {z : BitVec 64} {zn : Nat} (hz : (z, zn) ∈ own) {pt : List E} (hpt : 24 * pt.length ≤ zn) (hpb : BytesAt m.dmem z (pt.flatMap E.toBytes)) (hp63 : pt.length ≤ 63)
    {o : Nat} (ho : o + 24 ≤ 2408) {p : BitVec 64} {t : List K} (hpos : 0 < t.length) (C : Ro' [(p, 8 * t.length)]) (hC : ∀ q, InRange p (8 * t.length) q → ¬ InRegions CutState.mleRo q ∧ ¬ ThreadRo q)
    (hdi : reg m .rdi = bf c.m0 o) (hsi : reg m .rsi = p) (hdx : (reg m .rdx).toNat = t.length) (hcx : reg m .rcx = z) (h8 : (reg m .r8).toNat = pt.length) (hks : KsAt m.dmem p t) :
    MleEvalParPre c.rt (c.S - 2464) σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } t pt m := by
  have H := hE.home
  have hk := hb.call
  have h48 : 48 ≤ c.S := by omega
  have hSr : c.S - 2464 + 2464 ≤ c.S := by omega
  have htb : c.sc.tbs 0 = c.tb := hE.call.tbs
  obtain ⟨R, hT, hV, t1, t2⟩ := hE.mleRo
  obtain ⟨-, zw, -, -, zpos, -⟩ := own_live hk hz
  have zw : NoWrap z zn := zw
  have zpos : 0 < zn := zpos
  have hwr := hE.args.wrap
  have hH := H.rsp
  have bn := bf_nat hE (by omega) (o := o) (by omega)
  have nw : NoWrap (bf c.m0 o) 24 := by
    unfold NoWrap
    rw [bn]
    clear * - hwr hH hS ho
    omega
  -- The two regions of the body's own memory.
  have hL : Lent c.S (c.S - 2464) (balancePs c.m0) own c.m0 m [(bf c.m0 o, 24), (z, zn)] := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨nw, fun q hq ↦ ⟨.inl (mine_frame hE (by omega) (show o + 24 ≤ 2408 by omega) hq), fun hx ↦ ?_⟩⟩
      have h1 := bf_range hE (by omega) (show o + 24 ≤ 2528 by omega) hq
      have h3 := H.sub (n := 2464) hS
      have h4 := H.sub (n := c.S) le_rfl
      have hrsp : rspOf m = rspOf c.m0 - BitVec.ofNat 64 2464 := hk.rsp
      unfold scratchRet at hx
      have e : rspOf m - BitVec.ofNat 64 (c.S - 2464) = rspOf c.m0 - BitVec.ofNat 64 c.S := by
        apply BitVec.eq_of_toNat_eq
        rw [hrsp, sub_nat _ _ (by rw [h3]; omega), h3, h4]
        omega
      rw [e, inRange_iff (by rw [h4]; omega), h4] at hx
      omega
    · exact ⟨zw, fun q hq ↦ ⟨.inr (.inr ⟨_, hz, hq⟩), fun hx ↦ hk.own_stk H hz hq (stk_ret H (hk.callee_ret H (by decide) hSr hx))⟩⟩
  have lz : ∀ q, InRange z zn q → InRegions [(bf c.m0 o, 24), (z, zn)] q := fun q hq ↦ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hq⟩
  have lr : ∀ q, InRange (bf c.m0 o) 24 q → InRegions [(bf c.m0 o, 24), (z, zn)] q := fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩
  have cq : ∀ q, InRange (p) (8 * t.length) q → InRegions [(p, 8 * t.length)] q := fun q hq ↦ ⟨_, List.mem_singleton_self _, hq⟩
  have pr : ∀ q, InRange z (24 * pt.length) q → InRange z zn q := fun q hq ↦ Nat.lt_of_lt_of_le hq hpt
  -- `IN_TASK`.
  have hro := hE.call.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsh0 := hE.call.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [htb] at hro hsh0
  have taskMem : (c.tb + addrOf inTaskDtpoffLabel, 1) ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] := List.mem_append_right _ (List.mem_singleton_self _)
  have tOnly : ∀ q, InRange (c.tb + addrOf inTaskDtpoffLabel) 1 q → q = c.tb + addrOf inTaskDtpoffLabel := fun q hq ↦ by
    obtain ⟨i, hi, e⟩ := exists_off hq
    obtain rfl : i = 0 := by omega
    rw [e, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have tNo : ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem (c.tb + addrOf inTaskDtpoffLabel) := fun hx ↦ (hsh0.2.2.2.1 _ (.inl hx)).2.2.2 (inRegions_app.mpr (.inr ⟨_, List.mem_append_left _ taskMem, inRange_self Nat.zero_lt_one⟩))
  obtain ⟨-, u2, u3, u4, u5⟩ := hk.task_now H tNo (Sr := c.S - 2464) (by decide) hSr
  have tw : NoWrap (c.tb + addrOf inTaskDtpoffLabel) 1 := (hro.1.1 _ taskMem).1.1
  have tg : GotApart (c.tb + addrOf inTaskDtpoffLabel) 1 := (hro.1.1 _ taskMem).2.2
  have tRo : ¬ InRegions CutState.mleRo (c.tb + addrOf inTaskDtpoffLabel) := fun hx ↦ (R.free _ hx).2.2.2 rfl
  have tTh : 2 ≤ c.T → ¬ ThreadRo (c.tb + addrOf inTaskDtpoffLabel) := fun h2 hx ↦ by
    have h3 := (hsh0.2.2.2.2.1 h2 _ hx).2.2.2.2 _ (List.mem_append_left _ taskMem) (inRange_self Nat.zero_lt_one)
    exact not_both_of_apart (hro.2.2 _ h3 _ taskMem) tw tw (inRange_self Nat.zero_lt_one) (inRange_self Nat.zero_lt_one)
  -- The facts of each byte of a column.
  have cn := fun q hq ↦ C.now H hk (cq q hq)
  have cs : ∀ q, InRange (p) (8 * t.length) q → ¬ scratchRet m (c.S - 2464) q := fun q hq hx ↦ (cn q hq).2.2.2.2.2 (stk_ret H (hk.callee_ret H (by decide) hSr hx))
  have ln := fun q hq ↦ Lent.now H hk h48 hL (q := q) hq
  have hrR := hL.regions H hk h48 (by decide) hSr (fun r hr h0 ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · cases h0
    · exact absurd h0 (by show ¬ zn = 0; omega)) (List.pairwise_cons.mpr ⟨fun r hr ↦ by
      rw [List.mem_singleton.mp hr]
      exact Fragment.apart_of_disjoint (show 0 < 24 by decide) zpos nw zw fun q hq hq' ↦ hk.own_stk H hz hq' (stk_ret H (mine_frame hE (by omega) (show o + 24 ≤ 2408 by omega) hq).1), List.pairwise_singleton _ _⟩)
  have PL := hL.panicFree H hk h48 (by decide) hSr hE.call.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 R
  have SL := hL.sharedApart H hk h48 (by decide) hSr R
  have hcw : NoWrap (p) (8 * t.length) := (C.off _ (List.mem_singleton_self _)).1.1
  have cm : ∀ q, InRange (p) (8 * t.length) q → ¬ InRegions [(bf c.m0 o, 24), (z, zn)] q := fun q hq hq' ↦ hL.ro H hk C hq' (cq q hq)
  have posRo : ∀ t ∈ CutState.mleRo, 0 < t.2 := fun t ht ↦ by
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨t, h1, rfl⟩ := List.mem_map.mp ht
        have : ∀ t ∈ oodTables, 0 < t.2.length := by decide +kernel
        exact this t h1
      · obtain ⟨v, h1, rfl⟩ := List.mem_map.mp ht
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp h1
        exact Nat.succ_pos _
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp ht
      show 0 < 16
      decide
  -- The four regions of the callee.
  have hregs : mleRegions m t.length pt.length ++ [(({ c.sc with lines := lines } : Scratches).tbs 0 + addrOf inTaskDtpoffLabel, 1)] =
      [(bf c.m0 o, 24), (p, 8 * t.length), (z, 24 * pt.length), (c.tb + addrOf inTaskDtpoffLabel, 1)] := by
    show [(reg m .rdi, 24), (reg m .rsi, 8 * _), (reg m .rcx, _)] ++ [(c.sc.tbs 0 + _, 1)] = _
    rw [hdi, hsi, hcx, htb]
    rfl
  have each : ∀ {P : BitVec 64 × Nat → Prop}, P (bf c.m0 o, 24) → P (p, 8 * t.length) → P (z, 24 * pt.length) → P (c.tb + addrOf inTaskDtpoffLabel, 1) →
      ∀ r ∈ [(bf c.m0 o, 24), (p, 8 * t.length), (z, 24 * pt.length), (c.tb + addrOf inTaskDtpoffLabel, 1)], P r := fun h1 h2 h3 h4 r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [h1, h2, h3, h4]
  have rR := hrR.1 (bf c.m0 o, 24) List.mem_cons_self
  have rZ := hrR.1 (z, zn) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have bytes : ∀ r ∈ [(bf c.m0 o, 24), (p, 8 * t.length), (z, 24 * pt.length), (c.tb + addrOf inTaskDtpoffLabel, 1)], ∀ q, InRange r.1 r.2 q →
      ¬ InRegions (Scratches.regions { c.sc with lines := lines } c.T) q ∧ ¬ (DispatchReads c.pool c.wp c.T c.cell m.dmem q ∨ WorkerMem σ' c.wp c.T c.sc.tbs m.dmem q) ∧ ¬ InRegions CutState.mleRo q ∧ (2 ≤ c.T → ¬ ThreadRo q) := by
    have lent : ∀ q, InRegions [(bf c.m0 o, 24), (z, zn)] q → ¬ InRegions (Scratches.regions { c.sc with lines := lines } c.T) q ∧ ¬ (DispatchReads c.pool c.wp c.T c.cell m.dmem q ∨ WorkerMem σ' c.wp c.T c.sc.tbs m.dmem q) ∧
        ¬ InRegions CutState.mleRo q ∧ (2 ≤ c.T → ¬ ThreadRo q) := fun q hq ↦ ⟨(ln q hq).2.1, (ln q hq).2.2.1, hL.ro H hk R hq, fun h2 hx ↦ by
      obtain ⟨r, hr, hi⟩ := hq
      have h3 := (SL.2.2.2.2.1 h2 q hx).2.2.2.2 r (List.mem_append_left _ hr) hi
      exact hL.ro H hk R ⟨r, hr, hi⟩ ⟨r, h3, hi⟩⟩
    refine each (fun q hq ↦ lent q (lr q hq)) (fun q hq ↦ ⟨(cn q hq).2.2.2.1, (cn q hq).2.2.2.2.1, (hC q hq).1, fun _ ↦ (hC q hq).2⟩) (fun q hq ↦ lent q (lz q (pr q hq))) fun q hq ↦ ?_
    rw [tOnly q hq]
    exact ⟨u4, u5, tRo, tTh⟩
  have hnws : ∀ r ∈ [(bf c.m0 o, 24), (p, 8 * t.length), (z, 24 * pt.length), (c.tb + addrOf inTaskDtpoffLabel, 1)], NoWrap r.1 r.2 := each nw hcw (by unfold NoWrap at zw ⊢; exact (Nat.add_le_add_left hpt _).trans zw) tw
  have hRR : RegionsRo σ' m (c.S - 2464) [(bf c.m0 o, 24), (p, 8 * t.length), (z, 24 * pt.length), (c.tb + addrOf inTaskDtpoffLabel, 1)] CutState.mleRo := by
    refine ⟨⟨each rR ⟨C.offStack H hk (by decide) hSr (List.mem_singleton_self _), fun i hi ↦ (cn _ (inRange_lt' hi)).2.2.1, (C.off _ (List.mem_singleton_self _)).2⟩
        ⟨⟨hnws _ (by simp), apart_less rZ.1.2 hpt⟩, fun i hi ↦ rZ.2.1 i (Nat.lt_of_lt_of_le hi hpt), fun l hl i hi hq ↦ rZ.2.2 l hl i hi (pr _ hq)⟩
        ⟨offStack_of H hk (by decide) hSr tw (fun q hq ↦ by rw [tOnly q hq]; exact u3) (fun h0 ↦ absurd h0 (show ¬ 1 = 0 by decide)), fun i hi ↦ by show ¬ σ'.own (c.tb + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i); rw [tOnly _ (inRange_lt' hi)]; exact u2, tg⟩, ?_⟩,
      fun t ht ↦ ⟨R.offStack H hk (by decide) hSr ht, fun i hi ↦ (R.now H hk ⟨t, ht, inRange_lt' hi⟩).2.2.1, (R.off t ht).2⟩, fun t ht ↦ ?_⟩
    · have taskNo : ∀ q, InRegions [(bf c.m0 o, 24), (z, zn)] q → q ≠ c.tb + addrOf inTaskDtpoffLabel := fun q hq ↦ (ln q hq).2.2.2.2.1
      have colNo : ∀ q, InRange (p) (8 * t.length) q → q ≠ c.tb + addrOf inTaskDtpoffLabel := fun q hq ↦ (C.free q (cq q hq)).2.2.2
      have p1 : Apart (bf c.m0 o) 24 (p) (8 * t.length) := Fragment.apart_of_disjoint (by decide) (by omega) nw hcw fun q hq hq' ↦ cm q hq' (lr q hq)
      have p2 : Apart (bf c.m0 o) 24 z (24 * pt.length) := apart_comm (apart_less (apart_comm ((List.pairwise_cons.mp hrR.2).1 _ (List.mem_singleton_self _))) hpt)
      have p3 : Apart (bf c.m0 o) 24 (c.tb + addrOf inTaskDtpoffLabel) 1 := Fragment.apart_of_disjoint (by decide) (by decide) nw tw fun q hq hq' ↦ taskNo q (lr q hq) (tOnly q hq')
      have p4 : Apart (p) (8 * t.length) z (24 * pt.length) := apart_comm (apart_less (Fragment.apart_of_disjoint zpos (by omega) zw hcw fun q hq hq' ↦ cm q hq' (lz q hq)) hpt)
      have p5 : Apart (p) (8 * t.length) (c.tb + addrOf inTaskDtpoffLabel) 1 := Fragment.apart_of_disjoint (by omega) (by decide) hcw tw fun q hq hq' ↦ colNo q hq (tOnly q hq')
      have p6 : Apart z (24 * pt.length) (c.tb + addrOf inTaskDtpoffLabel) 1 := apart_less (Fragment.apart_of_disjoint zpos (by decide) zw tw fun q hq hq' ↦ taskNo q (lz q hq) (tOnly q hq')) hpt
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
      exact ⟨⟨p1, p2, p3⟩, ⟨p4, p5⟩, p6⟩
    · have tp := posRo t ht
      have tnw := (R.off t ht).1.1
      have mem : ∀ q, InRange t.1 t.2 q → InRegions CutState.mleRo q := fun q hq ↦ ⟨t, ht, hq⟩
      exact each (Fragment.apart_of_disjoint tp (show 0 < 24 by decide) tnw nw fun q hq hq' ↦ hL.ro H hk R (lr q hq') (mem q hq)) (Fragment.apart_of_disjoint tp (by omega) tnw hcw fun q hq hq' ↦ (hC q hq').1 (mem q hq))
        (apart_comm (apart_less (apart_comm (Fragment.apart_of_disjoint tp zpos tnw zw fun q hq hq' ↦ hL.ro H hk R (lz q hq') (mem q hq))) hpt)) (Fragment.apart_of_disjoint tp (show 0 < 1 by decide) tnw tw fun q hq hq' ↦ tRo (tOnly q hq' ▸ mem q hq))
  have split : ∀ q, InRegions ([(bf c.m0 o, 24), (p, 8 * t.length), (z, 24 * pt.length), (c.tb + addrOf inTaskDtpoffLabel, 1)] ++ CutState.mleRo) q →
      (∃ r ∈ [(bf c.m0 o, 24), (p, 8 * t.length), (z, 24 * pt.length), (c.tb + addrOf inTaskDtpoffLabel, 1)], InRange r.1 r.2 q) ∨ InRegions CutState.mleRo q := fun q hq ↦ inRegions_app.mp hq
  have rn := fun q hq ↦ R.now H hk (q := q) hq
  show MleEvalParPre _ _ _ _ _ _ _ _ _ _ _
  unfold MleEvalParPre
  rw [hregs]
  refine ⟨hk.df, (hk.rule H (by decide) (by omega)).1, hk.rtPre H (by decide) hSr, hk.ready, by rw [hsi]; exact hks, hdx, by rw [hcx]; exact hpb, h8, hp63, ?_, ?_, ?_, fun r hr ↦ ?_, hRR, fun q hq hq' ↦ ?_, ?_, ?_,
    fun q hq ↦ hk.scr_stack H (by decide) hSr hq, ?_, ?_, ?_, ?_⟩
  · rw [hdi]
    exact fun i hi ↦ hb.mine_map hE (.inl (mine_frame hE (by omega) ho (inRange_lt' hi)))
  · exact (R.sub fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)).tablesAt H hk (by decide) hSr hT
  · exact (R.sub fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)).vtablesAt H hk hV
  · exact (List.mem_append.mp hr).elim (R.rodataSafe H hk r) (hk.panicSafe H r)
  · exact (split q hq').elim (fun ⟨r, hr, hi⟩ ↦ (bytes r hr q hi).1 hq) fun hi ↦ (rn q hi).2.2.2.1 hq
  · refine ⟨PL.1, fun q hq hq' ↦ ?_⟩
    have hp : DispatchReads c.pool c.wp c.T c.cell m.dmem q := by
      obtain ⟨r, hr, hi⟩ := hq
      rw [List.mem_singleton.mp hr] at hi
      exact .inr (.inr (.inr (.inr hi)))
    rcases inRegions_app.mp hq' with hq' | hq'
    · exact (split q hq').elim (fun ⟨r, hr, hi⟩ ↦ (bytes r hr q hi).2.1 (.inl hp)) fun hi ↦ (rn q hi).2.2.2.2.1 (.inl hp)
    · exact PL.2 q hq (inRegions_app.mpr (.inr hq'))
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := SL
    refine ⟨s1, s2, s3, fun q hq ↦ ?_, fun h2 q hq ↦ ?_, s6⟩
    · obtain ⟨v1, v2, v3, v4⟩ := s4 q hq
      refine ⟨v1, v2, v3, fun hx ↦ (inRegions_app.mp hx).elim (fun hx ↦ v4 (inRegions_app.mpr (.inl hx))) fun hx ↦ ?_⟩
      exact (split q hx).elim (fun ⟨r, hr, hi⟩ ↦ (bytes r hr q hi).2.1 hq) fun hi ↦ (rn q hi).2.2.2.2.1 hq
    · obtain ⟨v1, v2, v3, v4, -⟩ := s5 h2 q hq
      exact ⟨v1, v2, v3, v4, fun r hr hi ↦ (List.mem_append.mp hr).elim (fun hr ↦ absurd hq ((bytes r hr q hi).2.2.2 h2)) id⟩
  · exact (R.tlsIndexAt H hk (List.mem_append_right _ List.mem_cons_self) t1).1
  · exact (R.tlsIndexAt H hk (List.mem_append_right _ List.mem_cons_self) t1).2.2
  · show WordAt m.dmem (c.sc.tbs 0 + _) 1 0
    rw [htb]
    exact hk.inTask
  · exact R.tlsIndexAt H hk (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) t2

/-- **The entry of `mle_eval_par`** at directive 5463: column `j` at the first coordinates `pt` of a held point. -/
theorem mle_pre (hE : AtEntry c) (hS : 2464 ≤ c.S) (hb : Body c σ' lines own 8 m) {z : BitVec 64} {zn : Nat} (hz : (z, zn) ∈ own) {pt : List E} (hpt : 24 * pt.length ≤ zn) (hpb : BytesAt m.dmem z (pt.flatMap E.toBytes)) (hp63 : pt.length ≤ 63)
    {j : Nat} (hj : j < 16) (hdi : reg m .rdi = bf c.m0 272) (hsi : reg m .rsi = colPtr c j) (hdx : (reg m .rdx).toNat = 2 ^ c.a.L.logBytecode) (hcx : reg m .rcx = z) (h8 : (reg m .r8).toNat = pt.length) (hks : KsAt m.dmem (colPtr c j) (colOf c j)) :
    MleEvalParPre c.rt (c.S - 2464) σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (colOf c j) pt m := by
  have hlen := (hE.col_len hj).1
  have hpos := Nat.two_pow_pos c.a.L.logBytecode
  obtain ⟨C, hC⟩ := hE.colRo hj
  rw [← hlen] at C hC hdx hpos
  exact mle_pre_at hE hS hb hz hpt hpb hp63 (by decide) hpos C hC hdi hsi hdx hcx h8 hks

#guard_axioms mle_pre_at
#guard_axioms mle_pre

end

end

end ProverAsm.Bus.X64.Balance.CutState
