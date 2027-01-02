module

public import ProverAsm.Bus.X64.Balance.Trees.State
public import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Bus.X64.Balance.Runs.Kit
import ProverAsm.Keccak.X64.Norm
import ProverAsm.Heavy

/-!
# The steps' common parts (x86-64)

`lfOk` checks at once what a leaf of a walk writes, and its registers and words; `lf_out` reads the check. `Body.malloc` is the call of `malloc`. The values are those of the code that finds the ranges of ones.
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open

set_option Elab.async false

@[expose] public section

/-- **A leaf's check**: it writes in `lim` only, RSP is `o` above the region's start, and the registers and the words of the frame have these values. -/
def lfOk (ns : List Nat) (w : Nat) (A : Cut2) (o : Nat) (lim : List (Nat × Nat × Nat)) (rs : List (Reg64 × Sym)) (ws : List (Nat × Sym)) (S : SState) : Bool :=
  writesWithin S lim && limOk ns w lim && S.reg .rsp == some (.ptr 0 (o : Int)) && (rs.all fun p ↦ S.reg p.1 == some p.2) && ws.all fun p ↦ hasWord A S 0 (p.1 + 8) p.2

/-- A number as a register's value. -/
abbrev N (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

end

public section

theorem allOf_intro {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, allOf_intro fun x hx ↦ h x (List.mem_cons_of_mem _ hx)⟩

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own rw rr : List (BitVec 64 × Nat)} {st st1 : MachineState} {k i w ret : Nat} {ns : List Nat} {regs : List (Reg64 × Sym)}
  {words : List Write} {labels : List (Label × Nat)} {vregs : List (RegMm × List Sym)} {bounds : List (Sym × Nat)} {al : List (Sym × Nat × Int)} {vs : List (BitVec 64)} {lim : List (Nat × Nat × Nat)}

/-- **What a checked leaf has.** -/
theorem lf_out {lf : Leaf} (hh : lf.Holds ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data) k st1)
    (hk : ∀ {o δ' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + δ' = 8 → writesWithin lf.S lim = true → limOk ns w lim = true → Kp c σ' lines own rw lim δ' st.data st1.data)
    {o : Nat} {rs : List (Reg64 × Sym)} {ws : List (Nat × Sym)} (h : lfOk ns w (tm i ns w regs words labels ret vregs bounds al) o lim rs ws lf.S = true) (ho : o ≤ 8 := by decide) (hns : ns = (rw ++ rr).map (·.2) := by rfl)
    (hl : (rw ++ rr).length ≤ 20 := by exact Nat.le_of_ble_eq_true rfl) :
    Kp c σ' lines own rw lim (8 - o) st.data st1.data ∧ AllOf (fun p : Reg64 × Sym ↦ reg st1.data p.1 = p.2.eval ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data)) rs ∧
      AllOf (fun p : Nat × Sym ↦ FW c st1.data p.1 (p.2.eval ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data)).toNat) ws := by
  simp only [lfOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨hk lim h3 (by omega) h1 h2, allOf_intro fun p hp ↦ hh.1.regs _ _ (h4 p hp), allOf_intro fun p hp ↦ ?_⟩
  have hrs := tm_regionsG (al := al) (i := i) (w := w) (ret := ret) (regs := regs) (words := words) (labels := labels) (vregs := vregs) (bounds := bounds) (m0 := c.m0) (vs := vs) hns hl
  have := leaf_word hh.1 (h5 p hp) (show ((tm i ns w regs words labels ret vregs bounds al).regions (gh c.m0 (rw ++ rr) vs))[0]? = some (frameReg c.m0 2456 64) by rw [hrs]; rfl)
  have e := congrArg (fun a ↦ ProverAsm.Runtime.WordAt st1.data.dmem a 8 (p.2.eval ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data)).toNat) (frame_slot (m0 := c.m0) (F := 2456) (n := 64) p.1)
  exact Eq.mp e this

/-- **A word of a leaf** in region `j + 1`. -/
theorem lf_word {lf : Leaf} (hh : lf.Holds ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data) k st1) {j o : Nat} {v : Sym} {r : BitVec 64 × Nat} (hw : hasWord (tm i ns w regs words labels ret vregs bounds al) lf.S (j + 1) o v = true)
    (hr : (rw ++ rr)[j]? = some r) (hns : ns = (rw ++ rr).map (·.2) := by rfl) (hl : (rw ++ rr).length ≤ 20 := by exact Nat.le_of_ble_eq_true rfl) :
    WordAt st1.data.dmem (off r.1 o) 8 (v.eval ((tm i ns w regs words labels ret vregs bounds al).envAt k (gh c.m0 (rw ++ rr) vs) st.data)).toNat := by
  have hrs := tm_regionsG (al := al) (i := i) (w := w) (ret := ret) (regs := regs) (words := words) (labels := labels) (vregs := vregs) (bounds := bounds) (m0 := c.m0) (vs := vs) hns hl
  exact leaf_word hh.1 hw (show ((tm i ns w regs words labels ret vregs bounds al).regions (gh c.m0 (rw ++ rr) vs))[j + 1]? = some r by rw [hrs]; exact hr)

/-- A slot of the library has its function's address. -/
theorem Body.got {δ : Nat} {m : MachineData} (b : Body c σ' lines own δ m) {l : Label} (hl : l ∈ runtimeSyms) : WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := ((got_at b.call).1 l hl).1

/-- **The call of `malloc`** at directive `i`, for `n` bytes: a block, or the refusal. -/
theorem Body.malloc {Sr n i : Nat} {s0 : MachineState} {R : MachineState → Prop} (hj : ∃ calls, leafJobAllocs calls) (hmal : MallocSpec c.rt Sr) (hE : AtEntry c) (hSr : Sr + 2464 ≤ c.S) (b : Body c σ' lines own 8 st.data)
    (hpc : st.pc = Kraken.label! "malloc") (hdi : (reg st.data .rdi).toNat = n) (h0 : 0 < n) (hret : retOf st.data = Host.addrOf (k + (i + 1))) (hi : (i, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length) (hr : Reaches s0 st)
    (cont : ∀ σ'' st2, st2.pc = Host.addrOf (k + (i + 1)) → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) → Stay c [] ((balancePs c.m0, 288) :: own) st.data st2.data → Reaches s0 st2 →
      ((reg st2.data .rax = 0 ∧ Body c σ'' lines own 0 st2.data ∧ ∀ st', Reaches st2 st' → ProverAsm.Whir.Rec.Kit.RefusedAt st' → BalanceRefused k s0 st') ∨
        (reg st2.data .rax ≠ 0 ∧ MallocAligned n (reg st2.data .rax) ∧ (reg st2.data .rax, n) ∉ own ∧ Body c σ'' lines ((reg st2.data .rax, n) :: own) 0 st2.data)) → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  refine lib_step (hmal σ') hpc ⟨b.call.rtPre hE.home (by decide) hSr, by rw [hdi]; exact h0, b.call.rule hE.home (by decide) (by omega)⟩ hr fun st2 p1 p2 p3 p4 p5 ↦ ?_
  obtain ⟨⟨σ'', hA2⟩, hdf⟩ := p3
  have hsp : rspOf st2.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [p2, b.call.rsp, BitVec.ofNat_add, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 2456 = x
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl]
    bv_omega
  have hh := holeKept_trans b.hole hA2.2.2
  rw [hdi] at hA2
  obtain ⟨q1, q2, q3, q4⟩ := alloc_back hE.home hE.args b.call (by decide) hSr hA2 hdf hsp
  exact cont σ'' st2 (p1.trans hret) q3 ⟨q1, q2⟩ p5 (q4.imp (fun ⟨r1, why, r2⟩ ↦ ⟨r1, ⟨r2, hh⟩, fun st' r3 r4 ↦ ProverAsm.Bus.X64.Balance.CutState.refused_lib hj hi rfl hr hpc hret p4 p1 p2 r1 r3 (r4.exit why)⟩) fun ⟨r1, r2, r3, r4⟩ ↦ ⟨r1, r2, r3, r4, hh⟩)

end

/-! ## Values -/

set_option maxRecDepth 4000 in
theorem pow_shl : ∀ n < 60, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ n) := by decide +kernel

theorem add_N (a b : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, ext_W64, low_W64, BitVec.ofNat_add]

theorem add_off (p : BitVec 64) (b : Nat) : BinOp.apply .add .W64 p (BitVec.ofNat 64 b) = off p b := by
  simp only [BinOp.apply, ext_W64, low_W64]

/-- The bytes left after one more block. -/
theorem sub_88 {n j : Nat} (h : j < n) : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551528) (N (88 * (n - j))) = N (88 * (n - (j + 1))) := by
  rw [add_N]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem N_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (N a = N b) ↔ a = b := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem offs_inj {p : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (off p a = off p b) ↔ a = b :=
  ⟨fun h ↦ (N_inj ha hb).mp (BitVec.add_right_inj p |>.mp h), fun h ↦ by rw [h]⟩

theorem off_off (p : BitVec 64) (a b : Nat) : off (off p a) b = off p (a + b) := by rw [off, off, off, BitVec.add_assoc, BitVec.ofNat_add]

/-- **A list of ranges with one more.** -/
theorem ranges_push {d d' : DataMem} {p : BitVec 64} {rs : List (Nat × Nat)} {x : Nat × Nat} (h : RangesAt d p rs) (he : Eqs d d' p (16 * rs.length)) (hn : p.toNat + 16 * (rs.length + 1) ≤ 2 ^ 64) (h1 : UsizeAt d' (off p (16 * rs.length)) x.1)
    (h2 : UsizeAt d' (off p (16 * rs.length + 8)) x.2) : RangesAt d' p (rs ++ [x]) := by
  have h' := rangesAt_keep h he
  refine ⟨show _ ≤ _ by rw [List.length_append]; exact hn, fun i hi ↦ ?_⟩
  by_cases hl : i < rs.length
  · rw [List.getElem_append_left hl]
    exact h'.2 i hl
  · obtain rfl : i = rs.length := by rw [List.length_append] at hi; simp at hi; omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨h1, h2⟩

theorem and63 : ∀ n < 60, BinOp.apply .and .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 63) = BitVec.ofNat 64 n := by decide +kernel

theorem shr_nat (x : BitVec 64) {n : Nat} (hn : n < 60) : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 n)).toNat = x.toNat / 2 ^ n := by
  simp [BinOp.apply, ext, low, Width.bits, Nat.shiftRight_eq_div_pow, ProverAsm.Keccak.X64.shiftCount_lit (show n < 64 by omega)]

/-- **The test of the rows**: the shifted count is not `0` iff the rows fill the block. -/
theorem full_dec {r n : Nat} {b : Bool} (hr : r < 2 ^ 64) (hn : n < 60)
    (h : (!CmpOp.eq.apply .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (N r) (BinOp.apply .and .W32 (N n) (BitVec.ofNat 64 63))) (BinOp.apply .shr .W64 (N r) (BinOp.apply .and .W32 (N n) (BitVec.ofNat 64 63)))) (BitVec.ofNat 64 0)) = b) :
    b = decide (2 ^ n ≤ r) := by
  have h1 : CmpOp.eq.apply .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (N r) (BinOp.apply .and .W32 (N n) (BitVec.ofNat 64 63))) (BinOp.apply .shr .W64 (N r) (BinOp.apply .and .W32 (N n) (BitVec.ofNat 64 63)))) (BitVec.ofNat 64 0) = !b := by
    rw [← h, Bool.not_not]
  have h2 := eq_dec h1
  rw [and63 n hn] at h2
  have h3 := shr_nat (N r) hn
  rw [ofNat_nat hr] at h3
  have h4 : BinOp.apply .and .W64 (BinOp.apply .shr .W64 (N r) (N n)) (BinOp.apply .shr .W64 (N r) (N n)) = BinOp.apply .shr .W64 (N r) (N n) := by simp [BinOp.apply, ext, low, Width.bits]
  have h5 : (BinOp.apply .shr .W64 (N r) (N n) = BitVec.ofNat 64 0) ↔ r < 2 ^ n := by
    rw [← BitVec.toNat_inj, h3]
    have := Nat.two_pow_pos n
    exact ⟨fun h ↦ (Nat.div_eq_zero_iff_lt this).mp (by simpa using h), fun h ↦ by rw [(Nat.div_eq_zero_iff_lt this).mpr h]; rfl⟩
  rw [h4] at h2
  cases b
  · exact (decide_eq_false (Nat.not_le.mpr (h5.mp (of_decide_eq_true h2.symm)))).symm
  · exact (decide_eq_true (Nat.not_lt.mp (mt h5.mpr (of_decide_eq_false h2.symm)))).symm

#guard_axioms lf_out
#guard_axioms Body.malloc
#guard_axioms full_dec

end

end ProverAsm.Bus.X64.Balance.Trees
