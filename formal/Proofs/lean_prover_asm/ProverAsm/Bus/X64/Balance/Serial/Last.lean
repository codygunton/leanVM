module

public import ProverAsm.Bus.X64.Balance.Serial.Val
public import ProverAsm.Bus.X64.Balance.Serial.Calls
import ProverAsm.Bus.X64.ProductsInto.Facts
import ProverAsm.Commit.X64.Finish.Kit
import Mathlib.Tactic.IntervalCases
import all ProverAsm.Bus.X64.Balance.Serial.Mul
import all ProverAsm.Bus.X64.Balance.Serial.Cuts
import ProverAsm.Heavy

/-!
# The serial pass: the product of the last elements (x86-64)

`last_prod`: from at most three elements the run comes to the write of their product (`PO`), with the product in XMM0 and RCX. `last_write`: the write.
Both are stated of the two places in the code at once (`Chain`, `WrOk`), which `chain1` and `chain2` show of the walks.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open LeanVM.Parameters
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Bus.X64.ProductsInto (limbW)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

@[expose] public section

/-- The place that a product goes to: `24` times the value `m` from the value `b`. -/
def plS (b m : Nat) : Sym := .bin .add .W64 (va b) (.bin .mul .W64 (.bin .add .W64 (va m) (.bin .mul .W64 (va m) (.lit 2))) (.lit 8))

/-- A leaf at the write. -/
def EndOk (S : SState) (b : Reg64) (vb vm : Nat) (X : List Sym) (R : Sym) : Prop :=
  writesWithin S [] = true ∧ S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S.reg .rax = some (plS vb vm) ∧ S.reg b = some (va vb) ∧ S.reg .rbp = some (.reg .rbp) ∧ S.vreg .mm0 = some X ∧ S.reg .rcx = some R

/-- A leaf at the next product. -/
def MidOk (S : SState) (n b : Reg64) (d : Nat) (X : List Sym) (R : Sym) : Prop :=
  writesWithin S [] = true ∧ S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S.reg .rax = some (.ptr 1 (-(d : Int))) ∧ S.reg b = some (va 2) ∧ S.reg .rbp = some (.reg .rbp) ∧ S.vreg .mm0 = some X ∧ S.reg .rcx = some R ∧
    S.reg n = some (va 0) ∧ S.reg .r13 = some (va 1)

instance (S : SState) (b : Reg64) (vb vm : Nat) (X : List Sym) (R : Sym) : Decidable (EndOk S b vb vm X R) := by unfold EndOk; infer_instance
instance (S : SState) (n b : Reg64) (d : Nat) (X : List Sym) (R : Sym) : Decidable (MidOk S n b d X R) := by unfold MidOk; infer_instance

/-- The test that `q` elements are done. -/
def cNum (q : Nat) : SBool := .cmp .eq .W32 (va 0) (.lit q)

/-- **The code of a last product**: the empty one's start `iz`, the three products' `i1`, `i2`, `i3`, the write `iw`; the elements' number in `n`, the output's base in `b`. -/
structure Chain (iz i1 i2 i3 iw : Nat) (n b : Reg64) : Prop where
  fz : ∃ S, run code jtS [iw] (zr iz b).i (zr iz b).S = some [⟨[], S, .at iw⟩] ∧ EndOk S b 0 1 [.load 1 0 4] (.lit 0)
  fa : ∃ S0 S1, run code jtS [i2, iw] (ma i1 n b).i (ma i1 n b).S = some [⟨[(cNum 1, true)], S0, .at iw⟩, ⟨[(cNum 1, false)], S1, .at i2⟩] ∧ EndOk S0 b 2 1 qa31 qa43 ∧ MidOk S1 n b 0 qa31 qa43
  fb : ∃ S0 S1, run code jtS [i3, iw] (mb i2 24 n b).i (mb i2 24 n b).S = some [⟨[(cNum 2, true)], S0, .at iw⟩, ⟨[(cNum 2, false)], S1, .at i3⟩] ∧ EndOk S0 b 2 1 qb35 qb47 ∧ MidOk S1 n b 24 qb35 qb47
  fc : ∃ S0, run code jtS [iw] (mb i3 48 n b).i (mb i3 48 n b).S = some [⟨[], S0, .at iw⟩] ∧ EndOk S0 b 2 1 qc35 qc47

/-- **The code of the write**, from `iw` to `q`: the word at `o` goes to RCX. -/
def WrOk (iw o q : Nat) (b : Reg64) : Prop := ∃ S, run code jtS [q] (wr iw o).i (wr iw o).S = some [⟨[], S, .at q⟩] ∧ writesWithin S [(1, 0, 24)] = true ∧ S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S.reg .rcx = some (va 3) ∧
  S.reg .rbp = some (.reg .rbp) ∧ S.reg b = some (.reg b) ∧ ∀ k < 3, ∀ t < 8, findWrite 1 (8 * k + t) S.mem = some ([va 1, va 2, va 0].getD k (.lit 0), t)

/-- **The scalar `x` in XMM0 and RCX.** -/
def AccAt (m : MachineData) (x : E) : Prop := (∀ j, 64 * j < 512 → lane64 (m.zmms.get512 .mm0) j = if j = 0 then limbW x 0 else if j = 1 then limbW x 1 else 0) ∧ reg m .rcx = limbW x 2

/-- **What a product's code leaves**: all of memory, RBP and the output's base in `b`; the product `x`. -/
structure PO [Kraken.Labels] (c : Call) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (b : Reg64) (x : E) (m m' : MachineData) : Prop where
  body : Body c σ' lines own 0 m'
  stay : Stay c [] (psRegion c :: own) m m'
  base : reg m' b = reg m b
  side : reg m' .rbp = reg m .rbp
  acc : AccAt m' x

end

public section

set_option Elab.async false in
set_option maxRecDepth 100000 in
theorem chain1 : Chain 2883 2735 2782 2833 2890 .rbx .r15 :=
  ⟨⟨_, wz1, by decide +kernel⟩, ⟨_, _, m1, by decide +kernel, by decide +kernel⟩, ⟨_, _, m2, by decide +kernel, by decide +kernel⟩, ⟨_, m3, by decide +kernel⟩⟩

set_option Elab.async false in
set_option maxRecDepth 100000 in
theorem chain2 : Chain 2608 2932 2979 3031 2615 .r9 .rbx :=
  ⟨⟨_, wz2, by decide +kernel⟩, ⟨_, _, n1, by decide +kernel, by decide +kernel⟩, ⟨_, _, n2, by decide +kernel, by decide +kernel⟩, ⟨_, n3, by decide +kernel⟩⟩

theorem wr1_ok : WrOk 2890 16 2893 .r15 := ⟨_, ww1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem wr2_ok : WrOk 2615 64 2618 .rbx := ⟨_, ww2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Words -/

/-- A word of a list of bytes. -/
theorem bytes_word {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) {o n v : Nat} (hv : v < 256 ^ n) (hb : ∀ i < n, bs[o + i]? = some (UInt8.ofNat (v / 256 ^ i))) :
    ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 o) n v := wordAt_of_digits hv fun i hi ↦ by
  have := hb i hi
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ hl, e]

/-- A limb of a scalar in memory. -/
theorem limb_word {d : DataMem} {p : BitVec 64} {x : E} (h : BytesAt d p x.toBytes) {k : Nat} (hk : k < 3) : ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 (8 * k)) 8 (limbW x ⟨k, hk⟩).toNat :=
  bytes_word h (BitVec.isLt _) fun i hi ↦ by
    rw [ProverAsm.Bus.X64.ProductsInto.E.toBytes_getElem? x hk hi, Sym.byteOf, Nat.pow_mul]

theorem lanes_high (f : Nat → Sym) {j : Nat} (hj : 2 ≤ j) : vlaneAt (mkLanes 2 f) j = .lit 0 := by rw [vlaneAt_mkLanes, ite_eq_right (by omega)]

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {st : MachineState} {k iz i1 i2 i3 iw full : Nat} {n b : Reg64} {p q : BitVec 64}

/-- The scalar at a leaf. -/
theorem acc_of {env : Env} {lf : Leaf} {st1 : MachineState} {X : List Sym} {R : Sym} {x : E} (hl : lf.Holds env k st1) (hX : lf.S.vreg .mm0 = some X) (hR : lf.S.reg .rcx = some R) (hh : ∀ j, 2 ≤ j → vlaneAt X j = .lit 0)
    (hv : (vlaneAt X 0).eval env = limbW x 0 ∧ (vlaneAt X 1).eval env = limbW x 1 ∧ R.eval env = limbW x 2) : AccAt st1.data x := by
  refine ⟨fun j hj ↦ (hl.1.vregs _ _ hX j hj).trans ?_, (hl.1.regs _ _ hR).trans hv.2.2⟩
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | h
  · exact hv.1
  · exact hv.2.1
  · rw [hh j h, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

theorem acc_vec {m : MachineData} {x : E} (h : AccAt m x) {env : Env} {u v : Sym} (hu : u.eval env = limbW x 0) (hv : v.eval env = limbW x 1) : VecOk env [u, v] (m.zmms.get512 .mm0) := fun j hj ↦ by
  rw [h.1 j hj]
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | h
  · exact hu.symm
  · exact hv.symm
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    rfl

omit [Host] in
theorem num_dec {x : BitVec 64} {l r : Nat} {b : Bool} (hx : x.toNat = l) (hl : l < 4) (hr : r < 4) (h : CmpOp.eq.apply .W32 x (BitVec.ofNat 64 r) = b) : b = decide (l = r) := by
  obtain rfl : x = BitVec.ofNat 64 l := BitVec.eq_of_toNat_eq (by rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  rw [← h]
  interval_cases l <;> interval_cases r <;> decide

omit [Host] in
theorem place_eval (a x : BitVec 64) (hx : x.toNat = full) : BinOp.apply .add .W64 a (BinOp.apply .mul .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = off a (24 * full) := by
  simp only [BinOp.apply, ext_W64, low_W64, off]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← hx]
  have e : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
  rw [e]
  omega

omit [Host] in
theorem l5_mem : (l5, wordsLE [0, 1]) ∈ balanceRodata := by decide +kernel
omit [Host] in
theorem l6_mem : (l6, reduceNibbles) ∈ balanceRodata := by decide +kernel
omit [Host] in
theorem l7_mem : (l7, [1, 0, 0, 0]) ∈ balanceRodata := by decide +kernel

theorem l6_aligned (hE : AtEntry c) : (addrOf l6).toNat % 16 = 0 := ((tables_entry hE) _ l6_mem).1.2

/-- The frame's word at `160` is aligned. -/
theorem frame_aligned (hE : AtEntry c) (hS : 2464 ≤ c.S) : (rspOf c.m0 - BitVec.ofNat 64 2464 + BitVec.ofInt 64 168).toNat % 16 = 0 := by
  have H := hE.home
  have h1 := H.rsp
  have h2 := H.align
  rw [show BitVec.ofInt 64 168 = BitVec.ofNat 64 168 from rfl, toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS]
  omega

omit [Host] in
theorem mask_lt {x : BitVec 64} (h : x.toNat % 16 = 0) : (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat < 1 := by rw [ProverAsm.Whir.Rec.Kit.and_15, h]; decide

/-- What a leaf of such a walk keeps. -/
theorem po_of {S : SState} {env : Env} {cd : List (SBool × Bool)} {q' : Nat} {st1 : MachineState} {rw' : List (BitVec 64 × Nat)} {ns : List Nat} {w : Nat} {x : E} {vb : Nat} {X : List Sym} {R : Sym} (hE : AtEntry c) (bd : Body c σ' lines own 0 st.data)
    (hl : (Leaf.mk cd S (.at q')).Holds env k st1)
    (hk : ∀ {o δ' : Nat} (lim : List (Nat × Nat × Nat)), S.reg .rsp = some (.ptr 0 (o : Int)) → o + δ' = 8 → writesWithin S lim = true → limOk ns w lim = true → Kp c σ' lines own rw' lim δ' st.data st1.data)
    (h1 : writesWithin S [] = true) (h2 : S.reg .rsp = some (.ptr 0 (8 : Nat))) (h3 : S.reg b = some (va vb)) (h4 : S.reg .rbp = some (.reg .rbp)) (h5 : S.vreg .mm0 = some X) (h6 : S.reg .rcx = some R) (hb : env.vars (40 + vb) = reg st.data b)
    (hbp : env.regs .rbp = reg st.data .rbp) (hh : ∀ j, 2 ≤ j → vlaneAt X j = .lit 0) (hv : (vlaneAt X 0).eval env = limbW x 0 ∧ (vlaneAt X 1).eval env = limbW x 1 ∧ R.eval env = limbW x 2) : PO c σ' lines own b x st.data st1.data := by
  have K := hk (o := 8) (δ' := 0) [] h2 rfl h1 rfl
  exact ⟨K.body, K.stay0 hE bd (fun y hy ↦ List.mem_cons.mp hy) rfl rfl, (hl.1.regs _ _ h3).trans hb, (hl.1.regs _ _ h4).trans hbp, acc_of hl h5 h6 hh hv⟩

/-- **The empty product.** -/
theorem zero_step (C : Chain iz i1 i2 i3 iw n b) (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (bd : Body c σ' lines own 0 st.data) (hpc : st.pc = Host.addrOf (k + iz)) (h13 : (reg st.data .r13).toNat = full) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Host.addrOf (k + iw) ∧ PO c σ' lines own b 1 st.data st1.data ∧ reg st1.data .rax = off (reg st.data b) (24 * full) ∧ Reaches st st1) st := by
  obtain ⟨S, hw, e1, e2, e3, e4, e5, e6, e7⟩ := C.fz
  have hro : ∀ r ∈ [(addrOf l7, 4)], r ∈ roRs ∧ 0 < r.2 := fun r hr ↦ List.mem_singleton.mp hr ▸ ⟨const_region l7_mem, Nat.zero_lt_succ _⟩
  refine tm_walk hE bd hS hp [] [(addrOf l7, 4)] [reg st.data b, reg st.data .r13] hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil hro (fun p hp' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial⟩ ⟨fun st1 hl hr hk ↦ .done _ ⟨hl.2.2, ?_, ?_, hr⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> rfl
  · obtain rfl := List.mem_singleton.mp hp'
    rfl
  · have hload : ((zr iz b).envAt k (gh c.m0 ([] ++ [(addrOf l7, 4)]) [reg st.data b, reg st.data .r13]) st.data).load 1 0 4 = BitVec.ofNat 64 1 := ProverAsm.Commit.X64.Finish.load_of_wordAt (bytes_word (o := 0) (n := 4) (v := 1) (const_at hE bd l7_mem) (by decide) (by decide))
    refine po_of hE bd hl hk e1 e2 e4 e5 e6 e7 rfl rfl (fun j hj ↦ ?_) ⟨hload.trans (by decide +kernel), ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rfl
    · exact (show (0 : BitVec 64) = _ by decide +kernel)
    · exact (show (0 : BitVec 64) = _ by decide +kernel)
  · exact (hl.1.regs _ _ e3).trans (place_eval _ _ h13)

/-- The regions of a product. -/
theorem mul_regs : ∀ r ∈ [(addrOf l5, 16), (addrOf l6, 16)], r ∈ roRs ∧ 0 < r.2 := fun r hr ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨const_region l5_mem, Nat.zero_lt_succ _⟩
  · exact ⟨const_region l6_mem, Nat.zero_lt_succ _⟩

/-- **The first product.** -/
theorem first_step (C : Chain iz i1 i2 i3 iw n b) (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (bd : Body c σ' lines own 0 st.data) (hpc : st.pc = Host.addrOf (k + i1)) (h13 : (reg st.data .r13).toNat = full)
    (h1 : FW c st.data 160 1 ∧ FW c st.data 168 0) {x : E} (hx : BytesAt st.data.dmem p x.toBytes) (hpo : OwnPart own (p, 24)) (hax : reg st.data .rax = p) {l : Nat} (hn : (reg st.data n).toNat = l) (hl4 : l < 4) :
    Eventually (step1 Host.exe) (fun st1 ↦ PO c σ' lines own b x st.data st1.data ∧ Reaches st st1 ∧ ((st1.pc = Host.addrOf (k + iw) ∧ l = 1 ∧ reg st1.data .rax = off (reg st.data b) (24 * full)) ∨
      (st1.pc = Host.addrOf (k + i2) ∧ l ≠ 1 ∧ reg st1.data .rax = p ∧ reg st1.data n = reg st.data n ∧ reg st1.data .r13 = reg st.data .r13))) st := by
  obtain ⟨S0, S1, hw, ⟨e1, e2, e3, e4, e5, e6, e7⟩, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := C.fa
  let vs := [reg st.data n, reg st.data .r13, reg st.data b, limbW x 0, limbW x 1, limbW x 2]
  refine tm_walk hE bd hS hp [(p, 24)] [(addrOf l5, 16), (addrOf l6, 16)] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ List.mem_singleton.mp hr ▸ hpo) (List.pairwise_singleton _ _) mul_regs (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun q hq ↦ ?_) ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl hr hk ↦ .done _ ⟨?_, hr, .inl ⟨hl.2.2, of_decide_eq_true (num_dec hn hl4 (by decide) hl.2.1.1).symm, ?_⟩⟩,
      fun st1 hl hr hk ↦ .done _ ⟨?_, hr, .inr ⟨hl.2.2, of_decide_eq_false (num_dec hn hl4 (by decide) hl.2.1.1).symm, ?_, hl.1.regs _ _ f8, hl.1.regs _ _ f9⟩⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact hax.trans (BitVec.add_zero _).symm
    all_goals rfl
  · simp only [mulW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, fw_in h1.1 rfl⟩
    · exact ⟨rfl, fw_in h1.2 rfl⟩
    · exact ⟨rfl, bytes_word (o := 0) (v := 0) (const_at hE bd l5_mem) (by decide) (by decide)⟩
    · exact ⟨rfl, bytes_word (o := 8) (v := 1) (const_at hE bd l5_mem) (by decide) (by decide)⟩
    · exact ⟨rfl, limb_word hx (k := 0) (by decide)⟩
    · exact ⟨rfl, limb_word hx (k := 1) (by decide)⟩
    · exact ⟨rfl, limb_word hx (k := 2) (by decide)⟩
    · exact ⟨rfl, bytes_word (o := 0) (v := nib0) (const_at hE bd l6_mem) (by decide) (by decide)⟩
    · exact ⟨rfl, bytes_word (o := 8) (v := nib1) (const_at hE bd l6_mem) (by decide) (by decide)⟩
  · simp only [mulL, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact mask_lt (frame_aligned hE hS)
    · exact mask_lt (x := addrOf l6 + BitVec.ofInt 64 0) (by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact l6_aligned hE)
  · exact po_of hE bd hl hk e1 e2 e4 e5 e6 e7 rfl rfl (fun j hj ↦ lanes_high _ hj) (qa_vals _ x rfl rfl rfl)
  · exact (hl.1.regs _ _ e3).trans (place_eval _ _ h13)
  · exact po_of hE bd hl hk f1 f2 f4 f5 f6 f7 rfl rfl (fun j hj ↦ lanes_high _ hj) (qa_vals _ x rfl rfl rfl)
  · exact (hl.1.regs _ _ f3).trans (BitVec.add_zero _)

/-- The template of a next product holds. -/
theorem next_pre {i d : Nat} (hE : AtEntry c) (bd : Body c σ' lines own 0 st.data) {x y : E} (hx : BytesAt st.data.dmem (off p d) x.toBytes) (hax : reg st.data .rax = p) (hy : AccAt st.data y) (hd : d = 24 ∨ d = 48) :
    let vs := [reg st.data n, reg st.data .r13, reg st.data b, limbW x 0, limbW x 1, limbW x 2, limbW y 2, limbW y 0, limbW y 1]
    let env := (mb i d n b).envAt k (gh c.m0 ([(off p d, 24)] ++ [(addrOf l5, 16), (addrOf l6, 16)]) vs) st.data
    (∀ r ∈ [(Reg64.rax, Sym.ptr 1 (-(d : Int))), (n, va 0), (.r13, va 1), (b, va 2), (.rcx, va 6)], reg st.data r.1 = r.2.eval env) ∧
      (∀ w ∈ mulW, w.n = 8 ∧ ProverAsm.Runtime.WordAt st.data.dmem (env.base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval env).toNat) ∧ (∀ r ∈ mulL, env.base r.2 = (Kraken.Labels.label! r.1).toBitVec) ∧
      (∀ r ∈ [(RegMm.mm0, [va 7, va 8])], VecOk env r.2 (st.data.zmms.get512 r.1)) ∧ ∀ r ∈ [alignFact 3 16], (r.1.eval env).toNat < r.2 := by
  intro vs env
  refine ⟨fun r hr ↦ ?_, fun w hw' ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · refine hax.trans ?_
      show p = off p d + BitVec.ofInt 64 (-(d : Int))
      unfold off
      rcases hd with rfl | rfl
      · rw [BitVec.add_assoc, show BitVec.ofNat 64 24 + BitVec.ofInt 64 (-((24 : Nat) : Int)) = 0#64 by decide, BitVec.add_zero]
      · rw [BitVec.add_assoc, show BitVec.ofNat 64 48 + BitVec.ofInt 64 (-((48 : Nat) : Int)) = 0#64 by decide, BitVec.add_zero]
    · rfl
    · rfl
    · rfl
    · exact hy.2
  · simp only [mulW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, limb_word hx (k := 0) (by decide)⟩
    · exact ⟨rfl, limb_word hx (k := 1) (by decide)⟩
    · exact ⟨rfl, limb_word hx (k := 2) (by decide)⟩
    · exact ⟨rfl, bytes_word (o := 0) (v := nib0) (const_at hE bd l6_mem) (by decide) (by decide)⟩
    · exact ⟨rfl, bytes_word (o := 8) (v := nib1) (const_at hE bd l6_mem) (by decide) (by decide)⟩
  · simp only [mulL, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  · obtain rfl := List.mem_singleton.mp hr
    exact acc_vec hy rfl rfl
  · obtain rfl := List.mem_singleton.mp hr
    exact mask_lt (x := addrOf l6 + BitVec.ofInt 64 0) (by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact l6_aligned hE)

/-- **The second product.** -/
theorem second_step (C : Chain iz i1 i2 i3 iw n b) (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (bd : Body c σ' lines own 0 st.data) (hpc : st.pc = Host.addrOf (k + i2)) (h13 : (reg st.data .r13).toNat = full)
    {x y : E} (hx : BytesAt st.data.dmem (off p 24) x.toBytes) (hpo : OwnPart own (off p 24, 24)) (hax : reg st.data .rax = p) (hy : AccAt st.data y) {l : Nat} (hn : (reg st.data n).toNat = l) (hl4 : l < 4) :
    Eventually (step1 Host.exe) (fun st1 ↦ PO c σ' lines own b (y * x) st.data st1.data ∧ Reaches st st1 ∧ ((st1.pc = Host.addrOf (k + iw) ∧ l = 2 ∧ reg st1.data .rax = off (reg st.data b) (24 * full)) ∨
      (st1.pc = Host.addrOf (k + i3) ∧ l ≠ 2 ∧ reg st1.data .rax = p ∧ reg st1.data n = reg st.data n ∧ reg st1.data .r13 = reg st.data .r13))) st := by
  obtain ⟨S0, S1, hw, ⟨e1, e2, e3, e4, e5, e6, e7⟩, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := C.fb
  obtain ⟨g1, g2, g3, g4, g5⟩ := next_pre (k := k) (i := i2) (n := n) (b := b) hE bd hx hax hy (.inl rfl)
  refine tm_walk hE bd hS hp [(off p 24, 24)] [(addrOf l5, 16), (addrOf l6, 16)] _ hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ List.mem_singleton.mp hr ▸ hpo) (List.pairwise_singleton _ _) mul_regs g1 g2 g3 g4 g5
    ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl hr hk ↦ .done _ ⟨?_, hr, .inl ⟨hl.2.2, of_decide_eq_true (num_dec hn hl4 (by decide) hl.2.1.1).symm, ?_⟩⟩,
      fun st1 hl hr hk ↦ .done _ ⟨?_, hr, .inr ⟨hl.2.2, of_decide_eq_false (num_dec hn hl4 (by decide) hl.2.1.1).symm, ?_, hl.1.regs _ _ f8, hl.1.regs _ _ f9⟩⟩, trivial⟩
  · exact po_of hE bd hl hk e1 e2 e4 e5 e6 e7 rfl rfl (fun j hj ↦ lanes_high _ hj) (qb_vals _ y x rfl rfl rfl rfl rfl rfl)
  · exact (hl.1.regs _ _ e3).trans (place_eval _ _ h13)
  · exact po_of hE bd hl hk f1 f2 f4 f5 f6 f7 rfl rfl (fun j hj ↦ lanes_high _ hj) (qb_vals _ y x rfl rfl rfl rfl rfl rfl)
  · exact (hl.1.regs _ _ f3).trans ((g1 _ List.mem_cons_self).symm.trans hax)

/-- **The third product.** -/
theorem third_step (C : Chain iz i1 i2 i3 iw n b) (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (bd : Body c σ' lines own 0 st.data) (hpc : st.pc = Host.addrOf (k + i3)) (h13 : (reg st.data .r13).toNat = full)
    {x y : E} (hx : BytesAt st.data.dmem (off p 48) x.toBytes) (hpo : OwnPart own (off p 48, 24)) (hax : reg st.data .rax = p) (hy : AccAt st.data y) :
    Eventually (step1 Host.exe) (fun st1 ↦ PO c σ' lines own b (y * x) st.data st1.data ∧ Reaches st st1 ∧ st1.pc = Host.addrOf (k + iw) ∧ reg st1.data .rax = off (reg st.data b) (24 * full)) st := by
  obtain ⟨S0, hw, e1, e2, e3, e4, e5, e6, e7⟩ := C.fc
  obtain ⟨g1, g2, g3, g4, g5⟩ := next_pre (k := k) (i := i3) (n := n) (b := b) hE bd hx hax hy (.inr rfl)
  refine tm_walk hE bd hS hp [(off p 48, 24)] [(addrOf l5, 16), (addrOf l6, 16)] _ hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ List.mem_singleton.mp hr ▸ hpo) (List.pairwise_singleton _ _) mul_regs g1 g2 g3 g4 g5
    ⟨trivial, trivial⟩ ⟨fun st1 hl hr hk ↦ .done _ ⟨?_, hr, hl.2.2, ?_⟩, trivial⟩
  · exact po_of hE bd hl hk e1 e2 e4 e5 e6 e7 rfl rfl (fun j hj ↦ lanes_high _ hj) (qc_vals _ y x rfl rfl rfl rfl rfl rfl)
  · exact (hl.1.regs _ _ e3).trans (place_eval _ _ h13)

theorem PO.trans {m m1 m2 : MachineData} {x y : E} (h : PO c σ' lines own b x m m1) (h' : PO c σ' lines own b y m1 m2) : PO c σ' lines own b y m m2 :=
  ⟨h'.body, stay_trans0 h.stay h'.stay, h'.base.trans h.base, h'.side.trans h.side, h'.acc⟩

/-- **The product of the last elements** `xs`, at `p`. -/
theorem last_prod (C : Chain iz i1 i2 i3 iw n b) (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (bd : Body c σ' lines own 0 st.data) (h13 : (reg st.data .r13).toNat = full) (h1 : FW c st.data 160 1 ∧ FW c st.data 168 0) {xs : List E}
    (hx3 : xs.length < 4) (hxs : ∀ i, (hi : i < xs.length) → BytesAt st.data.dmem (off p (24 * i)) xs[i].toBytes ∧ OwnPart own (off p (24 * i), 24))
    (hst : (st.pc = Host.addrOf (k + iz) ∧ xs = []) ∨ (st.pc = Host.addrOf (k + i1) ∧ xs ≠ [] ∧ reg st.data .rax = p ∧ (reg st.data n).toNat = xs.length)) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Host.addrOf (k + iw) ∧ PO c σ' lines own b (xs.foldl (· * ·) 1) st.data st1.data ∧ reg st1.data .rax = off (reg st.data b) (24 * full) ∧ Reaches st st1) st := by
  rcases hst with ⟨hpc, rfl⟩ | ⟨hpc, hne, hax, hn⟩
  · exact zero_step C hp hE hS bd hpc h13
  have keep : ∀ {m' : MachineData} {y : E}, PO c σ' lines own b y st.data m' → ∀ i, (hi : i < xs.length) → BytesAt m'.dmem (off p (24 * i)) xs[i].toBytes := fun {m' y} P i hi ↦ by
    obtain ⟨h2, W, hW, o, e, ho, -⟩ := hxs i hi
    have h3 := (P.stay.held (.inr ⟨W, List.mem_cons_of_mem _ hW, rfl, Nat.le_refl _⟩)).sub (o := o) (k := 24) ho
    simp only at e
    rw [← e] at h3
    exact h3.bytes (Nat.le_of_eq (eBytes_length _)) h2
  have e0 : off p (24 * 0) = p := BitVec.add_zero p
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  obtain ⟨x0, r0⟩ := hxs 0 hpos
  rw [e0] at x0 r0
  refine (first_step C hp hE hS bd hpc h13 h1 x0 r0 hax hn hx3).bind fun st1 ⟨P1, hr1, hc1⟩ ↦ ?_
  rcases hc1 with ⟨hpc1, hl1, ha1⟩ | ⟨hpc1, hl1, ha1, hn1, h131⟩
  · refine .done _ ⟨hpc1, ?_, ha1, hr1⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl1
    simpa using P1
  have h2 : 1 < xs.length := by omega
  refine (second_step (full := full) C hp hE hS P1.body hpc1 (by rw [h131]; exact h13) (keep P1 1 h2) (hxs 1 h2).2 ha1 P1.acc (by rw [hn1]; exact hn) hx3).bind fun st2 ⟨P2, hr2, hc2⟩ ↦ ?_
  have P2' := P1.trans P2
  rcases hc2 with ⟨hpc2, hl2, ha2⟩ | ⟨hpc2, hl2, ha2, -, h132⟩
  · refine .done _ ⟨hpc2, ?_, by rw [ha2, P1.base], hr1.trans hr2⟩
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl2
    simpa using P2'
  have h3 : 2 < xs.length := by omega
  refine (third_step (full := full) C hp hE hS P2.body hpc2 (by rw [h132, h131]; exact h13) (keep P2' 2 h3) (hxs 2 h3).2 ha2 P2.acc).mono fun st3 ⟨P3, hr3, hpc3, ha3⟩ ↦ ?_
  have P3' := P2'.trans P3
  refine ⟨hpc3, ?_, by rw [ha3, P2'.base], hr1.trans (hr2.trans hr3)⟩
  have hl3 : xs.length = 3 := by omega
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hl3
  simpa using P3'

/-- **The write of a product** `x` at `r`. -/
theorem last_write {o e : Nat} {x : E} {r : BitVec 64} {v : Nat} (C : WrOk iw o e b) (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (bd : Body c σ' lines own 0 st.data) (hpc : st.pc = Host.addrOf (k + iw)) (hax : reg st.data .rax = r)
    (hr : OwnPart own (r, 24)) (hx : AccAt st.data x) (ho : FW c st.data o v) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Host.addrOf (k + e) ∧ Kp c σ' lines own [(r, 24)] [(1, 0, 24)] 0 st.data st1.data ∧ BytesAt st1.data.dmem r x.toBytes ∧ (reg st1.data .rcx).toNat = v ∧ reg st1.data .rbp = reg st.data .rbp ∧
      reg st1.data b = reg st.data b ∧ Reaches st st1) st := by
  obtain ⟨S, hw, e1, e2, e3, e4, e5, e6⟩ := C
  have hv : v < 2 ^ 64 := ho.2 ▸ wordOf_lt_pow _ _ 8
  have hvn : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  refine tm_walk hE bd hS hp [(r, 24)] [] [limbW x 2, limbW x 0, limbW x 1, BitVec.ofNat 64 v] hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr' ↦ List.mem_singleton.mp hr' ▸ hr) (List.pairwise_singleton _ _) (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_)
    (fun w hw' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial⟩
    ⟨fun st1 hl hr' hk ↦ .done _ ⟨hl.2.2, hk (o := 8) [(1, 0, 24)] e2 rfl e1 rfl, ?_, ?_, hl.1.regs _ _ e4, hl.1.regs _ _ e5, hr'⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact hax.trans (BitVec.add_zero _).symm
    · exact hx.2
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, fw_in ho hvn⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact acc_vec hx rfl rfl
  · refine ProverAsm.Bus.X64.ProductsInto.bytesAt_of_limbs fun j hj t ht ↦ ?_
    rw [hl.1.mem 1 r 24 rfl (8 * j + t) (by omega)]
    unfold memByte
    rw [show findWrite 1 (8 * j + t) _ = _ from e6 j hj t ht]
    interval_cases j <;> rfl
  · exact (congrArg BitVec.toNat (hl.1.regs _ _ e3)).trans hvn

end

#guard_axioms last_prod
#guard_axioms last_write

end

end ProverAsm.Bus.X64.Balance.Serial
