module

public import ProverAsm.Bus.X64.Balance.Serial.Loop
import ProverAsm.Bus.X64.Balance.Leaves.Stretch
import ProverAsm.Bus.X64.Balance.Steps.Scan
import ProverAsm.Runtime.Fragment
import ProverAsm.Bus.X64.ProductsInto.Kernel.Reduce
import Mathlib.Tactic.IntervalCases
import all ProverAsm.Bus.X64.Balance.Serial.Cuts
import all ProverAsm.Bus.X64.Balance.AtPoint
import ProverAsm.Heavy

/-!
# The serial pass: one `LeafBlock`, and the loop (x86-64)

`block_step`: from a `LeafBlock` at directive 2636 to the next, or to directive 2670 after the last one, or to a refused allocation of `LeafBlock::fill`. `blocks_loop`: the loop.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open LeanVM.Parameters
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (LeafBlock Levels smallStep writeAt size_writeAt)
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Contract.Bus.Callees (SlotsAt FillSpec fillLabel)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

public section

/-- A condition that compares for equality, as a number's. -/
theorem eq_dec {x y : BitVec 64} {b : Bool} (h : CmpOp.eq.apply .W64 x y = b) : b = decide (x = y) := by
  rw [← h]
  simp only [CmpOp.apply, low_W64]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_iff])

/-- A comparison of numbers. -/
theorem ult_dec {x y : BitVec 64} {b : Bool} (h : CmpOp.ult.apply .W64 x y = b) : b = decide (x.toNat < y.toNat) := by
  rw [← h]
  simp only [CmpOp.apply, low_W64]
  rfl

theorem fill_callee : fillLabel ∈ balanceCallees := callee_of_site 2662 (by decide +kernel) (by decide +kernel)

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {v : Levels} {st s0 : MachineState} {k l j Sr : Nat}

/-- **The state at the block `j` of side `l`'s scan** (directive 2636), or behind the last one (2670). -/
@[expose] def AtBlk (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (v : Levels) (l j : Nat) (st : MachineState) : Prop :=
  (∃ σ', Pass c F B V G ts s sp σ' lines (put v 0 l (small c.a s l j).1) st.data) ∧ reg st.data .rbp = BitVec.ofNat 64 l ∧ reg st.data .r15 = BitVec.ofNat 64 (24 * l) ∧ (reg st.data .r9).toNat = (small c.a s l j).2 ∧
    ((st.pc = Host.addrOf (k + 2636) ∧ j < (lbsOf c.a s).length ∧ reg st.data .rbx = off B.buf.1 (88 * j) ∧ reg st.data .rcx = off B.buf.1 (88 * (lbsOf c.a s).length)) ∨ (st.pc = Host.addrOf (k + 2670) ∧ j = (lbsOf c.a s).length))

/-- **One block.** -/
theorem block_step (hp : Placed code k) (hE : AtEntry c) (hfill : FillSpec c.rt Sr) (hSr : Sr + 2464 ≤ c.S) (hf : ∃ calls, leafJobAllocs calls) (hl : l < 3) (hj : j < (lbsOf c.a s).length)
    (h : AtBlk k c F B V G ts s sp lines v l j st) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ AtBlk k c F B V G ts s sp lines v l (j + 1) st' ∧ Reaches s0 st') st := by
  obtain ⟨⟨σ', h⟩, hbp, h15, h9, ⟨hpc, -, hbx, hcx⟩ | ⟨-, he⟩⟩ := h
  swap
  · omega
  obtain ⟨S0, S1, S2, S3, S4, S5, S6, hw, n0, n1, n2, n3, n6⟩ := w2_all l hl
  have b := h.base.body
  obtain ⟨hv, -, hlb⟩ := h.blocks.blocks
  obtain ⟨⟨t1, t2, t3, t4, t5, -⟩, -, -⟩ := hlb j hj
  have hle := hv.le
  have hne : B.buf.2 ≠ 0 := by omega
  have hbufo : (B.buf.1, 88 * B.buf.2) ∈ ownS c F B V G ts s := B_own (List.mem_append_right _ (List.mem_append_left _ (by unfold vb; rw [ite_eq_right hne]; exact List.mem_singleton_self _)))
  have hbl := (own_live b.call hbufo).2.2.2.2.2
  simp only at hbl
  have en : ∀ i ≤ (lbsOf c.a s).length, (off B.buf.1 (88 * i)).toNat = B.buf.1.toNat + 88 * i := fun i hi ↦ toNat_add_ofNat _ _ (by omega)
  have hsz := values1_size c.a s l
  have hszl : (levelAt (levels1 c.a s) 0 l).size = lenOf c.a s l := hsz
  have hWo : levB c V s 0 l ∈ ownS c F B V G ts s := levB_own (by decide) hl
  have hWl := (own_live b.call hWo).2.2.2
  have hcap := size_cap (c := c) (s := s) (k := 0) (l := l)
  have hW2 : (levB c V s 0 l).2 = 24 * levCap (levels1 c.a s) 0 l := rfl
  rw [hszl] at hcap
  have hlen : lenOf c.a s l < 2 ^ 59 := by omega
  obtain ⟨e1, e2⟩ := h.lev (k := 0) (by decide) hl
  rw [hszl] at e2
  have hside := (lb_reads hE s _ (List.getElem_mem hj)).2
  have hin := block_inside c.a s hj
  generalize hx : (lbsOf c.a s)[j] = x at t1 t2 t3 t4 t5 hside hin
  let rw' : List (BitVec 64 × Nat) := [(off B.buf.1 (88 * j), 88)]
  let vs : List (BitVec 64) := [reg st.data .rcx, reg st.data .r9, BitVec.ofNat 64 x.side, BitVec.ofNat 64 x.offset, BitVec.ofNat 64 x.kappa, BitVec.ofNat 64 (lenOf c.a s l), V 0 l, B.cols, BitVec.ofNat 64 (c.a.cols.length + 16)]
  have wd : ∀ {a : BitVec 64} {n : Nat}, UsizeAt st.data.dmem a n → WordAt st.data.dmem a 8 (BitVec.ofNat 64 n).toNat := fun {a n} hu ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt hu
  have hk4 : x.kappa < 2 ^ 64 := t4.1
  have ho4 : x.offset < 2 ^ 64 := t3.1
  have ecl : (off B.buf.1 (88 * j) + BitVec.ofInt 64 88 = reg st.data .rcx) ↔ j + 1 = (lbsOf c.a s).length := by
    have e3 : off B.buf.1 (88 * j) + BitVec.ofInt 64 88 = off B.buf.1 (88 * (j + 1)) := by
      rw [show (BitVec.ofInt 64 88) = BitVec.ofNat 64 88 from rfl]; exact off_off B.buf.1 (88 * j) 88
    rw [e3, hcx, ← BitVec.toNat_inj, en _ (by omega), en _ le_rfl]
    omega
  have e3 : off B.buf.1 (88 * j) + BitVec.ofInt 64 88 = off B.buf.1 (88 * (j + 1)) := by
    rw [show (BitVec.ofInt 64 88) = BitVec.ofNat 64 88 from rfl]; exact off_off B.buf.1 (88 * j) 88
  -- a leaf that goes on
  have go : ∀ {S : SState} {cd : List (SBool × Bool)} {q : Nat} {st1 : MachineState}, nextOk l S = true → isSmall l x = false → (Leaf.mk cd S (.at q)).Holds ((p2 l).envAt k (gh c.m0 (rw' ++ []) vs) st.data) k st1 →
      (∀ {o δ' : Nat} (lim : List (Nat × Nat × Nat)), S.reg .rsp = some (.ptr 0 (o : Int)) → o + δ' = 8 → writesWithin S lim = true → limOk [88] 1 lim = true → Kp c σ' lines (ownS c F B V G ts s) rw' lim δ' st.data st1.data) → Reaches st st1 →
      (q = 2636 ∧ j + 1 < (lbsOf c.a s).length ∨ q = 2670 ∧ j + 1 = (lbsOf c.a s).length) → AtBlk k c F B V G ts s sp lines v l (j + 1) st1 ∧ Reaches s0 st1 := fun {S cd q st1} hn hsm hl1 hk1 hr1 hq ↦ by
    simp only [nextOk, Bool.and_eq_true, beq_iff_eq] at hn
    obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := hn
    have K := hk1 (o := 8) (δ' := 0) [] a2 rfl a1 rfl
    have hskip : small c.a s l (j + 1) = small c.a s l j := small_skip c.a s l hj (by rw [hx]; exact hsm)
    refine ⟨⟨⟨σ', ?_⟩, hl1.1.regs _ _ a6, hl1.1.regs _ _ a7, ?_, ?_⟩, hr.trans hr1⟩
    · rw [hskip]
      exact h.keep hE K.body (K.stay0 hE b (fun x hx ↦ List.mem_cons.mp hx) rfl rfl)
    · rw [hskip, show reg st1.data .r9 = reg st.data .r9 from hl1.1.regs _ _ a5]
      exact h9
    · rcases hq with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
      · exact .inl ⟨hl1.2.2, hq, (hl1.1.regs _ _ a3).trans e3, (hl1.1.regs _ _ a4).trans hcx⟩
      · exact .inr ⟨hl1.2.2, hq⟩
  have nsmallS : ∀ {b : Bool}, (cSide l).eval ((p2 l).envAt k (gh c.m0 (rw' ++ []) vs) st.data) = b → (b = true ↔ x.side ≠ l) := fun {b} hc ↦ by
    have hc : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 x.side) (BitVec.ofNat 64 l)) = b := hc
    have h1 := eq_dec (x := BitVec.ofNat 64 x.side) (y := BitVec.ofNat 64 l) rfl
    rw [h1] at hc
    rw [← hc, Bool.not_eq_true', decide_eq_false_iff_not, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have nsmallK : ∀ {b : Bool}, cBig.eval ((p2 l).envAt k (gh c.m0 (rw' ++ []) vs) st.data) = b → (b = true ↔ 4 ≤ x.kappa) := fun {b} hc ↦ by
    have hc : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 x.kappa) (BitVec.ofNat 64 4)) = b := hc
    have h1 := ult_dec (x := BitVec.ofNat 64 x.kappa) (y := BitVec.ofNat 64 4) rfl
    rw [h1] at hc
    rw [← hc, Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have last : ∀ {b : Bool}, cLast.eval ((p2 l).envAt k (gh c.m0 (rw' ++ []) vs) st.data) = b → (b = true ↔ j + 1 = (lbsOf c.a s).length) := fun {b} hc ↦ by
    have h1 := eq_dec (x := off B.buf.1 (88 * j) + BitVec.ofInt 64 88) (y := reg st.data .rcx) hc
    rw [h1, decide_eq_true_iff]
    exact ecl
  have small' : x.side = l → x.kappa < 4 → isSmall l x = true := fun h1 h2 ↦ by simp [isSmall, h1, h2]
  have big1 : x.side ≠ l → isSmall l x = false := fun h1 ↦ by simp [isSmall, h1]
  have big2 : 4 ≤ x.kappa → isSmall l x = false := fun h1 ↦ by
    have hch : ProverAsm.Model.Bus.Leaves.chunked = 4 := rfl
    simp only [isSmall, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  have evN : x.kappa < 4 → nS.eval ((p2 l).envAt k (gh c.m0 (rw' ++ []) vs) st.data) = BitVec.ofNat 64 (2 ^ x.kappa) := fun h1 ↦ by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 x.kappa) = _
    generalize x.kappa = n at h1
    interval_cases n <;> decide
  have pw : x.kappa < 4 → 2 ^ x.kappa ≤ 8 := fun h1 ↦ Nat.pow_le_pow_right (n := 2) (by decide) (show x.kappa ≤ 3 by omega)
  have evE : x.side = l → x.kappa < 4 → (eS.eval ((p2 l).envAt k (gh c.m0 (rw' ++ []) vs) st.data)).toNat = 2 ^ x.kappa + x.offset := fun h0 h1 ↦ by
    have := pw h1
    have := Nat.two_pow_pos x.kappa
    rw [h0] at hin
    show (BinOp.apply .add .W64 (nS.eval _) (BitVec.ofNat 64 x.offset)).toNat = _
    rw [evN h1]
    simp only [BinOp.apply, ext_W64, low_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpart : OwnPart (ownS c F B V G ts s) (off B.buf.1 (88 * j), 88) := ⟨_, hbufo, 88 * j, rfl, by show 88 * j + 88 ≤ 88 * B.buf.2; omega, Nat.zero_lt_succ _⟩
  refine tm_walk hE b (by omega) hp rw' [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ List.mem_singleton.mp hr ▸ hpart) (List.pairwise_singleton _ _) (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st1 hl1 hr1 hk1 ↦ .done _ (.inr (go n0 (big1 ((nsmallS hl1.2.1.2.1).mp rfl)) hl1 hk1 hr1 (.inr ⟨rfl, (last hl1.2.1.1).mp rfl⟩))),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr (go n1 (big1 ((nsmallS hl1.2.1.2.1).mp rfl)) hl1 hk1 hr1 (.inl ⟨rfl, by have := mt (last hl1.2.1.1).mpr Bool.false_ne_true; omega⟩))),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr (go n2 (big2 ((nsmallK hl1.2.1.2.1).mp rfl)) hl1 hk1 hr1 (.inr ⟨rfl, (last hl1.2.1.1).mp rfl⟩))),
      fun st1 hl1 hr1 hk1 ↦ .done _ (.inr (go n3 (big2 ((nsmallK hl1.2.1.2.1).mp rfl)) hl1 hk1 hr1 (.inl ⟨rfl, by have := mt (last hl1.2.1.1).mpr Bool.false_ne_true; omega⟩))),
      fun st1 hl1 _ _ ↦ ?_, fun st1 hl1 _ _ ↦ ?_, fun st1 hl1 hr1 hk1 ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact hbx.trans (BitVec.add_zero _).symm
    · exact hbp
    · exact h15
    · rfl
    · rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    obtain ⟨⟨_, -, u1, u2, -⟩, -⟩ := h.blocks.cols
    rw [bf_off] at u1 u2
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, wd t2⟩
    · exact ⟨rfl, wd t3⟩
    · exact ⟨rfl, wd t4⟩
    · refine ⟨rfl, fw_in (v := lenOf c.a s l) ?_ (by rw [show Sym.eval _ (va 5) = BitVec.ofNat 64 (lenOf c.a s l) from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])⟩
      rw [show 912 + 24 * l = levOff 0 + 24 * l + 16 by show _ = 896 + _ + _; omega]
      exact e2
    · refine ⟨rfl, fw_in (v := (V 0 l).toNat) ?_ rfl⟩
      rw [show 904 + 24 * l = levOff 0 + 24 * l + 8 by show _ = 896 + _ + _; omega]
      exact e1
    · exact ⟨rfl, fw_in (ProverAsm.Bus.X64.wordAt_of_usizeAt u1) rfl⟩
    · exact ⟨rfl, fw_in (ProverAsm.Bus.X64.wordAt_of_usizeAt u2) (by rw [show Sym.eval _ (va 8) = BitVec.ofNat 64 (c.a.cols.length + 16) from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt u2.1])⟩
  · -- the end of the cells does not wrap around
    exfalso
    have h1 : x.side = l := by by_contra hc; exact absurd ((nsmallS hl1.2.1.2.2.1).mpr hc) Bool.false_ne_true
    have h2 : x.kappa < 4 := by by_contra hc; exact absurd ((nsmallK hl1.2.1.2.1).mpr (by omega)) Bool.false_ne_true
    have hc : CmpOp.addC.apply .W64 (nS.eval ((p2 l).envAt k (gh c.m0 (rw' ++ []) vs) st.data)) (BitVec.ofNat 64 x.offset) = true := hl1.2.1.1
    rw [evN h2] at hc
    have := pw h2
    have hp0 := Nat.two_pow_pos x.kappa
    rw [h1] at hin
    simp only [CmpOp.apply, low_W64, bne_iff_ne, ne_eq] at hc
    refine hc ?_
    show ((BitVec.ofNat 64 (2 ^ x.kappa) + BitVec.ofNat 64 x.offset).toNat : Int) = (BitVec.ofNat 64 (2 ^ x.kappa)).toNat + (BitVec.ofNat 64 x.offset).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ x.kappa < 2 ^ 64 by omega), Nat.mod_eq_of_lt ho4, Nat.mod_eq_of_lt (by omega)]
    exact Int.natCast_add _ _
  · -- and is in the side's leaves
    exfalso
    have h1 : x.side = l := by by_contra hc; exact absurd ((nsmallS hl1.2.1.2.2.2.1).mpr hc) Bool.false_ne_true
    have h2 : x.kappa < 4 := by by_contra hc; exact absurd ((nsmallK hl1.2.1.2.2.1).mpr (by omega)) Bool.false_ne_true
    have hc : ((!CmpOp.ult.apply .W64 (eS.eval ((p2 l).envAt k (gh c.m0 (rw' ++ []) vs) st.data)) (BitVec.ofNat 64 (lenOf c.a s l))) && (!CmpOp.eq.apply .W64 (eS.eval ((p2 l).envAt k (gh c.m0 (rw' ++ []) vs) st.data)) (BitVec.ofNat 64 (lenOf c.a s l)))) = true := hl1.2.1.1
    have hz := evE h1 h2
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hc
    have c1 := of_decide_eq_false (ult_dec hc.1).symm
    have c2 := of_decide_eq_false (eq_dec hc.2).symm
    rw [← BitVec.toNat_inj] at c2
    rw [hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at c1 c2
    rw [h1] at hin
    omega
  · have h1 : x.side = l := by by_contra hc; exact absurd ((nsmallS hl1.2.1.2.2.2.1).mpr hc) Bool.false_ne_true
    have h2 : x.kappa < 4 := by by_contra hc; exact absurd ((nsmallK hl1.2.1.2.2.1).mpr (by omega)) Bool.false_ne_true
    have hsm := small' h1 h2
    have hp8 := pw h2
    have hp0 := Nat.two_pow_pos x.kappa
    simp only [callOk, Bool.and_eq_true, beq_iff_eq] at n6
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩ := n6
    have K := hk1 (o := 0) (δ' := 8) [(0, 0, 8)] a2 rfl a1 rfl
    have hall : ∀ y ∈ psRegion c :: ownS c F B V G ts s, y = psRegion c ∨ y ∈ ownS c F B V G ts s := fun y hy ↦ List.mem_cons.mp hy
    have hst1 : Stay c [] (psRegion c :: ownS c F B V G ts s) st.data st1.data := K.stay0 hE b hall rfl rfl
    have hB1 := blocksOk_keep hE b K.body h.blocks hst1 rfl fun y hy ↦ List.mem_cons_of_mem _ (B_own hy)
    obtain ⟨-, hsl⟩ := h.levels 0 (by decide) l hl
    have elv : levelAt (put v 0 l (small c.a s l j).1) 0 l = (small c.a s l j).1 := by rw [levelAt_put (by decide) (by decide), ite_eq_left ⟨rfl, rfl⟩]
    rw [elv] at hsl
    have hzs := small_size c.a s l j
    have hsl1 : SlotsAt st1.data.dmem (V 0 l) (small c.a s l j).1 := slotsAt_keep hsl (hst1.held (.inr ⟨levB c V s 0 l, List.mem_cons_of_mem _ hWo, rfl, by rw [hzs, hW2]; omega⟩))
    have hVl : (V 0 l).toNat + 24 * levCap (levels1 c.a s) 0 l < 2 ^ 64 := hWl.2.2
    rw [h1] at hin
    have hzo : ((small c.a s l j).1.extract x.offset (x.offset + 2 ^ x.kappa)).size = 2 ^ x.kappa := by rw [Array.size_extract, hzs]; omega
    have hout := slots_extract hsl1 (o := x.offset) (n := 2 ^ x.kappa) (by omega) (by omega)
    have hnB : levB c V s 0 l ∉ B.blocks c.a s := fun hm ↦ rest_ne h.nodup (by decide) hl (.inr (.inl hm)) rfl
    have hdx : reg st1.data .rdx = off (levB c V s 0 l).1 (24 * x.offset) := by
      refine (hl1.1.regs _ _ a5).trans ?_
      show BinOp.apply .add .W64 (V 0 l) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 x.offset) (BinOp.apply .mul .W64 (BitVec.ofNat 64 x.offset) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = V 0 l + BitVec.ofNat 64 (24 * x.offset)
      rw [ProverAsm.Bus.X64.ProductsInto.Kernel.shl64 _ (by decide)]
      simp only [BinOp.apply, ext_W64, low_W64]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hrt : retOf st1.data = Host.addrOf (k + 2663) := hl1.2.2.2
    refine (eventually_reaches (fill_call hfill hE hSr K.body hB1 (fun y hy ↦ B_own hy) hl1.2.2.1 hj hWo hnB (o := 24 * x.offset) (out := (small c.a s l j).1.extract x.offset (x.offset + 2 ^ x.kappa)) (by omega) (by omega)
      (by rw [hzo, hW2]; omega) hout ((hl1.1.regs _ _ a3).trans (BitVec.add_zero _)) (hl1.1.regs _ _ a4) hdx ?_ (hl1.1.regs _ _ a7) ?_)).bind fun st2 ⟨hq, hr2⟩ ↦ ?_
    · rw [hzo]
      refine (congrArg BitVec.toNat ((hl1.1.regs _ _ a6).trans (evN h2))).trans ?_
      show (BitVec.ofNat 64 (2 ^ x.kappa)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · refine (congrArg BitVec.toNat (hl1.1.regs _ _ a8)).trans ?_
      have : c.a.cols.length + 16 < 2 ^ 64 := by obtain ⟨⟨_, -, -, u2, -⟩, -⟩ := h.blocks.cols; exact u2.1
      show (BitVec.ofNat 64 (c.a.cols.length + 16)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    rcases hq with ⟨hpc2, σ2, b2, hs2, hreg, hfr, hoff⟩ | ⟨-, hq⟩
    swap
    · exact .done _ (.inl (refused_sub hf fill_callee (hr.trans hr1) hl1.2.2.1 hr2 (hq.1.elim (.of_alloc · hq.2) fun h ↦ .of_raw h.1 h.2 hq.2)))
    have hstep : small c.a s l (j + 1) = smallStep (allCols c.a) (small c.a s l j) x := by rw [small_fill c.a s l hj (by rw [hx]; exact hsm), hx]
    rw [hx] at hs2
    have hz2 : (x.fill 0 ((small c.a s l j).1.extract x.offset (x.offset + 2 ^ x.kappa)) (allCols c.a)).size = 2 ^ x.kappa := by rw [LeafBlock.size_fill, hzo]
    have inR : ∀ i < 24 * lenOf c.a s l, InRange (levB c V s 0 l).1 (levB c V s 0 l).2 (V 0 l + BitVec.ofNat 64 i) := fun i hi ↦ inRange_lt' (by rw [hW2]; omega)
    have hslots : SlotsAt st2.data.dmem (V 0 l) (small c.a s l (j + 1)).1 := by
      rw [hstep]
      refine slots_write hsl1 hs2 fun i hi hc ↦ hoff _ (.inr hWo) _ (inR i (by rw [← hzs]; exact hi)) fun hx' ↦ ?_
      rw [hzs] at hi
      rw [hz2] at hc
      have e4 : (off (levB c V s 0 l).1 (24 * x.offset)).toNat = (V 0 l).toNat + 24 * x.offset := toNat_add_ofNat (V 0 l) _ (by omega)
      have := (inRange_iff (by rw [e4, hzo]; omega)).mp hx'
      rw [e4, hzo, toNat_add_ofNat (V 0 l) _ (by omega)] at this
      omega
    have hst2 : Stay c passL (psRegion c :: (ownS c F B V G ts s).filter (· ≠ levB c V s 0 l)) st.data st2.data := by
      refine ⟨(hst1.fr.trans hfr).mono rfl, fun y hy q hq ↦ ?_⟩
      have hy' : y = psRegion c ∨ y ∈ ownS c F B V G ts s ∧ y ≠ levB c V s 0 l := (List.mem_cons.mp hy).imp_right fun h ↦ ⟨(List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
      refine (hoff y (hy'.imp_right (·.1)) q hq fun hx' ↦ ?_).trans (hst1.own y (hy'.elim (fun e ↦ e ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ h.1) q hq)
      have hin' := (part_sub K.body hWo (o := 24 * x.offset) (n := 24 * ((small c.a s l j).1.extract x.offset (x.offset + 2 ^ x.kappa)).size) (by rw [hzo, hW2]; omega)).2 q hx'
      rcases hy' with rfl | ⟨hy1, hy2⟩
      · exact b.call.own_ps hE.home hWo hin' hq
      · exact hy2 (own_eq b.call hy1 hWo hq hin')
    have h' := h.set hE b2 (k := 0) (l := l) (by decide) hl (x := (small c.a s l (j + 1)).1) (by rw [elv, small_size, small_size]) hst2 hslots
    rw [put_put] at h'
    -- the walk after the call
    obtain ⟨-, -, hlb'⟩ := h'.blocks.blocks
    obtain ⟨⟨-, -, t3', -⟩, -, -⟩ := hlb' j hj
    rw [hx] at t3'
    have keep : ∀ {r : Reg64} {y : Sym}, calleeSaved r = true → S6.reg r = some y → reg st2.data r = y.eval ((p2 l).envAt k (gh c.m0 (rw' ++ []) vs) st.data) := fun hr h ↦ (hreg _ hr).trans (hl1.1.regs _ _ h)
    obtain ⟨⟨q1, q2, q3, q4, q5, q6, q7⟩, w1, w2, w5, w6, w7⟩ := w3_ok
    let vs' : List (BitVec 64) := [reg st.data .r9, off B.buf.1 (88 * (j + 1)), BitVec.ofNat 64 x.offset, off B.buf.1 (88 * (lbsOf c.a s).length)]
    have hmin : ∀ st3 : MachineState, reg st3.data .r9 = (if CmpOp.ult.apply .W64 (BitVec.ofNat 64 x.offset) (reg st.data .r9) then BitVec.ofNat 64 x.offset else reg st.data .r9) → (reg st3.data .r9).toNat = (small c.a s l (j + 1)).2 := fun st3 h3 ↦ by
      have hm : (small c.a s l (j + 1)).2 = min (small c.a s l j).2 x.offset := by rw [hstep]; rfl
      rw [h3, hm, ← h9, ult_dec (x := BitVec.ofNat 64 x.offset) (y := reg st.data .r9) rfl]
      have e5 : (BitVec.ofNat 64 x.offset).toNat = x.offset := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho4]
      rw [e5]
      by_cases hc : x.offset < (reg st.data .r9).toNat
      · simp only [hc, decide_true, ite_true, e5]; omega
      · simp only [hc, decide_false, Bool.false_eq_true, ite_false]; omega
    refine (tm_walk hE b2 (by omega) hp rw' [] vs' w3 (hpc2.trans hrt) rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ List.mem_singleton.mp hr ▸ hpart) (List.pairwise_singleton _ _) (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩
      (R := fun st' ↦ BalanceRefused k s0 st' ∨ AtBlk k c F B V G ts s sp lines v l (j + 1) st' ∧ Reaches s0 st')
      ⟨fun st3 hl3 hr3 hk3 ↦ .done _ (.inr ⟨⟨⟨σ2, ?_⟩, ?_, ?_, hmin st3 (hl3.1.regs _ _ q5), .inl ⟨hl3.2.2, ?_, hl3.1.regs _ _ q3, hl3.1.regs _ _ q4⟩⟩, hr.trans (hr1.trans (hr2.trans hr3))⟩),
        fun st3 hl3 hr3 hk3 ↦ .done _ (.inr ⟨⟨⟨σ2, ?_⟩, ?_, ?_, hmin st3 (hl3.1.regs _ _ w5), .inr ⟨hl3.2.2, ?_⟩⟩, hr.trans (hr1.trans (hr2.trans hr3))⟩), trivial⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact (keep rfl a10)
      · exact (keep rfl a9)
      · exact (keep rfl a11).trans e3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact ⟨rfl, by
          have hu := ProverAsm.Bus.X64.wordAt_of_usizeAt t3'
          rwa [show x.offset = (BitVec.ofNat 64 x.offset).toNat by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho4]] at hu⟩
      · exact ⟨rfl, fw_in h'.stop rfl⟩
    · have K3 := hk3 (o := 8) (δ' := 0) [] q2 rfl q1 rfl
      exact h'.keep hE K3.body (K3.stay0 hE b2 hall rfl rfl)
    · exact (hl3.1.regs _ _ q6).trans (keep rfl a12)
    · exact (hl3.1.regs _ _ q7).trans (keep rfl a13)
    · have hc : (!CmpOp.eq.apply .W64 (off B.buf.1 (88 * (j + 1))) (off B.buf.1 (88 * (lbsOf c.a s).length))) = true := hl3.2.1.1
      rw [Bool.not_eq_true'] at hc
      have := of_decide_eq_false (eq_dec hc).symm
      rw [← BitVec.toNat_inj, en _ (by omega), en _ le_rfl] at this
      omega
    · have K3 := hk3 (o := 8) (δ' := 0) [] w2 rfl w1 rfl
      exact h'.keep hE K3.body (K3.stay0 hE b2 hall rfl rfl)
    · exact (hl3.1.regs _ _ w6).trans (keep rfl a12)
    · exact (hl3.1.regs _ _ w7).trans (keep rfl a13)
    · have hc : (!CmpOp.eq.apply .W64 (off B.buf.1 (88 * (j + 1))) (off B.buf.1 (88 * (lbsOf c.a s).length))) = false := hl3.2.1.1
      rw [Bool.not_eq_false'] at hc
      have := of_decide_eq_true (eq_dec hc).symm
      rw [← BitVec.toNat_inj, en _ (by omega), en _ le_rfl] at this
      omega

/-- **All blocks of a side.** -/
theorem blocks_loop (hp : Placed code k) (hE : AtEntry c) (hfill : FillSpec c.rt Sr) (hSr : Sr + 2464 ≤ c.S) (hf : ∃ calls, leafJobAllocs calls) (hl : l < 3) (h : AtBlk k c F B V G ts s sp lines v l j st) (hr : Reaches s0 st) (hj : j ≤ (lbsOf c.a s).length) :
    Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ AtBlk k c F B V G ts s sp lines v l (lbsOf c.a s).length st' ∧ Reaches s0 st') st := by
  obtain ⟨n, hn⟩ : ∃ n, n = (lbsOf c.a s).length - j := ⟨_, rfl⟩
  induction n generalizing j st with
  | zero =>
    obtain rfl : j = (lbsOf c.a s).length := by omega
    exact .done _ (.inr ⟨h, hr⟩)
  | succ n ih => exact (block_step hp hE hfill hSr hf hl (by omega) h hr).bind fun st' h' ↦ h'.elim (fun h ↦ .done _ (.inl h)) fun ⟨h, hr⟩ ↦ ih h hr (by omega) (by omega)

end

#guard_axioms blocks_loop

end

end ProverAsm.Bus.X64.Balance.Serial
