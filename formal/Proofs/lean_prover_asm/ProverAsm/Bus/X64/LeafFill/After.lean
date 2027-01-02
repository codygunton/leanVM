module

public import ProverAsm.Bus.X64.LeafFill.Reduce
public import ProverAsm.Bus.X64.LeafFill.WalksC
public import Elf.X64.Sym.LoadBytes

/-!
# `LeafBlock::fill`: into the lanes' loop, and out of it

- `cd_step`: the block's constant and flag loaded, `g^4` computed; the lanes' loop, or with fewer than four rows none of it.
- `fd_step`: the fifth power of `g`, that of the first row after the lanes.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (powAcc gWord gWord_eq_powAcc)

set_option Elab.async false

@[expose] public section

/-- **Before the rows' loop**: the lanes done, the first row's power, the slots' ends. -/
def ExQ (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LnQ x g d ∧ g 152 = gWord (x.z0 + x.dn) ∧ g 155 = x.op ∧ g 153 = x.tp + BitVec.ofNat 64 (48 * x.T) ∧
    g 150 = x.op + BitVec.ofNat 64 (24 * x.n) ∧ g 59 = BitVec.ofNat 64 x.dn

/-- Through the fifth power. -/
def G5Q (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LnQ x g d ∧ g 58 = BitVec.ofNat 64 (3 * x.n) ∧ g 59 = BitVec.ofNat 64 x.dn ∧ g 3 = x.op

end

public section

theorem shr2_eval {n : Nat} (hn : n < 2 ^ 64) : BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (n / 4) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 2) = 2 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 n >>> 2).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nat64 hn, nat64 (by omega)]

/-- **A loaded word's low byte.** -/
theorem load_low [Kraken.Labels] {env : Env} {r o : Nat} {b : UInt8} (h : env.mem0.get? (env.base r + BitVec.ofNat 64 o) = some b) :
    ((Sym.load r o 8).eval env).toNat % 256 = b.toNat := by
  have e : (Sym.load r o 8).eval env = BitVec.ofInt 64 (Int.ofBytes ((List.range 8).map fun i ↦
      (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0)) := rfl
  have h0 := natOfBytes_div ((List.range 8).map fun i ↦ (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0) 0 (by simp)
  rw [List.getElem_map, List.getElem_range, Nat.add_zero, h, Option.getD_some, Nat.pow_zero, Nat.div_one] at h0
  rw [e, ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  omega

theorem flag_eval (w : BitVec 64) : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 w) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (w.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 1 % 2 ^ 64 % 2 ^ 32 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem done_eval {n : Nat} (hn : n < 4096) : BinOp.apply .and .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4092) = BitVec.ofNat 64 (4 * (n / 4)) := by
  have key : n &&& 4092 = 4 * (n / 4) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    match i with
    | 0 => simp; omega
    | 1 =>
      rw [Nat.testBit_succ (x := 4092), Nat.testBit_succ (x := 4 * (n / 4)), show 4 * (n / 4) / 2 = 2 * (n / 4) by omega]
      simp
    | i + 2 =>
      rw [Nat.testBit_succ (x := n), Nat.testBit_succ (x := n / 2), Nat.testBit_succ (x := 4092), Nat.testBit_succ (x := 4092 / 2), Nat.testBit_succ (x := 4 * (n / 4)),
        Nat.testBit_succ (x := 4 * (n / 4) / 2), show 4092 / 2 / 2 = 2 ^ 10 - 1 from rfl, Nat.testBit_two_pow_sub_one, show 4 * (n / 4) / 2 / 2 = n / 2 / 2 by omega]
      by_cases hi : i < 10
      · simp [hi]
      · simp only [hi, decide_false, Bool.and_false]
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : n / 2 / 2 < 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), show 4092 % 2 ^ 64 % 2 ^ 32 = 4092 from rfl, key]

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The block's constant and flag**, loaded. -/
theorem load_kg (hx : Ok x) (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) (hd : ∀ q ∈ A.dirty, q = (0, 0, 320)) :
    (∀ c < 3, (Sym.load 1 (56 + 8 * c) 8).eval (A.envAt k g st.data) = lm x.lb.constPart c) ∧
      ((Sym.load 1 80 8).eval (A.envAt k g st.data)).toNat % 2 = if x.lb.onto then 1 else 0 := by
  have hb := blk_region hA h (d := st.data)
  have hin : ∀ i < 88, (reg x.m0 .rdi + BitVec.ofNat 64 i).toNat = (reg x.m0 .rdi).toNat + i := fun i hi ↦ by
    have := hx.blkNw; unfold NoWrap at this
    exact toNat_add_ofNat _ _ (by omega)
  have hkeep : ∀ i < 88, st.data.dmem.get? (reg x.m0 .rdi + BitVec.ofNat 64 i) = x.m0.dmem.get? (reg x.m0 .rdi + BitVec.ofNat 64 i) := fun i hi ↦
    hA.rd_kept hx h hd (.inl (hx.blkIn i hi))
  refine ⟨fun c hc ↦ load_lm hb (o' := 56) rfl hc ?_ ?_, ?_⟩
  · have := hx.blkNw; unfold NoWrap at this ⊢
    rw [hin 56 (by decide)]; omega
  · intro i hi
    have hl : x.lb.constPart.toBytes.length = 24 := ProverAsm.Bus.X64.LayoutTables.E_toBytes_length _
    have := hx.blk.2.2.2.2.2.1 i hi
    unfold off at this
    rw [add_ofNat] at this ⊢
    exact (hkeep _ (by omega)).trans this
  · have h1 := hx.blk.2.2.2.2.2.2 0 (by simp)
    have h2 := load_low (env := A.envAt k g st.data) (r := 1) (o := 80) (b := if x.lb.onto then 1 else 0) (by
      rw [Env.base_eq hb]
      refine (hkeep 80 (by decide)).trans ?_
      unfold off at h1
      rw [add_ofNat] at h1
      exact h1)
    cases hb : x.lb.onto <;> rw [hb] at h2 <;> simp at h2 ⊢ <;> omega

/-- **Into the lanes' loop**, or past it with fewer than four rows. -/
theorem cd_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) (hA : At k x bf cd (CdQ x bf) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf fr (fun g d ↦ LnQ x g d ∧ BufG x bf g) g' st') st := by
  obtain ⟨-, hP, hT, hB, hC⟩ := hA.p
  obtain ⟨⟨⟨⟨⟨h4, h30, hsl⟩, h54⟩, h55⟩, h56⟩, h57⟩ := hP
  obtain ⟨hK, hF⟩ := load_kg hx hA (by decide) (by decide)
  have hnN : x.n ≤ x.N := Nat.min_le_right _ _
  have hsm := hx.small
  have hshr : BinOp.apply .shr .W64 (g 30) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (x.n / 4) := by rw [h30]; exact shr2_eval (by omega)
  have hc : (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 30) (.lit 2)) (.lit 0)).eval (cd.envAt k g st.data) = decide (x.n / 4 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 30) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 0) = _
    rw [hshr, eq64, nat64 (by omega)]; rfl
  have hkg : ∀ {G : Nat → BitVec 64}, G 71 = (Sym.load 1 56 8).eval (cd.envAt k g st.data) → G 72 = (Sym.load 1 64 8).eval (cd.envAt k g st.data) →
      G 73 = (Sym.load 1 72 8).eval (cd.envAt k g st.data) → G 49 = (Sym.load 1 80 8).eval (cd.envAt k g st.data) → KG x G := fun a b c d ↦
    ⟨a.trans (hK 0 (by decide)), b.trans (hK 1 (by decide)), c.trans (hK 2 (by decide)), by rw [d]; exact hF⟩
  refine hA.walk hr hp hx wCd ⟨trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · have h0 := hc.symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_true_eq] at h0
    refine .done _ ⟨gOf sK (cd.envAt k g st.data), edge0 (B := fr) hx hA h.1 h.2.2 eCdF rfl rfl fun hS ↦ ⟨⟨h4, h30, hT, hkg rfl rfl rfl rfl, ?_⟩, hB⟩⟩
    rw [lanes_eq, h0]
    exact hS.slots hx (ones_size x x.N) hsl
  · have h0 := hc.symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at h0
    have hSm := same_of hA h.1 (eOk_parts eCdL).1 (by decide)
    have h3 := g3_eq hA
    have h46 : gOf sCdL (cd.envAt k g st.data) 46 = x.op + BitVec.ofNat 64 (96 * 0) := h3.trans (BitVec.add_zero _).symm
    have hL : LG x bf 0 (gOf sCdL (cd.envAt k g st.data)) st'.data := by
      refine ⟨?_, hA.fixed.regs .r8, ?_, h30, hT, hkg rfl rfl rfl rfl, hB, coef_move hx hA hB hSm.1 (fun _ h ↦ .inl h) hC,
        inp_move hx (fun a ha ↦ hA.rd_kept hx (by decide) (by decide) (.inl ha)) hSm, ?_, ?_, ?_, h46, rfl, fun l hl ↦ ?_, by omega,
        hSm.slots hx (ones_size x x.N) hsl⟩
      · exact h4.trans (BitVec.eq_of_toNat_eq (by rw [hx.z0, nat64 (by have := hx.z0lt; omega)]))
      · exact (hA.fixed.regs .r9).trans (BitVec.eq_of_toNat_eq (by
          rw [hx.ncols, nat64 (by rw [← hx.ncols]; exact BitVec.isLt _)]))
      · show BinOp.apply .add .W64 (g 3) ((shlL (tri (.bin .shr .W64 (.var 30) (.lit 2))) 5).eval (cd.envAt k g st.data)) = _
        have e3 : (tri (.bin .shr .W64 (.var 30) (.lit 2))).eval (cd.envAt k g st.data) = BitVec.ofNat 64 (3 * (x.n / 4)) := tri_eval hshr
        rw [shlL_eval (n := 3 * (x.n / 4)) (by decide) e3, h3, add64]
        congr 2; omega
      · show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 ((Sym.load 1 80 8).eval (cd.envAt k g st.data))) (BitVec.ofNat 64 1) = _
        rw [flag_eval, hF]
      · show (prodS (.lit 1) (.lit 16)).eval (cd.envAt k g st.data) = _
        rw [prodS_eval]
        show ProverAsm.FieldE.mul64 1#64 16#64 = _
        decide +kernel
      · interval_cases l
        · exact h54
        · exact h55
        · exact h56
        · exact h57
    exact lanes_loop hr hp hx rfl (edgeF (B := lq) (Q' := LG x bf 0) hx hA h.1 h.2.2 eCdL (l := [(46, 96)]) rfl (by decide) (fun r q hq ↦ by
      rcases r with _ | r
      · cases hq
        exact ⟨hL.out4 hx, fun h ↦ by cases h⟩
      · cases hq) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun _ ↦ hL)

omit [Host] in
theorem lanes_size : x.lanes.size = x.N := lanesA_size _

theorem keep_G5 (hx : Ok x) : Keeps x (G5Q x) := fun g g' d d' hg hS ⟨h1, h2, h3, h4⟩ ↦
  ⟨h1.move hx lanes_size (fun j hj ↦ hg j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)) hS, (hg 58 (by decide)).trans h2, (hg 59 (by decide)).trans h3, (hg 3 (by decide)).trans h4⟩

/-- **After the lanes**: the first row's power, by the fifth `g_pow`, or one when it is row `0`. -/
theorem fd_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) (hA : At k x none fd (LnQ x) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none ex (ExQ x) g' st') st := by
  have hQ := hA.p.2
  have h3 := g3_eq hA
  have hsm := hx.small
  have hnN : x.n ≤ x.N := Nat.min_le_right _ _
  have hz := hx.z0lt
  have hrows : x.n = 0 ∨ x.z0 + x.n < 2 ^ 64 := by
    have h1 : x.n = min (x.lb.rows - x.z0) x.N := rfl
    have h3 : x.lb.rows < 2 ^ 64 := hx.blk.2.2.2.2.1.1
    omega
  have hdn : x.dn = 4 * (x.n / 4) := rfl
  have h4 : g 4 = BitVec.ofNat 64 x.z0 := z0_word hx hQ.1
  have hdone : doneS.eval (fd.envAt k g st.data) = BitVec.ofNat 64 x.dn := by
    show BinOp.apply .and .W32 (g 30) (BitVec.ofNat 64 4092) = _
    rw [hQ.2.1]; exact done_eval (by omega)
  have hsum : (add (.var 4) doneS).eval (fd.envAt k g st.data) = BitVec.ofNat 64 (x.z0 + x.dn) := by
    show BinOp.apply .add .W64 (g 4) (doneS.eval (fd.envAt k g st.data)) = _
    rw [hdone, h4, add64, ← BitVec.ofNat_add]
  have hc : (SBool.cmp .eq .W64 (add (.var 4) doneS) (.lit 0)).eval (fd.envAt k g st.data) = decide (x.z0 + x.dn = 0) := by
    show CmpOp.apply .eq .W64 ((add (.var 4) doneS).eval (fd.envAt k g st.data)) (BitVec.ofNat 64 0) = _
    rw [hsum, eq64, nat64 (by omega)]; rfl
  have tm : ∀ {c : Cut2} {G : Nat → BitVec 64} {d : MachineData}, TmG x G → tmEnd.eval (c.envAt k G d) = x.tp + BitVec.ofNat 64 (48 * x.T) :=
    fun {c G d} hT ↦ by
      have e3 : (tri (.var 36)).eval (c.envAt k G d) = BitVec.ofNat 64 (3 * x.T) := tri_eval hT.2
      show BinOp.apply .add .W64 (G 35) ((shlL (tri (.var 36)) 4).eval (c.envAt k G d)) = _
      rw [shlL_eval (n := 3 * x.T) (by decide) e3, add64, hT.1]
      congr 2; omega
  have h3n : (tri (.var 30)).eval (fd.envAt k g st.data) = BitVec.ofNat 64 (3 * x.n) := tri_eval hQ.2.1
  have mv : ∀ {σ : List (Nat × Sym)} {st' : MachineState}, σ.all (fun q ↦ decide (q.1 ∉ [4, 30, 35, 36, 71, 72, 73, 49])) = true →
      Same x st.data st'.data → LnQ x (gOf σ (fd.envAt k g st.data)) st'.data := fun hs hS ↦
    hQ.move hx lanes_size (fun j hj ↦ gOf_none fun q hq he ↦ by
      have := List.all_eq_true.mp hs q hq
      rw [decide_eq_true_eq, he] at this
      exact this hj) hS
  refine hA.walk hr hp hx wFd ⟨trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · have h0 := hc.symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_true_eq] at h0
    refine .done _ ⟨gOf sFdX (fd.envAt k g st.data), edge0 (B := ex) hx hA h.1 h.2.2 eFdX rfl rfl fun hS ↦ ⟨mv (by decide) hS, ?_, g3_eq hA, tm hQ.2.2.1, ?_, hdone⟩⟩
    · rw [h0]; rfl
    · show BinOp.apply .add .W64 (g 3) (BinOp.apply .mul .W64 ((tri (.var 30)).eval (fd.envAt k g st.data)) (BitVec.ofNat 64 8)) = _
      rw [h3n, g3_eq hA, add64, mul64', ← BitVec.ofNat_mul]
      congr 2; omega
  · have h0 := hc.symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at h0
    have hA5 : At k x none gp5.h (PowQ (G5Q x) (x.z0 + x.dn) (x.z0 + x.dn)) (gOf sFdP (fd.envAt k g st.data)) st' :=
      edge0 (B := gp5.h) hx hA h.1 h.2.2 eFdP rfl rfl fun hS ↦ ⟨by omega, by omega, hsum, rfl, (gWord_eq_powAcc _).symm, mv (by decide) hS, h3n, hdone, h3⟩
    refine pow_loop hr hp hx (N := ex) (sN := sG5X) (Z := .lit false) wG5 (fun lf hl ↦ ?_) (fun lf hl env ↦ ?_)
      rfl rfl (keep_G5 hx) (fun g d hF ↦ rfl) (fun g d d' v hF hS hv ↦ ?_) hA5
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact .inr ⟨.var 50, false, .inl ⟨rfl, rfl⟩, by decide +kernel, .inr ⟨rfl, by decide +kernel, eG5Ne⟩⟩
      · exact .inr ⟨.var 50, false, .inl ⟨rfl, rfl⟩, by decide +kernel, .inl ⟨rfl, by decide +kernel, eG5Te⟩⟩
      · exact .inr ⟨accP, true, .inr ⟨rfl, rfl⟩, by decide +kernel, .inr ⟨rfl, by decide +kernel, eG5No⟩⟩
      · exact .inr ⟨accP, true, .inr ⟨rfl, rfl⟩, by decide +kernel, .inl ⟨rfl, by decide +kernel, eG5To⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> exact trivial
    · have h3' : g 3 = x.op := hF.2.2.2
      refine ⟨hF.1.move hx lanes_size (fun j hj ↦ ?_) hS, hv, h3', tm hF.1.2.2.1, ?_, hF.2.2.1⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · show BinOp.apply .add .W64 (g 3) (BinOp.apply .mul .W64 (g 58) (BitVec.ofNat 64 8)) = _
        rw [hF.2.1, h3', add64, mul64', ← BitVec.ofNat_mul]
        congr 2; omega

end

end

end ProverAsm.Bus.X64.LeafFill
