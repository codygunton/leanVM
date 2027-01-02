module

public import ProverAsm.Bus.X64.Products.Two.Odd.Cuts
public import ProverAsm.Bus.X64.Products.Two.Serial
import ProverAsm.Bus.X64.Products.Two.RunsFacts
import ProverAsm.Bus.X64.Products.Chunks.Arith
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# The odd last row of a first message: up to its loads

`odd_first`: from 4094 to the free of the coarsened runs (4824) if the number of the rows is even, else to the row's loads (4178) with what the arithmetic reads (`AtRow`). The five bounds checks do not fail.
-/

namespace ProverAsm.Bus.X64.Products.Two.Odd

open ProverAsm.Statement.TranscriptTier (VecHdr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Runtime hiding windowRows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Round (ofNat_of_toNat shr_apply shl_apply)
open ProverAsm.Model.Gkr (SplitEq)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The state at the row's loads**: pair `p` is the row, `vp` the scalars' address, `lo` the low factors', `2 ^ b` pairs to a high factor. -/
structure AtRow (m0 : MachineData) (n p b : Nat) (vp lo : BitVec 64) (m : MachineData) : Prop where
  rax : reg m .rax = BitVec.ofNat 64 (3 * (p % 2 ^ b))
  rcx : reg m .rcx = lo
  r10 : reg m .r10 = BitVec.ofNat 64 (8 * p)
  r11 : reg m .r11 = off vp (192 * p + 88)
  accs : reg m .r14 = 0 ∧ reg m .r15 = 0
  block : FW m0 m 448 (p / 2 ^ b)
  stops : FW m0 m 296 (p + 1) ∧ FW m0 m 424 (p + 1)
  next : FW m0 m 440 ((p / 2 ^ b + 1) * 2 ^ b)
  size : FW m0 m 216 n
  pair : FW m0 m 384 p
  zeros : ∀ o ∈ zeroOffs, FW m0 m o 0

end

public section

section
variable [Kraken.Labels] {env : Env} {p b n : Nat}

omit [Kraken.Labels] in
theorem next_le (p b : Nat) (hb : b < 59) (hp : p < 2 ^ 11) : p + 1 ≤ (p / 2 ^ b + 1) * 2 ^ b ∧ (p / 2 ^ b + 1) * 2 ^ b < 2 ^ 60 := by
  have h1 := Nat.lt_div_mul_add (a := p) (Nat.two_pow_pos b)
  have h2 := Nat.div_mul_le_self p (2 ^ b)
  have h3 : 2 ^ b ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem shrS_eval (h21 : env.vars 21 = BitVec.ofNat 64 b) (h22 : env.vars 22 = BitVec.ofNat 64 p) (hb : b < 64) (hp : p < 2 ^ 11) : (Sym.bin .shr .W64 (.var 22) (.var 21)).eval env = BitVec.ofNat 64 (p / 2 ^ b) := by
  have hd : p / 2 ^ b ≤ p := Nat.div_le_self _ _
  show BinOp.apply .shr .W64 (env.vars 22) (env.vars 21) = _
  rw [h21, h22, shr_apply _ hb]
  refine ofNat_of_toNat ?_
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem blockS_eval (h21 : env.vars 21 = BitVec.ofNat 64 b) (h22 : env.vars 22 = BitVec.ofNat 64 p) (hb : b < 59) (hp : p < 2 ^ 11) : blockS.eval env = BitVec.ofNat 64 ((p / 2 ^ b + 1) * 2 ^ b) := by
  have h := next_le p b hb hp
  have hd : p / 2 ^ b ≤ p := Nat.div_le_self _ _
  show BinOp.apply .shl .W64 (BinOp.apply .add .W64 ((Sym.bin .shr .W64 (.var 22) (.var 21)).eval env) (BitVec.ofNat 64 1)) (env.vars 21) = _
  rw [shrS_eval h21 h22 (by omega) hp, h21, Lin.add_apply, ← BitVec.ofNat_add, shl_apply _ (by omega)]
  refine ofNat_of_toNat ?_
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := p / 2 ^ b + 1) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem nextS_eval (h22 : env.vars 22 = BitVec.ofNat 64 p) : nextS.eval env = BitVec.ofNat 64 (p + 1) := by
  show BinOp.apply .add .W64 (env.vars 22) (BitVec.ofNat 64 1) = _
  rw [h22, Lin.add_apply, ← BitVec.ofNat_add]

theorem stopS_eval (h21 : env.vars 21 = BitVec.ofNat 64 b) (h22 : env.vars 22 = BitVec.ofNat 64 p) (hb : b < 59) (hp : p < 2 ^ 11) : stopS.eval env = BitVec.ofNat 64 (p + 1) := by
  have h := next_le p b hb hp
  have hc : (SBool.cmp .ult .W64 blockS nextS).eval env = false := by
    show CmpOp.ult.apply .W64 (blockS.eval env) (nextS.eval env) = false
    rw [blockS_eval h21 h22 hb hp, nextS_eval h22, cmp_ult (by omega) (by omega) rfl]
    exact decide_eq_false (by omega)
  show (if (SBool.cmp .ult .W64 blockS nextS).eval env then blockS.eval env else nextS.eval env) = _
  rw [hc, nextS_eval h22]
  rfl

theorem idxS_eval (h26 : env.vars 26 = BitVec.allOnes 64 <<< b) (h22 : env.vars 22 = BitVec.ofNat 64 p) : idxS.eval env = BitVec.ofNat 64 (p % 2 ^ b) := by
  have e : idxS.eval env = ~~~(env.vars 26) &&& env.vars 22 := by
    show BinOp.apply .and .W64 (UnOp.apply .not .W64 (env.vars 26)) (env.vars 22) = _
    simp [BinOp.apply, UnOp.apply, NativeRustcX64.Sym.ext]
  rw [e, h26, h22]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  by_cases h : i < b <;> simp [hi, h]
  omega

theorem scalarS_eval (h22 : env.vars 22 = BitVec.ofNat 64 p) : scalarS.eval env = BitVec.ofNat 64 (8 * p) := by
  show BinOp.apply .mul .W64 (env.vars 22) (BitVec.ofNat 64 8) = _
  rw [h22, Lin.mul_apply, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem scalar_add (h22 : env.vars 22 = BitVec.ofNat 64 p) (i : Nat) : (Sym.bin .add .W64 scalarS (.lit i)).eval env = BitVec.ofNat 64 (8 * p + i) := by
  show BinOp.apply .add .W64 (scalarS.eval env) (BitVec.ofNat 64 i) = _
  rw [scalarS_eval h22, Lin.add_apply, ← BitVec.ofNat_add]

omit [Kraken.Labels] in
theorem bit2 : ∀ m < 256, ((BitVec.setWidth 64 (BitVec.ofNat 8 m &&& BitVec.setWidth 8 (4#64))).setWidth 8 == BitVec.setWidth 8 (0#64)) = decide (m / 4 % 2 = 0) := by decide +kernel

theorem evenS_eval (h20 : env.vars 20 = BitVec.ofNat 64 n) : evenS.eval env = decide (n / 4 % 2 = 0) := by
  have h := bit2 (n % 256) (Nat.mod_lt _ (by decide))
  show CmpOp.eq.apply .W8 (BinOp.apply .and .W8 (env.vars 20) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 0) = _
  have e : BitVec.ofNat 8 (n % 256) = BitVec.setWidth 8 (BitVec.ofNat 64 n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [h20, show decide (n / 4 % 2 = 0) = decide (n % 256 / 4 % 2 = 0) from decide_eq_decide.mpr (by omega), ← h, e]
  rfl

/-- The scalars' address before the row's last word. -/
theorem r11_eval (h22 : env.vars 22 = BitVec.ofNat 64 p) :
    (Sym.bin .add .W64 (.bin .add .W64 (.lit 88) (.var 23)) (.bin .shl .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))) (.lit 6))).eval env = off (env.vars 23) (192 * p + 88) := by
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 88) (env.vars 23)) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (env.vars 22) (BinOp.apply .mul .W64 (env.vars 22) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)) = _
  have e : (BitVec.ofNat 64 (p + p * 2)) <<< 6 = BitVec.ofNat 64 (192 * p) := by
    refine ofNat_of_toNat ?_
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [h22, Lin.mul_apply, ← BitVec.ofNat_mul, Lin.add_apply, Lin.add_apply, Lin.add_apply, ← BitVec.ofNat_add, shl_apply _ (by decide), e, off, BitVec.add_comm (BitVec.ofNat 64 88), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 88]

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {n b N : Nat} {vp lo : BitVec 64}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 1000000 in
/-- **Up to the row's loads** (4094): nothing if the number of the rows is even. -/
theorem odd_first (H : Home') (hp : Placed productsCode k) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {t : Nat} (ht : t < 3) (hpc : st.pc = Host.addrOf (k + 4094)) (hn : n < 2 ^ 13) (h4 : n % 4 = 0) (hb : b < 59) (hN : N < 2 ^ 64)
    (hlo : n / 4 % 2 = 1 → n / 8 % 2 ^ b < N) (hbx : reg st.data .rbx = BitVec.ofNat 64 n) (h14 : reg st.data .r14 = BitVec.ofNat 64 b) (w1 : FW m0 st.data 1416 (n / 8)) (w2 : FW m0 st.data 96 (gf m0 (1808 + 104 * t)).toNat)
    (w3 : FW m0 st.data (1808 + 104 * t + 8) vp.toNat) (w4 : FW m0 st.data 280 lo.toNat) (w5 : FW m0 st.data 288 N) (w6 : FW m0 st.data 456 (BitVec.allOnes 64 <<< b).toNat) (hs : Reaches s0 st)
    (even : ∀ st', n / 4 % 2 = 0 → st'.pc = Host.addrOf (k + 4824) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem →
      reg st'.data .r14 = BitVec.ofNat 64 b → Reaches s0 st' → Eventually (step1 Host.exe) Q st')
    (odd : ∀ st', n / 4 % 2 = 1 → st'.pc = Host.addrOf (k + 4178) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 rowL st.data.dmem st'.data.dmem → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem →
      AtRow m0 n (n / 8) b vp lo st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  let p := n / 8
  have hpl : p < 2 ^ 11 := by show n / 8 < _; omega
  have nat : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 n, BitVec.ofNat 64 b, BitVec.ofNat 64 p, vp, lo, BitVec.ofNat 64 N, BitVec.allOnes 64 <<< b]
  have hrs : (first t).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have hev := evenS_eval (env := (first t).envAt k (ghosts m0 vs) st.data) (n := n) rfl
  have hst := stopS_eval (env := (first t).envAt k (ghosts m0 vs) st.data) (p := p) (b := b) rfl rfl hb hpl
  have hnx := nextS_eval (env := (first t).envAt k (ghosts m0 vs) st.data) (p := p) rfl
  have hbl := blockS_eval (env := (first t).envAt k (ghosts m0 vs) st.data) (p := p) (b := b) rfl rfl hb hpl
  have hix := idxS_eval (env := (first t).envAt k (ghosts m0 vs) st.data) (p := p) (b := b) rfl rfl
  have hsc := scalarS_eval (env := (first t).envAt k (ghosts m0 vs) st.data) (p := p) rfl
  have hsa := scalar_add (env := (first t).envAt k (ghosts m0 vs) st.data) (p := p) rfl
  have hr11 := r11_eval (env := (first t).envAt k (ghosts m0 vs) st.data) (p := p) rfl
  have hbd := next_le p b hb hpl
  have hmod : p % 2 ^ b ≤ p := Nat.mod_le _ _
  set env := (first t).envAt k (ghosts m0 vs) st.data with henv
  have noc : ∀ {a c : Sym} {x y : Nat}, a.eval env = BitVec.ofNat 64 x → c.eval env = BitVec.ofNat 64 y → x < 2 ^ 64 → y < 2 ^ 64 → (n / 4 % 2 = 1 → x < y) →
      AllOf (fun c : SBool × Bool ↦ c.1.eval env = c.2) [(.not (.cmp .ult .W64 a c), true), (evenS, false)] → False := fun {a c x y} ha hc hx hy hlt h ↦ by
    have h1 : (!CmpOp.ult.apply .W64 (a.eval env) (c.eval env)) = true := h.1
    have h2 := hev.symm.trans h.2.1
    rw [ha, hc, cmp_ult hx hy rfl] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1 h2
    omega
  refine P.walk H (psIn g m0) hp (first_ok t ht) (bs := [(96, 16), (224, 16), (304, 16), (336, 16), (464, 16), (512, 16), (1440, 32), (2464, 32), (2496, 32), (2528, 32)]) (xs := [(.rbx, .var 20), (.r14, .var 21)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs
    (fun _ h ↦ by cases h) .nil hpc ⟨hbx, h14, trivial⟩
    (fs := [(1416, .var 22), (96, .ptr 0 ((1808 + 104 * t + 8 : Nat) : Int)), (1808 + 104 * t + 8, .var 23), (280, .var 24), (288, .var 25), (456, .var 26)]) (ms := [])
    ⟨by show FW _ _ _ (BitVec.ofNat 64 p).toNat; rw [nat (by omega)]; exact w1, by show FW m0 _ _ ((Sym.ptr 0 ((1808 + 104 * t + 8 : Nat) : Int)).eval _).toNat; rw [frame_ptr H hrs]; exact w2, w3, w4, by show FW _ _ _ (BitVec.ofNat 64 N).toNat; rw [nat hN]; exact w5, w6, trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl)
    (no_block (by decide +kernel)) hs ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G _ _ ↦ ?_, fun st1 G _ _ ↦ (noc rfl hst (by omega) (by omega) (fun _ ↦ by omega) G.conds).elim, fun st1 G _ _ ↦ (noc hix rfl (by omega) hN hlo G.conds).elim,
      fun st1 G _ _ ↦ (noc hsc rfl (by omega) (by omega) (fun _ ↦ by omega) G.conds).elim, fun st1 G _ _ ↦ (noc (hsa 1) rfl (by omega) (by omega) (fun _ ↦ by omega) G.conds).elim, fun st1 G _ _ ↦ (noc (hsa 2) rfl (by omega) (by omega) (fun _ ↦ by omega) G.conds).elim,
      fun st1 G _ _ ↦ (noc (hsa 3) rfl (by omega) (by omega) (fun _ ↦ by omega) G.conds).elim, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
    exact even st1 (of_decide_eq_true (hev.symm.trans G.conds.1)) (G.stop _ rfl) P1 f1 (fun x hx q hq ↦ q1 q (P.kept.own_stk H hx hq) fun h ↦ (h rfl).elim) r1.2.2.1 hs1
  · exfalso
    have h : CmpOp.eq.apply .W64 (nextS.eval env) (BitVec.ofNat 64 0) = true := G.conds.1
    rw [hnx, cmp_eq (by omega) (by omega) rfl] at h
    exact absurd (of_decide_eq_true h) (Nat.succ_ne_zero p)
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, w1', -⟩ := G.live rfl
    have hodd : n / 4 % 2 = 1 := by have := of_decide_eq_false (hev.symm.trans G.conds.1); omega
    obtain ⟨-, -, rax, rcx, r10, r11, r14, r15, -⟩ := r1
    obtain ⟨a1, a2, a3, a4, a5, a6, az⟩ := w1'
    have word : ∀ {o x : Nat} {v : Sym}, v.eval env = BitVec.ofNat 64 x → x < 2 ^ 64 → FW m0 st1.data o (v.eval env).toNat → FW m0 st1.data o x := fun e hx h ↦ by rw [e, nat hx] at h; exact h
    have hdv : p / 2 ^ b ≤ p := Nat.div_le_self _ _
    refine odd st1 hodd (G.stop _ rfl) P1 f1 (fun x hx q hq ↦ q1 q (P.kept.own_stk H hx hq) fun h ↦ (h rfl).elim)
      ⟨rax.trans ?_, rcx, r10.trans hsc, r11.trans hr11, ⟨r14, r15⟩, word (shrS_eval (p := p) (b := b) rfl rfl (by omega) hpl) (hdv.trans_lt (by omega)) a1, ⟨word hst (by omega) a2, word hnx (by omega) a3⟩, word hbl (hbd.2.trans (by decide)) a4, word (x := n) rfl (by omega) a5, word (x := p) rfl (by omega) a6, fun o ho ↦ ?_⟩ hs1
    · show BinOp.apply .add .W64 (idxS.eval env) (BinOp.apply .mul .W64 (idxS.eval env) (BitVec.ofNat 64 2)) = _
      rw [hix, Lin.mul_apply, ← BitVec.ofNat_mul, Lin.add_apply, ← BitVec.ofNat_add, show p % 2 ^ b + p % 2 ^ b * 2 = 3 * (p % 2 ^ b) by omega]
    · exact mem_of_allOf az (List.mem_map.mpr ⟨o, ho, rfl⟩)

end

end

end ProverAsm.Bus.X64.Products.Two.Odd
