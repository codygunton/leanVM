module

public import ProverAsm.Bus.X64.Products.Begin.State
import all ProverAsm.Bus.X64.Products.Begin.State
import all ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Walks
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Round.Step
import all ProverAsm.Bus.X64.Products.Round.Step
import ProverAsm.Bus.X64.Products.E.Facts
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.X64.Reach
import ProverX64V3Clmul.Runtime.Common
import ProverAsm.Heavy

/-!
# The start of `prove_products_with`

`entry`: from the entry to the head of the loop that builds the trees' levels (310), or `malloc` is refused. The code's three asserts on the lengths do not fail: each tree stores at most `2 ^ D` leaves.
-/

namespace ProverAsm.Bus.X64.Products.Begin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

section arith

/-- The assert on a tree's length does not fail. -/
theorem fits {len D : Nat} {v x : BitVec 64} (h0 : 0 < len) (h : len ≤ 2 ^ D) (hD : D < 64) (hv : v = BitVec.ofNat 64 (len - 1)) (hx : x.toNat = D) :
    CmpOp.ult.apply .W64 v (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) x) = true := by
  have hp : 2 ^ D < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hD
  have hc : shiftCount .W64 x = D := by
    show (BitVec.setWidth 8 x).toNat &&& 63 = D
    rw [BitVec.toNat_setWidth, hx, show 63 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hs : BinOp.shl.apply .W64 (BitVec.ofNat 64 1) x = BitVec.ofNat 64 (2 ^ D) := by
    show BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.ofNat 64 1) <<< shiftCount .W64 x) = _
    rw [hc, BitVec.setWidth_eq, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp
  rw [ult64, hs, hv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

theorem mul64 (x y : BitVec 64) : BinOp.mul.apply .W64 x y = x * y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x * BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

theorem and32 {n c : Nat} (hn : n < 2 ^ 32) (hc : c < 2 ^ 32) : BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (n &&& c) := by
  show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n))) &&& BitVec.setWidth 32 (BitVec.ofNat 64 c)) = _
  apply BitVec.eq_of_toNat_eq
  have h1 : n &&& c ≤ n := Nat.and_le_left
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 < 2 ^ 32 by omega), show n % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = n by omega, show c % 2 ^ 64 % 2 ^ 32 = c by omega]

theorem neg4 {n : Nat} (hn : n < 64) : UnOp.neg.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551612)) = -BitVec.ofNat 64 (4 * (n / 4)) := by
  revert n
  decide

end arith

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState}
  {R : MachineState → Prop} {n : Nat} {ws ws' : List (Nat × Nat)} {B : Fin 3 → BitVec 64}

local notation "Inv'" => Inv rt S σ T pool wp tb cell sc g m0
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- The frame is made (0 to 10). -/
theorem start (H : Home') (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hp : Placed productsCode k)
    (cont : ∀ st1, st1.pc = Host.addrOf (k + 10) → Inv' (depth m0) 0 [] B σ st1.data → reg st1.data .rdi = reg m0 .rdi → reg st1.data .rsi = reg m0 .rsi → reg st1.data .rdx = reg m0 .rdx →
      Reaches ⟨m0, Host.addrOf (k + 0)⟩ st1 → Eventually (step1 Host.exe) R st1) : Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 0)⟩ := by
  have h1 := H.rsp
  have h2 := H.room
  have h48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := H.sub (n := 48) (by omega)
  let gs : Nat → BitVec 64 := fun j ↦ if j = 17 then rspOf m0 - 48#64 else
    [reg m0 .rbp, reg m0 .rbx, reg m0 .r12, reg m0 .r13, reg m0 .r14, reg m0 .r15, reg m0 .rdi, reg m0 .rsi, reg m0 .rdx].getD (j - 18) 0
  have hnw : NoWrap (rspOf m0 - 48#64) 56 := by unfold NoWrap; omega
  have hret : ∀ q, InRange (rspOf m0 - 48#64) 56 q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by have := (inRange_iff hnw).mp hq; omega)
  have hwf : (atE.envAt k gs m0).WFRo := wf_of (fun r hr ↦ by
    rw [List.mem_singleton.mp (show r ∈ [(rspOf m0 - 48#64, 56)] from hr)]
    exact ⟨fun i hi ↦ mapped_in H.rt.1.2.2 (hret _ (inRange_lt' hi)), hnw⟩) (List.pairwise_singleton _ _)
  have b0 : (atE.envAt k gs m0).base 0 = rspOf m0 - 48#64 := rfl
  have e8 : ∀ i ≤ 48, rspOf m0 - 48#64 + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 (48 - i) := fun i hi ↦ by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), h48, H.sub (by omega)]
    omega
  refine walk_step (st := ⟨m0, Host.addrOf (k + 0)⟩) hp wE rfl hwf (Cut2.match_of (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h))
    ⟨trivial, trivial⟩ (Reaches.refl _) ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · simp only [atE, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf m0 = rspOf m0 - 48#64 + BitVec.ofNat 64 48
      rw [e8 48 le_rfl]
      exact (BitVec.sub_zero _).symm
    all_goals rfl
  have hreg := fun r v (h : wE.S0.reg r = some v) ↦ hl.1.regs r v h
  have hso := hl.1.sameOutside_within hwf (show writesWithin wE.S0 [(0, 0, 48)] = true by decide +kernel)
  have hs : SameOutside m0.dmem st1.data.dmem (scratch m0 S) := fun q hq ↦ hso q fun ⟨p, hp', b, n, hb, h3, h4⟩ ↦ hq (by
    rw [List.mem_singleton.mp hp'] at hb h3 h4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (rspOf m0 - 48#64, 56) = some (b, n) from hb))
    rw [h48] at h3 h4
    exact H.stk.mpr (by simp only at h3 h4; omega))
  have hword : ∀ {o : Nat} {v : Sym}, hasWord atE wE.S0 0 o v = true → WordAt st1.data.dmem (rspOf m0 - 48#64 + BitVec.ofNat 64 o) 8 (v.eval (atE.envAt k gs m0)).toNat := fun h ↦
    leaf_word hl.1 h (show (atE.regions gs)[0]? = some (rspOf m0 - 48#64, 56) from rfl)
  have hsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 (depth m0) := by
    rw [← H.gf0]
    refine (hreg .rsp _ rfl).trans ?_
    show BinOp.sub.apply .W64 (BinOp.and.apply .W64 (rspOf m0 - 48#64 + BitVec.ofInt 64 0) (BitVec.ofNat 64 18446744073709551552)) (BitVec.ofNat 64 3072) = _
    rw [sub64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    unfold gf areaAt
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    congr 1
  have hsv : ProverAsm.Contract.Prove.Cut.Saved (rbpSlots m0) m0 st1.data.dmem := fun r hr ↦ by
    simp only [rbpSlots, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (e8 0 (by decide)) ▸ hword (o := 0) (v := .var 19) (by decide +kernel)
    · exact (e8 8 (by decide)) ▸ hword (o := 8) (v := .var 20) (by decide +kernel)
    · exact (e8 16 (by decide)) ▸ hword (o := 16) (v := .var 21) (by decide +kernel)
    · exact (e8 24 (by decide)) ▸ hword (o := 24) (v := .var 22) (by decide +kernel)
    · exact (e8 32 (by decide)) ▸ hword (o := 32) (v := .var 23) (by decide +kernel)
    · exact (e8 40 (by decide)) ▸ hword (o := 40) (v := .var 18) (by decide +kernel)
  have hk := BodyKept.start H (List.pairwise_append.mp (apart_written hC)).2.1 hsp (hl.1.df.trans hC.pre.1) hsv (hl.1.kept_ro hwf) hs
  refine cont st1 hl.2.2 ⟨hk, (hreg .rbp _ rfl).trans ?_, fun _ h ↦ (by cases h), fun b hb q hq ↦ hs q fun hx ↦ H.stk_blocks (stk_ret H hx) (inr_reg ⟨b, hb, hq⟩), fun q hq ↦ hs q fun hx ↦
    H.stk_blocks (stk_ret H hx) (inl_reg hq), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩ (hreg .rdi _ rfl) (hreg .rsi _ rfl) (hreg .rdx _ rfl) hr1
  exact e8 40 (by decide)

/-- The words of the frame after the three copies. -/
abbrev ws3 (g : ProductsArgs) (m0 : MachineData) (B : Fin 3 → BitVec 64) : List (Nat × Nat) :=
  [(64, (reg m0 .rdx).toNat), (32, (reg m0 .rsi).toNat), (328, (g.leaves 0).values.length), (120, g.D), (1208, (g.leaves 0).ones.length), (1200, (g.leaves 1).ones.length), (2304, (g.leaves 2).ones.length),
    (1720, (B 0).toNat), (480, (B 1).toNat), (632, (B 2).toNat), (2912, (reg m0 .rdi).toNat)]

omit [Host] in
theorem ofNat_word {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **The last words** (267 to 310), with the address of `IN_TASK` from `__tls_get_addr`. -/
theorem finish (H : Home') (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hp : Placed productsCode k) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hSr : Sr + 3184 ≤ S) (hD : g.D < 60)
    (h : Inv' (depth m0) 3 (ws3 g m0 B) B σ' st.data) (hpc : st.pc = Host.addrOf (k + 267)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (At k 310 (Build rt S σ T pool wp tb cell sc g m0 0)) st := by
  have h120 := h.words (120, g.D) (by simp)
  refine h.walk H hp (vs := [BitVec.ofNat 64 g.D]) w267 hpc (fun _ h ↦ by cases h) (fun w hw ↦ ?_) ⟨rfl, trivial⟩ hr
    ⟨⟨0, [(0, 0, 8), (0, 616, 624), (0, 2216, 2224), (0, 2616, 2624)], depth m0 + 8, by decide +kernel, by omega, fun st1 hl hr1 hI ↦ ?_⟩, trivial⟩
  · rw [List.mem_singleton.mp hw]
    exact frame_in H rfl (ByteWord.ofNat h120)
  have hrs : at267.regions (gB m0 [BitVec.ofNat 64 g.D]) = frameReg m0 :: rsB m0 := rfl
  have hl' : Leaf.Holds (at267.envAt k (gB m0 [BitVec.ofNat 64 g.D]) st.data) k _ st1 := hl
  have tw := fun {o v} (hx : hasWord at267 w267.S0 0 (o + 8) v = true) ↦ tmpl_word H hrs hl' (o := o) (v := v) hx
  have w608 : FW m0 st1.data 608 (24 * (g.D + 1)) := by
    have := tw (o := 608) (v := .bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 8)) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 8)) (.lit 2))) (by decide +kernel)
    have e : Sym.eval (at267.envAt k (gB m0 [BitVec.ofNat 64 g.D]) st.data) (.bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 8)) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 8)) (.lit 2))) =
        BitVec.ofNat 64 (24 * (g.D + 1)) := by
      show BinOp.add.apply .W64 (BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 g.D) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 8))
        (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 g.D) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
      simp only [add64, mul64, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
      congr 1
      omega
    rw [e, ofNat_word (by omega)] at this
    exact this
  have w2208 : FW m0 st1.data 2208 (g.D + 1) := by
    have := tw (o := 2208) (v := .bin .add .W64 (.var 21) (.lit 1)) (by decide +kernel)
    have e : Sym.eval (at267.envAt k (gB m0 [BitVec.ofNat 64 g.D]) st.data) (.bin .add .W64 (.var 21) (.lit 1)) = BitVec.ofNat 64 (g.D + 1) := by
      show BinOp.add.apply .W64 (BitVec.ofNat 64 g.D) (BitVec.ofNat 64 1) = _
      rw [add64, ← BitVec.ofNat_add]
    rw [e, ofNat_word (by omega)] at this
    exact this
  have w2608 : FW m0 st1.data 2608 384307168202282326 := tw (o := 2608) (v := .lit 384307168202282326) (by decide +kernel)
  have I1 := hI ((608, 24 * (g.D + 1)) :: (2208, g.D + 1) :: (2608, 384307168202282326) :: ws3 g m0 B) (fun p hp' ↦ by
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact .inr w608
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact .inr w2208
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact .inr w2608
    refine .inl ⟨hp', ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  -- `__tls_get_addr`
  have hT0 : ProverAsm.Statement.TlsIndexAt m0.dmem (addrOf inTaskTlsIndexLabel) := by
    have hpre := hC.pre
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, h1, h2, -⟩ := hpre
    exact ⟨h1, (hreg.1 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).1.1, h2⟩
  have hT1 : ProverAsm.Statement.TlsIndexAt st1.data.dmem (addrOf inTaskTlsIndexLabel) := (ro_of hC ⟨hC.constants.1, hC.constants.2.1⟩).tlsIndexAt H I1.kept (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))) hT0
  have hdi : reg st1.data .rdi = addrOf inTaskTlsIndexLabel := tmpl_reg hl' (show w267.S0.reg .rdi = some (.label inTaskTlsIndexLabel) by decide +kernel)
  have hf : ∀ l : List (BitVec 64 × Nat), l.filter (· ∉ ([] : List (BitVec 64 × Nat))) = l := fun l ↦ List.filter_eq_self.mpr fun _ _ ↦ by simp
  refine rt_step H (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ') hSr I1.kept hl.2.2.1 (fun h1 h2 ↦ ⟨h1, by rw [hdi]; exact hT1.1, by rw [hdi]; exact hT1.2.1, h2⟩) hr1 fun m' ⟨⟨σ'', hpost, hlive, hax, hh⟩, hdf⟩ ↦
    ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [], _, [], hpost, hh, hdf, fun b ↦ by rw [hlive]; simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim,
      fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup I1.kept, fun st2 e hk2 ha ↦ ?_⟩
  subst e
  rw [hf] at ha
  have hax' : reg st2.data .rax = tb := by
    rw [hax, hdi, show wordOf st1.data.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 = 0 from hT1.2.2.2]
    exact BitVec.add_zero _
  have hbx : reg st2.data .rbx = BitVec.ofNat 64 g.D := (ha.regs .rbx rfl).trans (tmpl_reg hl' (show w267.S0.reg .rbx = some (.var 21) by decide +kernel))
  have h15 : reg st2.data .r15 = BitVec.ofNat 64 576460752303423488 := (ha.regs .r15 rfl).trans (tmpl_reg hl' (show w267.S0.reg .r15 = some (.lit 576460752303423488) by decide +kernel))
  have I2 := I1.keep (ws' := (608, 24 * (g.D + 1)) :: (2208, g.D + 1) :: (2608, 384307168202282326) :: ws3 g m0 B) hk2 (ha.regs .rbp rfl) ha.frame ha.blocks (fun q hq ↦ ha.written q hq id) fun p hp' ↦ .inl ⟨hp', by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩
  refine I2.walk H hp (vs := [tb, BitVec.ofNat 64 g.D]) w279 (ha.pc.trans hl.2.2.2) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) ⟨trivial, trivial⟩ ha.reach
    ⟨⟨8, [(0, 136, 144), (0, 584, 592), (0, 296, 304), (0, 288, 296), (0, 608, 616), (0, 80, 88)], depth m0, by decide +kernel, by omega, fun st3 hl3 _ hI3 ↦ ?_⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact hax'
    · exact hbx
    · exact h15
  have hl3' : Leaf.Holds (at279.envAt k (gB m0 [tb, BitVec.ofNat 64 g.D]) st2.data) k _ st3 := hl3
  have tw3 := fun {o v} (hx : hasWord at279 w279.S0 0 (o + 8) v = true) ↦ tmpl_word H (A := at279) (rs := rsB m0) rfl hl3' (o := o) (v := v) hx
  have I3 := hI3 ((608, 24 * (g.D + 1)) :: (2208, g.D + 1) :: (2608, 384307168202282326) :: ws3 g m0 B) fun p hp' ↦ .inl ⟨hp', by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩
  refine .done _ ⟨hl3.2.2, σ'', sc.lines, ⟨B, fun _ ↦ ⟨0, 0⟩, fun _ _ ↦ ⟨0, 0⟩, g.ps.heap.proof⟩, ?_⟩
  have W := fun o v (hp' : (o, v) ∈ (608, 24 * (g.D + 1)) :: (2208, g.D + 1) :: (2608, 384307168202282326) :: ws3 g m0 B) ↦ I3.words (o, v) hp'
  have hn := fun {o v : Nat} {e : Sym} (hx : hasWord at279 w279.S0 0 (o + 8) e = true) (he : (Sym.eval (at279.envAt k (gB m0 [tb, BitVec.ofNat 64 g.D]) st2.data) e).toNat = v) ↦
    (he ▸ tw3 hx : FW m0 st3.data o v)
  refine {
    lt := by decide
    kept := (kept_body H).mpr (I3.kept.perm (.of_eq ?_))
    rbp := I3.rbp
    rax := tmpl_reg hl3' (show w279.S0.reg .rax = some (.lit 0) by decide +kernel)
    r15 := tmpl_reg hl3' (show w279.S0.reg .r15 = some (.lit 576460752303423488) by decide +kernel)
    fixed := {
      ps := W 64 _ (by simp)
      inTask := hn (o := 72) (e := .bin .add .W64 (.var 21) (.label inTaskDtpoffLabel)) (by decide +kernel) (congrArg BitVec.toNat (add64 _ _))
      depth := W 120 _ (by simp)
      result := W 2912 _ (by simp)
      runLen := fun t ↦ match t with
        | 0 => W 1208 _ (by simp)
        | 1 => W 1200 _ (by simp)
        | 2 => W 2304 _ (by simp)
      runPtr := fun t ↦ match t with
        | 0 => W 1720 _ (by simp)
        | 1 => W 480 _ (by simp)
        | 2 => W 632 _ (by simp)
      runs := fun t ↦ I3.runs t t.isLt }
    index := hn (o := 128) (e := .lit 0) (by decide +kernel) rfl
    leaves := W 32 _ (by simp)
    stored := W 328 _ (by simp)
    depth3 := hn (o := 576) (e := .bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))) (by decide +kernel) ?_
    depth112 := hn (o := 600) (e := .bin .and .W32 (.un .trunc .W32 (.var 22)) (.lit 112)) (by decide +kernel) ?_
    depth124 := hn (o := 280) (e := .bin .and .W32 (.un .trunc .W32 (.var 22)) (.lit 124)) (by decide +kernel) ?_
    depthNeg := hn (o := 288) (e := .un .neg .W64 (.bin .and .W64 (.var 22) (.lit 18446744073709551612))) (by decide +kernel) (congrArg BitVec.toNat (neg4 (by omega)))
    outerBytes := W 608 _ (by simp)
    outerLen := W 2208 _ (by simp)
    rounds := W 2608 _ (by simp)
    built := fun _ h ↦ absurd h (Nat.not_lt_zero _)
    left := fun u _ ↦ ?_
    transcript := ?_ }
  · unfold Bufs.blocksAt
    rw [← runBl_three]
    simp only [Nat.not_lt_zero, ite_false, taken, ProductsArgs.taken, PsArgs.proofBlock, List.append_assoc]
  · show (BinOp.add.apply .W64 (BitVec.ofNat 64 g.D) (BinOp.mul.apply .W64 (BitVec.ofNat 64 g.D) (BitVec.ofNat 64 2))).toNat = _
    rw [add64, mul64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ofNat_word (by omega)]
    omega
  · have : g.D &&& 112 ≤ g.D := Nat.and_le_left
    exact (congrArg BitVec.toNat (and32 (by omega) (by decide))).trans (ofNat_word (by omega))
  · have : g.D &&& 124 ≤ g.D := Nat.and_le_left
    exact (congrArg BitVec.toNat (and32 (by omega) (by decide))).trans (ofNat_word (by omega))
  · have hL := (hC.pre.2.2.2.2.2.1 u).1
    refine ProverAsm.Bus.X64.Products.LeavesAt.keep hL (R := fun q ↦ st3.data.dmem.get? q ≠ m0.dmem.get? q) (fun q hq ↦ not_not.mp hq) fun q ⟨r, hr', hin⟩ _ hne ↦ hne ?_
    have blk : ∀ (a : BitVec 64) (z cap len : Nat), (a, z * cap) ∈ (g.bufs u).blocks ∨ z * cap = 0 → len ≤ cap → InRange a (z * len) q → st3.data.dmem.get? q = m0.dmem.get? q := fun a z cap len hb hle hq ↦ by
      have hq' : InRange a (z * cap) q := Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left z hle)
      rcases hb with hb | hb
      · exact I3.same _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hb⟩)) q hq'
      · rw [hb] at hq'
        exact absurd hq' (Nat.not_lt_zero _)
    have inb : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ [((g.bufs u).values.1, 24 * (g.bufs u).values.2), ((g.bufs u).fours.1, 24 * (g.bufs u).fours.2), ((g.bufs u).sixteens.1, 24 * (g.bufs u).sixteens.2),
        ((g.bufs u).ones.1, 16 * (g.bufs u).ones.2)] → (a, n) ∈ (g.bufs u).blocks ∨ n = 0 := fun {a n} hm ↦ by
      by_cases h0 : n = 0
      · exact .inr h0
      · exact .inl (List.mem_filter.mpr ⟨hm, by simpa using Nat.pos_of_ne_zero h0⟩)
    obtain ⟨⟨⟨⟨c1, a1, -, -, a2, -⟩, -⟩, a3⟩, ⟨⟨⟨c2, b1, -, -, b2, -⟩, -⟩, b3⟩, ⟨⟨⟨c3, d1, -, -, d2, -⟩, -⟩, d3⟩, ⟨c4, e1, -, -, e2, -⟩, e3, -⟩ := hL
    have q1 := UsizeAt.unique a1 a3
    have q2 := UsizeAt.unique b1 b3
    have q3 := UsizeAt.unique d1 d3
    have q4 := UsizeAt.unique e1 e3
    simp only [leavesFoot, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    · refine I3.written q ⟨(reg m0 .rsi, 3 * leavesBytes), List.mem_append_left _ (.tail _ (.head _)), ?_⟩
      have hi : (q - off (reg m0 .rsi) (leavesBytes * u.val)).toNat < 96 := hin
      have e := eq_add_off (a := off (reg m0 .rsi) (leavesBytes * u.val)) (q := q)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at e
      rw [← e]
      exact inRange_lt' (by have := u.isLt; simp only [leavesBytes, off] at hi ⊢; omega)
    · exact blk _ 24 _ _ (inb (.head _)) (by omega) hin
    · exact blk _ 24 _ _ (inb (.tail _ (.head _))) (by omega) hin
    · exact blk _ 24 _ _ (inb (.tail _ (.tail _ (.head _)))) (by omega) hin
    · exact blk _ 16 _ _ (inb (.tail _ (.tail _ (.tail _ (.head _))))) (by omega) hin
  · obtain ⟨-, -, -, -, -, -, -, -, ⟨hps, hgr, -⟩, -⟩ := hC.pre
    have hlv := ProverAsm.Transcript.X64Tier.ProverStateAt.live hps
    have rest : ∀ b ∈ psRest g, b ∈ Kit.written g m0 := fun b hb ↦ List.mem_append_right _ hb
    have T0 : TranscriptIn σ m0.dmem (reg m0 .rdx) g.ps g.ps.sponge [] g.ps.heap.proof := ⟨hgr, by rw [List.append_nil]; exact hps⟩
    have spl : ∀ b ∈ g.ps.heap.blocks, b ∈ taken g ∨ b ∈ psRest g := fun b hb ↦ by
      unfold TranscriptTier.PsHeap.blocks at hb
      rw [List.append_assoc] at hb
      exact (List.mem_append.mp hb).imp (List.mem_append_right _) id
    refine TranscriptIn.keep T0 (fun q ⟨r, hr', hin⟩ ↦ ?_) fun b hb ↦ (spl b hb).elim (fun hb ↦ I3.kept.own.live b (List.mem_append_right _ hb)) fun hb ↦
      psRest_live H rest (fun b hb ↦ hlv b (by unfold TranscriptTier.PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb)) I3.kept b hb
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact I3.written q ⟨_, List.mem_append_left _ (.tail _ (.tail _ (.head _))), hin⟩
    · exact (spl r hr').elim (fun hb ↦ I3.same r hb q hin) fun hb ↦ I3.written q ⟨r, rest r hb, hin⟩

omit [Host] in
theorem _root_.ProverAsm.Bus.X64.Products.Kit.ByteWord.trans_ofNat {d : DataMem} {a v : BitVec 64} {n : Nat} (h : ByteWord d a n (BitVec.ofNat 64 v.toNat)) : ByteWord d a n v := by
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

omit [Host] in
/-- The word of a `Leaves` for the length of a list, its address, and the number of the stored leaves. -/
theorem arg_words (hL : ∀ t : Fin 3, LeavesAt m0.dmem (off (reg m0 .rsi) (leavesBytes * t.val)) (g.bufs t) (g.leaves t)) (t : Fin 3) :
    UsizeAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (96 * t.val + 88)) (g.leaves t).ones.length ∧ UsizeAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (96 * t.val + 80)) (g.bufs t).ones.1.toNat ∧
      UsizeAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (96 * t.val + 16)) (g.leaves t).values.length := by
  obtain ⟨⟨⟨⟨_, -, -, v, -⟩, -⟩, -⟩, -, -, ⟨_, -, o1, o2, -⟩, -⟩ := hL t
  have e : ∀ a b : Nat, off (off (reg m0 .rsi) a) b = reg m0 .rsi + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e] at v
  rw [e, e] at o1 o2
  exact ⟨o2, o1, v⟩

omit [Host] in
theorem zero_len {N : Nat} (h : N < 2 ^ 64) {b : Bool} (hb : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 N)) (BitVec.ofNat 64 0) = b) : b = decide (N = 0) := by
  have e : BinOp.and.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 N) = BitVec.ofNat 64 N := by
    show BitVec.setWidth 64 (BitVec.setWidth 64 _ &&& BitVec.setWidth 64 _) = _
    simp only [BitVec.setWidth_eq, BitVec.and_self]
  rw [e] at hb
  rw [eq64 hb, decide_eq_decide, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- What the stretches after the frame is made share: the contracts, and that the trees are small. -/
structure Env1 (rt : Runtime) (S Sr : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (k : Nat) : Prop where
  home : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
  call : ProductsCall rt S σ T pool wp tb cell sc g m0
  placed : Placed productsCode k
  tls : TlsGetAddrSpec rt Sr tb
  plt : PltJmp "__tls_get_addr"
  mal : MallocSpec rt Sr
  room : Sr + 3184 ≤ S
  depth : g.D < 60

/-- The goal of this stretch. -/
abbrev Goal1 (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (k : Nat) (s0 st : MachineState) : Prop :=
  At k 310 (Build rt S σ T pool wp tb cell sc g m0 0) st ∨ ProductsRefused k s0 st

local notation "Env'" => Env1 rt S Sr σ T pool wp tb cell sc g m0 k
local notation "Goal'" => Goal1 rt S σ T pool wp tb cell sc g m0 k s0

theorem Env1.args (E : Env') : ∀ t : Fin 3, LeavesAt m0.dmem (off (reg m0 .rsi) (leavesBytes * t.val)) (g.bufs t) (g.leaves t) := fun t ↦ (E.call.pre.2.2.2.2.2.1 t).1

/-- The third list, and the rest (187). -/
theorem from187 (E : Env') (h : Inv' (depth m0) 2 [(64, (reg m0 .rdx).toNat), (32, (reg m0 .rsi).toNat), (328, (g.leaves 0).values.length), (120, g.D), (1208, (g.leaves 0).ones.length),
      (1200, (g.leaves 1).ones.length), (480, (B 1).toNat), (2912, (reg m0 .rdi).toNat)] B σ' st.data) (hpc : st.pc = Host.addrOf (k + 187)) (r12 : reg st.data .r12 = BitVec.ofNat 64 (g.leaves 1).ones.length)
    (r15 : reg st.data .r15 = B 0) (r13 : reg st.data .r13 = reg m0 .rsi) (hr : Reaches s0 st) : Eventually (step1 Host.exe) Goal' st := by
  have H := E.home
  obtain ⟨a1, a2, -⟩ := arg_words E.args 2
  have hN : (g.leaves 2).ones.length < 2 ^ 64 := a1.1
  have hrs : at187.regions (gB m0 [BitVec.ofNat 64 (g.leaves 1).ones.length, B 0, B 1, BitVec.ofNat 64 (g.leaves 2).ones.length, (g.bufs 2).ones.1]) = frameReg m0 :: rsB m0 := rfl
  refine h.walk H E.placed (vs := [BitVec.ofNat 64 (g.leaves 1).ones.length, B 0, B 1, BitVec.ofNat 64 (g.leaves 2).ones.length, (g.bufs 2).ones.1]) w187 hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, rfl, trivial⟩ hr
    ⟨⟨8, [(0, 640, 648), (0, 2312, 2320), (0, 1728, 1736), (0, 704, 728)], depth m0, by decide +kernel, by omega, fun st1 hl hr1 hI ↦ ?_⟩,
      ⟨0, [(0, 0, 8), (0, 2312, 2320), (0, 1728, 1736), (0, 704, 728)], depth m0 + 8, by decide +kernel, by omega, fun st1 hl hr1 hI ↦ ?_⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact r12
    · exact r15
    · exact r13.trans (BitVec.add_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact frame_in H hrs (ByteWord.of (h.words (480, (B 1).toNat) (by simp)) rfl)
    · exact h.arg (o := 280) (by decide) a1
    · exact (h.arg (o := 272) (by decide) a2).trans_ofNat
  · have hl' : Leaf.Holds (at187.envAt k (gB m0 [BitVec.ofNat 64 (g.leaves 1).ones.length, B 0, B 1, BitVec.ofNat 64 (g.leaves 2).ones.length, (g.bufs 2).ones.1]) st.data) k _ st1 := hl
    have h0 : (g.leaves 2).ones.length = 0 := of_decide_eq_true (zero_len hN (show _ = true from hl.2.1.1)).symm
    have w1 : FW m0 st1.data 632 8 := tmpl_word H hrs hl' (o := 632) (v := .lit 8) (by decide +kernel)
    have w2 : FW m0 st1.data 2304 (g.leaves 2).ones.length := ofNat_word hN ▸ tmpl_word H hrs hl' (o := 2304) (v := .var 24) (by decide +kernel)
    have w3 : FW m0 st1.data 1720 (B 0).toNat := tmpl_word H hrs hl' (o := 1720) (v := .var 22) (by decide +kernel)
    have I1 := Inv.none (t := 2) (hI (ws3 g m0 (Function.update B 2 8)) fun p hp' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 6 exact .inl ⟨by simp, rfl⟩
      · exact .inr w2
      · exact .inr w3
      · exact .inl ⟨by simp [Function.update], rfl⟩
      · exact .inr w1
      · exact .inl ⟨by simp, rfl⟩) h0
    exact (finish H E.call E.placed E.tls E.plt E.room E.depth I1 hl.2.2 hr1).mono fun _ ↦ .inl
  · have hl' : Leaf.Holds (at187.envAt k (gB m0 [BitVec.ofNat 64 (g.leaves 1).ones.length, B 0, B 1, BitVec.ofNat 64 (g.leaves 2).ones.length, (g.bufs 2).ones.1]) st.data) k _ st1 := hl
    have h0 : (g.leaves 2).ones.length ≠ 0 := of_decide_eq_false (zero_len hN (show _ = false from hl.2.1.1)).symm
    have w2 : FW m0 st1.data 2304 (g.leaves 2).ones.length := ofNat_word hN ▸ tmpl_word H hrs hl' (o := 2304) (v := .var 24) (by decide +kernel)
    have w3 : FW m0 st1.data 1720 (B 0).toNat := tmpl_word H hrs hl' (o := 1720) (v := .var 22) (by decide +kernel)
    have I1 := hI [(64, (reg m0 .rdx).toNat), (32, (reg m0 .rsi).toNat), (328, (g.leaves 0).values.length), (120, g.D), (1208, (g.leaves 0).ones.length), (1200, (g.leaves 1).ones.length),
      (2304, (g.leaves 2).ones.length), (1720, (B 0).toNat), (480, (B 1).toNat), (2912, (reg m0 .rdi).toNat)] fun p hp' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 6 exact .inl ⟨by simp, rfl⟩
      · exact .inr w2
      · exact .inr w3
      · exact .inl ⟨by simp, rfl⟩
      · exact .inl ⟨by simp, rfl⟩
    refine Inv.copied (t := 2) k2 H E.placed E.mal E.room E.args I1 hl.2.2.1 hl.2.2.2 h0 ((tmpl_reg hl' (show w187.S1.reg .rdi = some (.bin .shl .W64 (.var 24) (.lit 4)) by decide +kernel)).trans (shl4_ofNat _))
      (tmpl_reg hl' (show w187.S1.reg .r14 = some (.var 25) by decide +kernel)) (tmpl_reg hl' (show w187.S1.reg .r15 = some (.var 24) by decide +kernel)) (fun o ho ↦ by cases ho; decide) ⟨203, by simp, rfl⟩ hr1
      (fun _ ↦ .inr) fun st2 σ2 buf hpc2 _ _ _ hI2 hr2 ↦ ?_
    refine (finish H E.call E.placed E.tls E.plt E.room E.depth (B := Function.update B 2 buf) (hI2 _ fun p hp' ↦ ?_) hpc2 hr2).mono fun _ ↦ .inl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 7 exact .inl ⟨by simp, rfl⟩
    · exact .inl ⟨by simp [Function.update], rfl⟩
    · exact .inl ⟨by simp [Function.update], rfl⟩
    · exact .inr ⟨632, rfl, by simp⟩
    · exact .inl ⟨by simp, rfl⟩

/-- The second list, and the rest (111). -/
theorem from111 (E : Env') (h : Inv' (depth m0) 1 [(64, (reg m0 .rdx).toNat), (32, (reg m0 .rsi).toNat), (328, (g.leaves 0).values.length), (120, g.D), (1208, (g.leaves 0).ones.length), (480, 8)] B σ' st.data)
    (hpc : st.pc = Host.addrOf (k + 111)) (rax : reg st.data .rax = BitVec.ofNat 64 (g.leaves 0).ones.length) (r15 : reg st.data .r15 = B 0) (r12 : reg st.data .r12 = reg m0 .rdi)
    (r13 : reg st.data .r13 = reg m0 .rsi) (hr : Reaches s0 st) : Eventually (step1 Host.exe) Goal' st := by
  have H := E.home
  obtain ⟨a1, a2, -⟩ := arg_words E.args 1
  have hN : (g.leaves 1).ones.length < 2 ^ 64 := a1.1
  have hrs : at111.regions (gB m0 [BitVec.ofNat 64 (g.leaves 0).ones.length, B 0, reg m0 .rdi, BitVec.ofNat 64 (g.leaves 1).ones.length, (g.bufs 1).ones.1, 8#64]) = frameReg m0 :: rsB m0 := rfl
  refine h.walk H E.placed (vs := [BitVec.ofNat 64 (g.leaves 0).ones.length, B 0, reg m0 .rdi, BitVec.ofNat 64 (g.leaves 1).ones.length, (g.bufs 1).ones.1, 8#64]) w111 hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_)
    ⟨trivial, rfl, trivial⟩ hr
    ⟨⟨8, [(0, 1208, 1216), (0, 680, 704), (0, 2920, 2928)], depth m0, by decide +kernel, by omega, fun st1 hl hr1 hI ↦ ?_⟩,
      ⟨0, [(0, 0, 8), (0, 1208, 1216), (0, 680, 704), (0, 2920, 2928)], depth m0 + 8, by decide +kernel, by omega, fun st1 hl hr1 hI ↦ ?_⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact rax
    · exact r15
    · exact r12
    · exact r13.trans (BitVec.add_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact h.arg (o := 184) (by decide) a1
    · exact (h.arg (o := 176) (by decide) a2).trans_ofNat
    · exact frame_in H hrs (ByteWord.of (h.words (480, 8) (by simp)) rfl)
  all_goals
    have hl' : Leaf.Holds (at111.envAt k (gB m0 [BitVec.ofNat 64 (g.leaves 0).ones.length, B 0, reg m0 .rdi, BitVec.ofNat 64 (g.leaves 1).ones.length, (g.bufs 1).ones.1, 8#64]) st.data) k _ st1 := hl
    have w1 : FW m0 st1.data 1200 (g.leaves 1).ones.length := ofNat_word hN ▸ tmpl_word H hrs hl' (o := 1200) (v := .var 24) (by decide +kernel)
    have w2 : FW m0 st1.data 2912 (reg m0 .rdi).toNat := tmpl_word H hrs hl' (o := 2912) (v := .var 23) (by decide +kernel)
    have I1 := hI [(64, (reg m0 .rdx).toNat), (32, (reg m0 .rsi).toNat), (328, (g.leaves 0).values.length), (120, g.D), (1208, (g.leaves 0).ones.length), (1200, (g.leaves 1).ones.length), (480, 8),
      (2912, (reg m0 .rdi).toNat)] fun p hp' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 5 exact .inl ⟨by simp, rfl⟩
      · exact .inr w1
      · exact .inl ⟨by simp, rfl⟩
      · exact .inr w2
  · have h0 : (g.leaves 1).ones.length = 0 := of_decide_eq_true (zero_len hN (show _ = true from hl.2.1.1)).symm
    exact from187 E (Inv.none (t := 1) I1 h0) hl.2.2 (tmpl_reg hl' (show w111.S0.reg .r12 = some (.var 24) by decide +kernel)) (tmpl_reg hl' (show w111.S0.reg .r15 = some (.var 22) by decide +kernel))
      ((tmpl_reg hl' (show w111.S0.reg .r13 = some (.ptr 1 0) by decide +kernel)).trans (BitVec.add_zero _)) hr1
  · have h0 : (g.leaves 1).ones.length ≠ 0 := of_decide_eq_false (zero_len hN (show _ = false from hl.2.1.1)).symm
    refine Inv.copied (t := 1) k1 H E.placed E.mal E.room E.args I1 hl.2.2.1 hl.2.2.2 h0 ((tmpl_reg hl' (show w111.S1.reg .rdi = some (.bin .shl .W64 (.var 24) (.lit 4)) by decide +kernel)).trans (shl4_ofNat _))
      (tmpl_reg hl' (show w111.S1.reg .r14 = some (.var 25) by decide +kernel)) (tmpl_reg hl' (show w111.S1.reg .r12 = some (.var 24) by decide +kernel)) (fun o ho ↦ by cases ho; decide) ⟨125, by simp, rfl⟩ hr1
      (fun _ ↦ .inr) fun st2 σ2 buf hpc2 g13 g15 _ hI2 hr2 ↦ ?_
    have g13 := g13.trans ((tmpl_reg hl' (show w111.S1.reg .r13 = some (.ptr 1 0) by decide +kernel)).trans (BitVec.add_zero _))
    have g15 : reg st2.data .r15 = B 0 := g15.trans (tmpl_reg hl' (show w111.S1.reg .r15 = some (.var 22) by decide +kernel))
    have I2 := hI2 [(64, (reg m0 .rdx).toNat), (32, (reg m0 .rsi).toNat), (328, (g.leaves 0).values.length), (120, g.D), (1208, (g.leaves 0).ones.length), (1200, (g.leaves 1).ones.length), (480, buf.toNat),
      (2912, (reg m0 .rdi).toNat)] fun p hp' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 6 exact .inl ⟨by simp, rfl⟩
      · exact .inr ⟨480, rfl, rfl⟩
      · exact .inl ⟨by simp, rfl⟩
    refine I2.walk H E.placed (vs := [B 0, BitVec.ofNat 64 (g.leaves 1).ones.length]) w185 hpc2 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, trivial⟩ hr2
      ⟨⟨8, [], depth m0, by decide +kernel, by omega, fun st3 hl3 hr3 hI3 ↦ ?_⟩, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact g13.trans (BitVec.add_zero _).symm
      · exact g15
    · rw [List.mem_singleton.mp hw]
      exact frame_in H rfl (ByteWord.ofNat (I2.words (1200, (g.leaves 1).ones.length) (by simp)))
    · have hl3' : Leaf.Holds (at185.envAt k (gB m0 [B 0, BitVec.ofNat 64 (g.leaves 1).ones.length]) st2.data) k _ st3 := hl3
      refine from187 E (B := Function.update B 1 buf) (hI3 _ fun p hp' ↦ .inl ⟨hp', ?_⟩) hl3.2.2 (tmpl_reg hl3' (show w185.S0.reg .r12 = some (.var 22) by decide +kernel))
        (tmpl_reg hl3' (show w185.S0.reg .r15 = some (.var 21) by decide +kernel)) ((tmpl_reg hl3' (show w185.S0.reg .r13 = some (.ptr 1 0) by decide +kernel)).trans (BitVec.add_zero _)) hr3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The asserts, the first list, and the rest (10). -/
theorem from10 (E : Env') (h : Inv' (depth m0) 0 [] B σ' st.data) (hpc : st.pc = Host.addrOf (k + 10)) (rdi : reg st.data .rdi = reg m0 .rdi) (rsi : reg st.data .rsi = reg m0 .rsi)
    (rdx : reg st.data .rdx = reg m0 .rdx) (hr : Reaches s0 st) : Eventually (step1 Host.exe) Goal' st := by
  have H := E.home
  obtain ⟨a1, a2, l0⟩ := arg_words E.args 0
  obtain ⟨-, -, l1⟩ := arg_words E.args 1
  obtain ⟨-, -, l2⟩ := arg_words E.args 2
  have hN : (g.leaves 0).ones.length < 2 ^ 64 := a1.1
  have hlen : ∀ t, 0 < (g.leaves t).values.length ∧ (g.leaves t).values.length ≤ 2 ^ g.D := fun t ↦ by
    obtain ⟨-, h1, ⟨h2, h3, -⟩, -⟩ := E.call.pre.2.2.2.2.2.1 t
    exact ⟨h2, h1 ▸ h3⟩
  let vs : List (BitVec 64) := [reg m0 .rdi, reg m0 .rdx, BitVec.ofNat 64 (g.leaves 0).values.length, BitVec.ofNat 64 (g.leaves 1).values.length, BitVec.ofNat 64 (g.leaves 2).values.length,
    BitVec.ofNat 64 (g.leaves 0).ones.length, (g.bufs 0).ones.1]
  let eD : Sym := .ite (.not (.cmp .ult .W64 (.var 23) (.lit 2))) (.bin .sub .W64 (.lit 64) (.un .clz .W64 (.bin .add .W64 (.var 23) (.lit 18446744073709551615)))) (.lit 0)
  have hrs : at10.regions (gB m0 vs) = frameReg m0 :: rsB m0 := rfl
  have hD : (eD.eval (at10.envAt k (gB m0 vs) st.data)).toNat = g.D := by
    refine (ProverAsm.Bus.X64.Products.E.dS_toNat (BitVec.ofNat 64 (g.leaves 0).values.length)).trans ?_
    rw [ofNat_word l0.1]
    exact E.call.pre.2.2.2.2.2.2.2.1.symm
  have fit : ∀ t v, v = BitVec.ofNat 64 ((g.leaves t).values.length - 1) → CmpOp.ult.apply .W64 v (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (eD.eval (at10.envAt k (gB m0 vs) st.data))) = true := fun t v hv ↦
    fits (hlen t).1 (hlen t).2 (by have := E.depth; omega) hv hD
  have f0 := fit 0 (BinOp.add.apply .W64 (BitVec.ofNat 64 (g.leaves 0).values.length) (BitVec.ofNat 64 18446744073709551615)) (by
    have := (hlen 0).1
    have := l0.1
    rw [add64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)
  have f1 := fit 1 _ (sub_ofNat (hlen 1).1)
  have f2 := fit 2 _ (sub_ofNat (hlen 2).1)
  refine h.walk H E.placed (vs := vs) w10 hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩ hr
    ⟨⟨8, [(0, 40, 48), (0, 128, 136), (0, 336, 344), (0, 72, 80)], depth m0, by decide +kernel, by omega, fun st1 hl _ _ ↦ absurd (f0.symm.trans (not_eq (show (!_) = true from hl.2.1.1))) (by decide)⟩,
      ⟨8, [(0, 40, 48), (0, 128, 136), (0, 336, 344), (0, 72, 80)], depth m0, by decide +kernel, by omega, fun st1 hl _ _ ↦ absurd (f1.symm.trans (not_eq (show (!_) = true from hl.2.1.1))) (by decide)⟩,
      ⟨8, [(0, 40, 48), (0, 128, 136), (0, 336, 344), (0, 72, 80)], depth m0, by decide +kernel, by omega, fun st1 hl _ _ ↦ absurd (f2.symm.trans (not_eq (show (!_) = true from hl.2.1.1))) (by decide)⟩,
      ⟨8, [(0, 1216, 1224), (0, 488, 496), (0, 40, 48), (0, 128, 136), (0, 336, 344), (0, 72, 80)], depth m0, by decide +kernel, by omega, fun st1 hl hr1 hI ↦ ?_⟩,
      ⟨0, [(0, 0, 8), (0, 1216, 1224), (0, 488, 496), (0, 40, 48), (0, 128, 136), (0, 336, 344), (0, 72, 80)], depth m0 + 8, by decide +kernel, by omega, fun st1 hl hr1 hI ↦ ?_⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact rdi
    · exact rsi.trans (BitVec.add_zero _).symm
    · exact rdx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact h.arg (o := 16) (by decide) l0
    · exact h.arg (o := 112) (by decide) l1
    · exact h.arg (o := 208) (by decide) l2
    · exact h.arg (o := 88) (by decide) a1
    · exact (h.arg (o := 80) (by decide) a2).trans_ofNat
  all_goals
    have hl' : Leaf.Holds (at10.envAt k (gB m0 vs) st.data) k _ st1 := hl
    have w1 : FW m0 st1.data 64 (reg m0 .rdx).toNat := tmpl_word H hrs hl' (o := 64) (v := .var 22) (by decide +kernel)
    have w2 : FW m0 st1.data 32 (reg m0 .rsi).toNat := by
      have := tmpl_word H hrs hl' (o := 32) (v := .ptr 1 0) (by decide +kernel)
      rwa [show Sym.eval (at10.envAt k (gB m0 vs) st.data) (.ptr 1 0) = reg m0 .rsi from BitVec.add_zero _] at this
    have w3 : FW m0 st1.data 328 (g.leaves 0).values.length := ofNat_word l0.1 ▸ tmpl_word H hrs hl' (o := 328) (v := .var 23) (by decide +kernel)
    have w4 : FW m0 st1.data 120 g.D := hD ▸ tmpl_word H hrs hl' (o := 120) (v := eD) (by decide +kernel)
    have w5 : FW m0 st1.data 1208 (g.leaves 0).ones.length := ofNat_word hN ▸ tmpl_word H hrs hl' (o := 1208) (v := .var 26) (by decide +kernel)
    have w6 : FW m0 st1.data 480 8 := tmpl_word H hrs hl' (o := 480) (v := .lit 8) (by decide +kernel)
    have I1 := hI [(64, (reg m0 .rdx).toNat), (32, (reg m0 .rsi).toNat), (328, (g.leaves 0).values.length), (120, g.D), (1208, (g.leaves 0).ones.length), (480, 8)] fun p hp' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr w1
      · exact .inr w2
      · exact .inr w3
      · exact .inr w4
      · exact .inr w5
      · exact .inr w6
  · have h0 : (g.leaves 0).ones.length = 0 := of_decide_eq_true (zero_len hN (show _ = true from hl.2.1.1)).symm
    exact from111 E (Inv.none (t := 0) I1 h0) hl.2.2 (tmpl_reg hl' (show w10.S3.reg .rax = some (.var 26) by decide +kernel)) (tmpl_reg hl' (show w10.S3.reg .r15 = some (.lit 8) by decide +kernel))
      (tmpl_reg hl' (show w10.S3.reg .r12 = some (.var 21) by decide +kernel)) ((tmpl_reg hl' (show w10.S3.reg .r13 = some (.ptr 1 0) by decide +kernel)).trans (BitVec.add_zero _)) hr1
  · have h0 : (g.leaves 0).ones.length ≠ 0 := of_decide_eq_false (zero_len hN (show _ = false from hl.2.1.1)).symm
    refine Inv.copied (t := 0) k0 H E.placed E.mal E.room E.args I1 hl.2.2.1 hl.2.2.2 h0 ((tmpl_reg hl' (show w10.S4.reg .rdi = some (.bin .shl .W64 (.var 26) (.lit 4)) by decide +kernel)).trans (shl4_ofNat _))
      (tmpl_reg hl' (show w10.S4.reg .r14 = some (.var 27) by decide +kernel)) (tmpl_reg hl' (show w10.S4.reg .r15 = some (.var 26) by decide +kernel)) (fun o ho ↦ by cases ho) ⟨48, by simp, rfl⟩ hr1
      (fun _ ↦ .inr) fun st2 σ2 buf hpc2 g13 g12 g9 hI2 hr2 ↦ ?_
    have g13 := g13.trans ((tmpl_reg hl' (show w10.S4.reg .r13 = some (.ptr 1 0) by decide +kernel)).trans (BitVec.add_zero _))
    have g12 : reg st2.data .r12 = reg m0 .rdi := g12.trans (tmpl_reg hl' (show w10.S4.reg .r12 = some (.var 21) by decide +kernel))
    have I2 := hI2 [(64, (reg m0 .rdx).toNat), (32, (reg m0 .rsi).toNat), (328, (g.leaves 0).values.length), (120, g.D), (1208, (g.leaves 0).ones.length), (480, 8)] fun p hp' ↦ .inl ⟨hp', by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩
    refine I2.walk H E.placed (vs := [buf, reg m0 .rdi, BitVec.ofNat 64 (g.leaves 0).ones.length]) w108 hpc2 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, trivial⟩ hr2
      ⟨⟨8, [], depth m0, by decide +kernel, by omega, fun st3 hl3 hr3 hI3 ↦ ?_⟩, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact g9 rfl
      · exact g12
      · exact g13.trans (BitVec.add_zero _).symm
    · rw [List.mem_singleton.mp hw]
      exact frame_in H rfl (ByteWord.ofNat (I2.words (1208, (g.leaves 0).ones.length) (by simp)))
    · have hl3' : Leaf.Holds (at108.envAt k (gB m0 [buf, reg m0 .rdi, BitVec.ofNat 64 (g.leaves 0).ones.length]) st2.data) k _ st3 := hl3
      refine from111 E (B := Function.update B 0 buf) (hI3 _ fun p hp' ↦ .inl ⟨hp', ?_⟩) hl3.2.2 (tmpl_reg hl3' (show w108.S0.reg .rax = some (.var 23) by decide +kernel))
        (tmpl_reg hl3' (show w108.S0.reg .r15 = some (.var 21) by decide +kernel)) (tmpl_reg hl3' (show w108.S0.reg .r12 = some (.var 22) by decide +kernel))
        ((tmpl_reg hl3' (show w108.S0.reg .r13 = some (.ptr 1 0) by decide +kernel)).trans (BitVec.add_zero _)) hr3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The trees are less deep than `60`, since their leaves are in memory. -/
theorem depth_lt (H : Home') (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) : g.D < 60 := by
  obtain ⟨⟨⟨⟨c, v1, -, -, v2, -⟩, -⟩, v3⟩, -⟩ := (hC.pre.2.2.2.2.2.1 0).1
  have hD := hC.pre.2.2.2.2.2.2.2.1
  have hc := UsizeAt.unique v1 v3
  have h1 : (g.leaves 0).values.length - 1 < 2 ^ 59 := by
    by_cases h0 : (g.bufs 0).values.2 = 0
    · omega
    · have hb : ((g.bufs 0).values.1, 24 * (g.bufs 0).values.2) ∈ taken g := List.mem_append_left _ (List.mem_flatMap.mpr ⟨0, List.mem_finRange 0, List.mem_filter.mpr ⟨.head _, by
        simp only [decide_eq_true_eq]
        omega⟩⟩)
      have := (H.rt.2.2.1.2.2 _ (H.live _ hb)).2.2.2.1
      simp only at this
      omega
  rw [hD]
  unfold LeanVM.log2Ceil LeanVM.bitLength
  split
  · decide
  · rename_i h0
    have := (Nat.log2_lt (k := 59) h0).mpr (by omega)
    omega

end

/-- **The start of `prove_products_with`**: the copies of the three lists of runs, up to the loop that builds the trees' levels, or a refused `malloc`. It is the part `Parts.entry`. -/
public theorem entry [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat}
    (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hp : Placed productsCode k) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hmal : MallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) :
    Part k 0 (fun m ↦ m = m0) (At k 310 (Build rt S σ T pool wp tb cell sc g m0 0)) := by
  rintro _ rfl
  have H := home_of hC (by omega)
  refine start (B := fun _ ↦ 0) H hC hp fun st1 hpc hI h1 h2 h3 hr ↦ ?_
  exact from10 ⟨H, hC, hp, htls, hplt, hmal, hSr, depth_lt H hC⟩ hI hpc h1 h2 h3 hr

#guard_axioms entry

end ProverAsm.Bus.X64.Products.Begin
