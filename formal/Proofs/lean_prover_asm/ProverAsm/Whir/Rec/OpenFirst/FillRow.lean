module

public import ProverAsm.Whir.Rec.OpenFirst.Fill
import all ProverAsm.Whir.Rec.OpenFirst.FillWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: the scalars of the rows (x86-64)

`rows_all`: the loop of block `_519`, from directive 3370 to block `_546` (3513), writes 64 scalars for each query. One turn, `row`, goes through these cuts:

- `to_leaf` (3392): the leaf of the query, by the binary search of `Fill.lean`. `to_lanes` (3440 or 3450): its row, in bounds.
- `lanes_one`, `lanes_four`, `lanes_loop` (3477): the lanes of the row from the last one on, first one by one until their number is a multiple of four, then four by four.
- `zeros_one`, `zeros_mid`, `zeros_loop` (3365): zeros up to 64 scalars, first one where their number is odd, then two by two.

`row_next` goes to the next query. The buffer has room for all scalars, so `do_reserve_and_handle` is never called, and no bounds check of the loop fails.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

@[expose] public section

/-- XMM0 is zero. -/
def ZV (m : MachineData) : Prop := ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 .mm0) j = 0

end

section
variable {n w t i j : Nat} {G idx : Nat → Nat}

theorem and_same (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by simp [BinOp.apply, ext_W64, low_W64]

theorem cond_zero [Kraken.Labels] {env : Env} {x : NativeRustcX64.Sym} (h : (SBool.cmp .eq .W64 x (.lit 0)).eval env = true) : x.eval env = 0 := by
  simpa [SBool.eval, CmpOp.apply, NativeRustcX64.Sym.eval, low, Width.bits] using h

theorem fill_lane (hi : i < n) (hn : n ≤ 64) : fillVal n w G idx (3 * (64 * t + i)) = G (w * idx t + (w - 1 - i)) := by
  unfold fillVal laneVal
  rw [ite_eq_left (by omega), show 3 * (64 * t + i) / 3 = 64 * t + i by omega, show (64 * t + i) % 64 = i by omega, show (64 * t + i) / 64 = t by omega, ite_eq_left hi]

theorem fill_up (hj : j % 3 ≠ 0) : fillVal n w G idx j = 0 := ite_eq_right hj

theorem fill_zero (hi : n ≤ i) (h64 : i < 64) (hj : j < 3) : fillVal n w G idx (3 * (64 * t + i) + j) = 0 := by
  by_cases h0 : j = 0
  · subst h0
    unfold fillVal laneVal
    rw [ite_eq_left (by omega), show (3 * (64 * t + i) + 0) / 3 = 64 * t + i by omega, show (64 * t + i) % 64 = i by omega, ite_eq_right (by omega)]
  · exact fill_up (by omega)

theorem zv_of [Kraken.Labels] {env : Env} {m : MachineData} {ls : List NativeRustcX64.Sym} (h : VecOk env ls (m.zmms.get512 .mm0)) (hl : ls = [.lit 0] ∨ ls = [.lit 0, .lit 0]) : ZV m := fun j hj ↦ by
  rw [h j hj]
  rcases hl with rfl | rfl
  · rcases j with _ | j <;> rfl
  · rcases j with _ | _ | j <;> rfl

/-- A word of a template that is zero. -/
theorem lit_zero [Kraken.Labels] {env : Env} : (NativeRustcX64.Sym.eval env (.lit 0)).toNat = 0 := rfl

theorem neg_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (0 - BitVec.ofNat 64 x = 0 - BitVec.ofNat 64 y) ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : BitVec.ofNat 64 x = BitVec.ofNat 64 y := by bv_omega
  have := congrArg BitVec.toNat h1
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- Two counters below zero. -/
theorem neg_eq [Kraken.Labels] {env : Env} {a b : NativeRustcX64.Sym} {x y : Nat} (ha : a.eval env = 0 - BitVec.ofNat 64 x) (hb : b.eval env = 0 - BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval env = decide (x = y) := by
  show CmpOp.apply .eq .W64 (a.eval env) (b.eval env) = _
  rw [ha, hb]
  simp only [CmpOp.apply, low_W64]
  exact (decide_eq_decide.mpr (neg_inj hx hy)).symm ▸ (beq_eq_decide _ _)

/-- Two places of a block. -/
theorem pv_eq [Kraken.Labels] {env : Env} {a b : NativeRustcX64.Sym} {p : BitVec 64} {x y : Nat} (ha : a.eval env = p + BitVec.ofNat 64 x) (hb : b.eval env = p + BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval env = decide (x = y) := by
  have h : (p + BitVec.ofNat 64 x = p + BitVec.ofNat 64 y) ↔ x = y := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have h1 : BitVec.ofNat 64 x = BitVec.ofNat 64 y := by bv_omega
    have := congrArg BitVec.toNat h1
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  show CmpOp.apply .eq .W64 (a.eval env) (b.eval env) = _
  rw [ha, hb]
  simp only [CmpOp.apply, low_W64]
  exact (decide_eq_decide.mpr h).symm ▸ (beq_eq_decide _ _)

theorem bv_dec (y z : BitVec 64) : 0 - y - z = 0 - (y + z) := by bv_omega
theorem bv_dec2 (y : BitVec 64) : 18446744073709551614#64 + (0 - y) = 0 - (y + 2#64) := by bv_omega
theorem bv_neg (x y : BitVec 64) : x - (0 - y) = x + y := by bv_omega

/-- A counter below zero, one less. -/
theorem neg_dec [Kraken.Labels] {env : Env} {a : NativeRustcX64.Sym} {x : Nat} (ha : a.eval env = 0 - BitVec.ofNat 64 x) : (NativeRustcX64.Sym.bin .sub .W64 a (.lit 1)).eval env = 0 - BitVec.ofNat 64 (x + 1) := by
  show BinOp.apply .sub .W64 (a.eval env) (BitVec.ofNat 64 1) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, BitVec.ofNat_add]
  exact bv_dec _ _

/-- And two less. -/
theorem neg_dec2 [Kraken.Labels] {env : Env} {a : NativeRustcX64.Sym} {x : Nat} (ha : a.eval env = 0 - BitVec.ofNat 64 x) :
    (NativeRustcX64.Sym.bin .add .W64 (.lit 18446744073709551614) a).eval env = 0 - BitVec.ofNat 64 (x + 2) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (a.eval env) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, BitVec.ofNat_add]
  exact bv_dec2 _

/-- A number less a counter below zero. -/
theorem nv_sub_neg [Kraken.Labels] {env : Env} {a b : NativeRustcX64.Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hb : b.eval env = 0 - BitVec.ofNat 64 y) :
    (NativeRustcX64.Sym.bin .sub .W64 a b).eval env = BitVec.ofNat 64 (x + y) := by
  show BinOp.apply .sub .W64 (a.eval env) (b.eval env) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, hb, BitVec.ofNat_add]
  exact bv_neg _ _

theorem ZV.vec [Kraken.Labels] {env : Env} {m : MachineData} (h : ZV m) : VecOk env [.lit 0] (m.zmms.get512 .mm0) := fun j hj ↦ by
  rw [h j hj]
  rcases j with _ | j <;> rfl

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {qp gp rp vp : BitVec 64} {qc gc rc : Nat} {Q X G idx : Nat → Nat}
  {l n w N t p r : Nat} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
  (C : FillCx m0 mA own R qp gp rp vp qc gc rc Q X G idx l n w N)
include H hAr hS hp C

local notation "At'" => FillAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R mA qp gp vp (fillVal n w G idx) l n w N
local notation "Go" => Eventually (step1 Host.exe)

/-- **From a query to its leaf's index.** -/
theorem to_leaf (hN : t < N) (hpc : st.pc = Host.addrOf (k + 3370)) (h : At' t p r st.data) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 3392) → At' t p r st'.data → reg st'.data .rcx = BitVec.ofNat 64 (Q t) → reg st'.data .rbx = BitVec.ofNat 64 (idx t) → Reaches s0 st' → Go Z st') : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  obtain ⟨i1, i2⟩ := C.mem t hN
  obtain ⟨hE, hw, hlt⟩ := C.num H hAr hS hp h.mid C.bQ C.hQ hN
  let es : List (BitVec 64 × Nat) := [(qp + BitVec.ofNat 64 (8 * t), 8)]
  let rs : List (BitVec 64) := [BitVec.ofNat 64 l, gp, BitVec.ofNat 64 r, vp, BitVec.ofNat 64 (8 * (w - n))]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (Q t)]
  have hA : WideAt m0 recFrame es t70 (mg m0 mA es rs ws) := rfl
  let E := t70.envAt k (mg m0 mA es rs ws) st.data
  have b1 : E.base 1 = qp + BitVec.ofNat 64 (8 * t) := wide_base' (i := 0) hA rfl
  have e13 : (NativeRustcX64.Sym.ptr 1 0).eval E = qp + BitVec.ofNat 64 (8 * t) := by
    show E.base 1 + 0#64 = _
    rw [b1, BitVec.add_zero]
  have v18 : (NativeRustcX64.Sym.var 18).eval E = BitVec.ofNat 64 l := rfl
  have c1 := nv_eq v18 (b := .lit 1) (y := 1) rfl (by omega) (by decide)
  have next : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds E k st' → (lf.S.reg .r12 = some (.var 18) ∧ lf.S.reg .r15 = some (.var 19) ∧ lf.S.reg .rax = some (.var 21) ∧ lf.S.reg .rbp = some (.var 22)) →
      lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → lf.S.reg .r13 = some (.ptr 1 0) → lf.S.reg .r14 = some (.var 20) → writesWithin lf.S [] = true → At' t p r st'.data := fun {lf st'} hl h1 h2 h3 h4 h5 ↦ by
    obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := []) H hAr h.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl h2 (by omega) h5 rfl trivial
    exact at_mk hm hl h1 ((leaf_reg hl h3).trans e13) (leaf_reg hl h4) (h.stay H hAr hS hp C fun q hq ↦ hsame q hq fun x hx ↦ absurd hx List.not_mem_nil) h.le
  refine mid_walk H h.mid hS hp w70 hA hE hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.r12, h.r15, h.rax, h.rbp, h.r13.trans e13.symm, h.r14, trivial⟩
    ⟨⟨rfl, ?_⟩, trivial⟩ trivial trivial ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · rw [show E.base 1 = _ from b1, show (NativeRustcX64.Sym.eval E (.var 40)).toNat = Q t from toNat64 hlt]
    exact hw
  · have hl1 : l = 1 := isT c1 hl.2.1.1
    exact cont st' hl.2.2 (next hl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) (leaf_reg hl (v := .var 40) rfl) ((leaf_reg hl (v := .lit 0) rfl).trans (by show BitVec.ofNat 64 0 = _; congr 1; omega)) hr'
  · exfalso
    have h0 := (and_same (BitVec.ofNat 64 l)).symm.trans (cond_zero hl.2.1.1)
    have := congrArg BitVec.toNat h0
    rw [toNat64 (by omega)] at this
    exact absurd (show l = 0 from this) (by omega)
  · have hl1 : ¬ l = 1 := isF c1 hl.2.1.2.1
    exact search H hAr hS hp C hN l 0 (by omega) (Nat.zero_le _) (by omega) (by omega) st' hl.2.2 (next hl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) (leaf_reg hl (v := .var 40) rfl) (leaf_reg hl (v := .lit 0) rfl)
      (leaf_reg hl (v := .var 18) rfl) hr' cont

/-- `i` lanes of query `t`'s row are written: RDX after the next lane, RCX the row. -/
structure LaneAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own R : List (BitVec 64 × Nat)) (mA : MachineData) (qp gp rp vp : BitVec 64) (G idx : Nat → Nat) (l n w N t i r : Nat) (m : MachineData) : Prop where
  at' : FillAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R mA qp gp vp (fillVal n w G idx) l n w N t (64 * t + i) r m
  rdx : reg m .rdx = rp + BitVec.ofNat 64 (8 * (w * idx t + (w - i)))
  zero : ZeroE m0 m

local notation "Lane'" => LaneAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R mA qp gp rp vp G idx l n w N

omit H hAr hS hp in
theorem FillCx.row (hN : t < N) : w * idx t + w ≤ w * l := by
  have := Nat.mul_le_mul_left w (C.mem t hN).1
  rw [Nat.mul_succ] at this
  exact this

omit H hAr hS hp in
theorem FillCx.row_lt (hN : t < N) : w * idx t + w ≤ 2 ^ 34 := by
  have h1 := C.row hN
  have h2 := Nat.mul_le_mul C.sizes.2.2.1 C.sizes.2.2.2.2.2.2
  omega

omit H hAr hS hp in
theorem FillCx.all_lt : w * l ≤ 2 ^ 34 := by
  have h2 := Nat.mul_le_mul C.sizes.2.2.1 C.sizes.2.2.2.2.2.2
  omega

omit H hAr hS hp C in
/-- The zero scalar of the frame, as a template's words. -/
theorem zero_words {A : Cut2} {es : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {m d : MachineData} (hA : WideAt m0 recFrame es A g) (h : ZeroE m0 m) :
    (∀ o, o = 3136 ∨ o = 3144 ∨ o = 3152 → (fw o (.lit 0)).n = 8 ∧ WordAt m.dmem ((A.envAt k g d).base (fw o (.lit 0)).r + BitVec.ofNat 64 (fw o (.lit 0)).off) 8
      (NativeRustcX64.Sym.eval (A.envAt k g d) (fw o (.lit 0)).v).toNat) := fun o ho ↦ by
  refine ⟨rfl, ?_⟩
  rw [show (A.envAt k g d).base (fw o (.lit 0)).r = _ from wide_base hA, show (fw o (.lit 0)).off = o + 8 from rfl, base_slot]
  rcases ho with rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2]

/-- **Before the lanes**: the row of the leaf is found, and the frame has a zero scalar. -/
theorem to_lanes (hN : t < N) (hpc : st.pc = Host.addrOf (k + 3392)) (h : At' t (64 * t) (64 * t) st.data) (hcx : reg st.data .rcx = BitVec.ofNat 64 (Q t)) (hbx : reg st.data .rbx = BitVec.ofNat 64 (idx t))
    (hr : Reaches s0 st)
    (one : n % 4 ≠ 0 → ∀ st', st'.pc = Host.addrOf (k + 3440) → Lane' t 0 (64 * t) st'.data → reg st'.data .rcx = rp + BitVec.ofNat 64 (8 * (w * idx t)) →
      reg st'.data .rsi = vp + BitVec.ofNat 64 (24 * (64 * t + 0) + 8) → reg st'.data .rdi = 0 - BitVec.ofNat 64 0 → reg st'.data .r9 = 0 - BitVec.ofNat 64 (n % 4) → ZV st'.data → Reaches s0 st' → Go Z st')
    (four : n % 4 = 0 → ∀ st', st'.pc = Host.addrOf (k + 3450) → Lane' t 0 (64 * t) st'.data → reg st'.data .rcx = rp + BitVec.ofNat 64 (8 * (w * idx t)) → Reaches s0 st' → Go Z st') : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  obtain ⟨i1, i2⟩ := C.mem t hN
  have r1 := C.row hN
  have r2 := C.row_lt hN
  have r3 := C.all_lt
  obtain ⟨hE, hw, hlt⟩ := C.num H hAr hS hp h.mid C.bX C.hX i1
  rw [i2] at hw hlt
  let es : List (BitVec 64 × Nat) := [(gp + BitVec.ofNat 64 (8 * idx t), 8)]
  let rs : List (BitVec 64) := [BitVec.ofNat 64 l, gp, BitVec.ofNat 64 (64 * t), vp, BitVec.ofNat 64 (8 * (w - n)), qp + BitVec.ofNat 64 (8 * t), BitVec.ofNat 64 (Q t), BitVec.ofNat 64 (idx t)]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (Q t)]
  have hA : WideAt m0 recFrame es t92 (mg m0 mA es rs ws) := rfl
  let E := t92.envAt k (mg m0 mA es rs ws) st.data
  have b1 : E.base 1 = gp + BitVec.ofNat 64 (8 * idx t) := wide_base' (i := 0) hA rfl
  have v25 : (NativeRustcX64.Sym.var 25).eval E = BitVec.ofNat 64 (idx t) := rfl
  have v20 : (NativeRustcX64.Sym.var 20).eval E = BitVec.ofNat 64 (64 * t) := rfl
  have g : ∀ {o v : Nat}, fv m0 mA o = v → (NativeRustcX64.Sym.var (1000 + o)).eval E = BitVec.ofNat 64 v := fun {o v} hv ↦ by
    show mg m0 mA es rs ws (1000 + o) = _
    unfold mg
    rw [ite_eq_left (Nat.le_add_right 1000 o), Nat.add_sub_cancel_left, hv]
  have g16 := g C.f16; have g560 := g C.f560; have g136 := g C.f136; have g736 := g C.f736; have g96 := g C.f96; have g672 := g C.f672
  have g224 : (NativeRustcX64.Sym.var (1000 + 224)).eval E = rp := by
    have := g (o := 224) rfl
    rw [this, C.f224]
  have g2632 : (NativeRustcX64.Sym.var (1000 + 2632)).eval E = 0 - BitVec.ofNat 64 (n % 4) := by
    have := g (o := 2632) rfl
    rw [this, C.f2632]
  have q1 := nv_eq (a := .var 40) (b := .var 24) (E := E) (x := Q t) (y := Q t) rfl rfl hlt hlt
  have eM := nv_mulv v25 g16
  rw [Nat.mul_comm (idx t) w] at eM
  have q2 := nv_lt g560 eM (by omega) (by omega)
  have eS := nv_sub g560 eM (by omega)
  have q3 := nv_lt g16 eS (by omega) (by omega)
  have q3' := nv_eq g16 eS (by omega) (by omega)
  have eC := nv_sub g136 v20 (by omega)
  have q4 := nv_lt g736 eC (by omega) (by omega)
  have q4' := nv_eq g736 eC (by omega) (by omega)
  have q5 := nv_eq (a := .var 22) (E := E) (x := 8 * (w - n)) rfl g96 (by omega) (by omega)
  have q6 := nv_eq g672 (b := .lit 0) (y := 0) rfl (by omega) (by omega)
  have eR := pv_add (i := 0) (a := .var (1000 + 224)) (E := E) (g224.trans (p0 rp)) (nv_mul eM 8) (n := 8 * (w * idx t)) (by omega)
  have eD := pv_add eR g96 (n := 8 * (w * idx t + (w - 0))) (by omega)
  have eT := nv_add v20 (nv_mul v20 2)
  have eO := pv_add' (a := .lit 8) (i := 8) (E := E) rfl (pv_add (i := 0) (a := .var 21) (E := E) (p0 vp) (nv_mul eT 8) rfl) (n := 24 * (64 * t + 0) + 8) (by omega)
  have al : ∀ p' ∈ t92.aliases, p'.1.eval E = E.base p'.2.1 + BitVec.ofInt 64 p'.2.2 := fun p' hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    refine (pv_add (i := 0) (a := .var 19) (E := E) (p0 gp) (nv_mul v25 8) (n := 8 * idx t) (by omega)).trans ?_
    show _ = E.base 1 + 0#64
    rw [b1, BitVec.add_zero]
  have next : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds E k st' → (lf.S.reg .r12 = some (.var 18) ∧ lf.S.reg .r15 = some (.var 19) ∧ lf.S.reg .rax = some (.var 21) ∧ lf.S.reg .rbp = some (.var 22)) →
      lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → lf.S.reg .r13 = some (.var 23) → lf.S.reg .r14 = some (.var 20) → lf.S.reg .rdx = w92.S4.reg .rdx → writesWithin lf.S [(0, 3144, 3168)] = true →
      hasWord t92 lf.S 0 (3136 + 8) (.lit 0) = true ∧ hasWord t92 lf.S 0 (3144 + 8) (.lit 0) = true ∧ hasWord t92 lf.S 0 (3152 + 8) (.lit 0) = true → Lane' t 0 (64 * t) st'.data := fun {lf st'} hl h1 h2 h3 h4 hd h5 h6 ↦ by
    obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := [(0, 3144, 3168)]) H hAr h.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl h2 (by omega) h5 rfl ⟨.inl ⟨rfl, by decide⟩, trivial⟩
    exact ⟨at_mk hm hl h1 (leaf_reg hl h3) (leaf_reg hl h4) (h.stay H hAr hS hp C fun q hq ↦ hsame q hq fun x hx j r' e ↦ by
      obtain rfl := List.mem_singleton.mp hx
      cases e) h.le, (leaf_reg hl (hd.trans rfl)).trans eD, ⟨wide_fr hA hl h6.1, wide_fr hA hl h6.2.1, wide_fr hA hl h6.2.2⟩⟩
  have f1 : (SBool.cmp .eq .W64 (.var 40) (.var 24)).not.eval E = false := (nv_not q1).trans (by simp)
  have f3 : ((SBool.cmp .ult .W64 (.var 1016) (.bin .sub .W64 (.var 1560) (.bin .mul .W64 (.var 25) (.var 1016)))).not.and (SBool.cmp .eq .W64 (.var 1016) (.bin .sub .W64 (.var 1560) (.bin .mul .W64 (.var 25) (.var 1016)))).not).eval E = false :=
    (congrArg₂ and (nv_not q3) (nv_not q3')).trans (by simp; omega)
  have f4 : ((SBool.cmp .ult .W64 (.var 1736) (.bin .sub .W64 (.var 1136) (.var 20))).not.and (SBool.cmp .eq .W64 (.var 1736) (.bin .sub .W64 (.var 1136) (.var 20))).not).eval E = false :=
    (congrArg₂ and (nv_not q4) (nv_not q4')).trans (by simp; omega)
  refine mid_walk H h.mid hS hp w92 hA hE hpc (us := [16, 560, 136, 736, 96, 224, 672, 2632]) (os := [3136]) rfl rfl (by decide) rfl (by decide) rfl
    ⟨h.r12, h.r15, h.rax, h.rbp, h.r13, h.r14, hcx, hbx, trivial⟩ ⟨⟨rfl, ?_⟩, trivial⟩ (allOf_of_forall al) trivial ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hr
    ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · rw [show E.base 1 = _ from b1, show (NativeRustcX64.Sym.eval E (.var 40)).toNat = Q t from toNat64 hlt]
    exact hw
  · exact absurd (f1.symm.trans hl.2.1.1) (by decide)
  · exact absurd (isT q2 hl.2.1.1) (by omega)
  · exact absurd (f3.symm.trans hl.2.1.1) (by decide)
  · exact absurd (f4.symm.trans hl.2.1.1) (by decide)
  · exact four (isT q6 hl.2.1.1) st' hl.2.2 (next hl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩) ((leaf_reg hl rfl).trans eR) hr'
  · exact one (isF q6 hl.2.1.1) st' hl.2.2 (next hl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩) ((leaf_reg hl rfl).trans eR) ((leaf_reg hl rfl).trans eO) ((leaf_reg hl (v := .lit 0) rfl).trans rfl)
      ((leaf_reg hl rfl).trans g2632) (zv_of (hl.1.vregs .mm0 _ rfl) (.inr rfl)) hr'
  · exact absurd (not_not.mp (isF (nv_not q5) hl.2.1.1)) (by omega)

/-- **The lanes one by one**, until their number is a multiple of four. -/
theorem lanes_one (hN : t < N) : ∀ (c i : Nat), i + c = n % 4 → 0 < c → ∀ st, st.pc = Host.addrOf (k + 3440) → Lane' t i (64 * t) st.data → reg st.data .rcx = rp + BitVec.ofNat 64 (8 * (w * idx t)) →
    reg st.data .rsi = vp + BitVec.ofNat 64 (24 * (64 * t + i) + 8) → reg st.data .rdi = 0 - BitVec.ofNat 64 i → reg st.data .r9 = 0 - BitVec.ofNat 64 (n % 4) → ZV st.data → Reaches s0 st →
    (∀ st', st'.pc = Host.addrOf (k + 3450) → Lane' t (n % 4) (64 * t + n % 4) st'.data → reg st'.data .rcx = rp + BitVec.ofNat 64 (8 * (w * idx t)) → Reaches s0 st' → Go Z st') → Go Z st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  have r1 := C.row hN
  have r2 := C.row_lt hN
  have r3 := C.all_lt
  intro c
  induction c with
  | zero => exact fun _ _ h0 ↦ absurd h0 (Nat.lt_irrefl 0)
  | succ c ih =>
  intro i hi _ st hpc h hcx hsi hdi h9 hz hr cont
  obtain ⟨hE, hw⟩ := C.pair H hAr hS hp h.at'.mid (p := 64 * t + i) (c := 1) (i := w * idx t + (w - 1 - i)) (c' := 1) (by omega) (by decide) (by omega) (by decide)
  obtain ⟨hw, hlt⟩ := hw 0 (by decide)
  rw [Nat.add_zero] at hw hlt
  let es : List (BitVec 64 × Nat) := [(rp + BitVec.ofNat 64 (8 * (w * idx t + (w - 1 - i))), 8), (vp + BitVec.ofNat 64 (24 * (64 * t + i)), 24)]
  let rs : List (BitVec 64) := [BitVec.ofNat 64 l, gp, BitVec.ofNat 64 (64 * t), vp, BitVec.ofNat 64 (8 * (w - n)), qp + BitVec.ofNat 64 (8 * t), rp + BitVec.ofNat 64 (8 * (w * idx t)), 0 - BitVec.ofNat 64 i, 0 - BitVec.ofNat 64 (n % 4)]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (G (w * idx t + (w - 1 - i)))]
  have hA : WideAt m0 recFrame es t40 (mg m0 mA es rs ws) := rfl
  let E := t40.envAt k (mg m0 mA es rs ws) st.data
  have b1 : E.base 1 = rp + BitVec.ofNat 64 (8 * (w * idx t + (w - 1 - i))) := wide_base' (i := 0) hA rfl
  have b2 : E.base 2 = vp + BitVec.ofNat 64 (24 * (64 * t + i)) := wide_base' (i := 1) hA rfl
  have v40 : (NativeRustcX64.Sym.eval E (.var 40)).toNat = G (w * idx t + (w - 1 - i)) := toNat64 hlt
  have ed : (NativeRustcX64.Sym.bin .sub .W64 (.var 25) (.lit 1)).eval E = 0 - BitVec.ofNat 64 (i + 1) := neg_dec (a := .var 25) (env := E) rfl
  have q1 := neg_eq (a := .var 26) (env := E) (x := n % 4) rfl ed (by omega) (by omega)
  have next : ∀ {lf : Leaf} {st' : MachineState} {r' : Nat}, lf.Holds E k st' → (lf.S.reg .r12 = some (.var 18) ∧ lf.S.reg .r15 = some (.var 19) ∧ lf.S.reg .rax = some (.var 21) ∧ lf.S.reg .rbp = some (.var 22)) →
      lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → lf.S.reg .r13 = some (.var 23) → reg st'.data .r14 = BitVec.ofNat 64 r' → lf.S.reg .rdx = some (.ptr 1 0) → writesWithin lf.S [(2, 0, 24)] = true →
      hasWord t40 lf.S 2 (8 * 0) (.var 40) = true ∧ hasWord t40 lf.S 2 (8 * 1) (.lit 0) = true ∧ hasWord t40 lf.S 2 (8 * 2) (.lit 0) = true →
      hasWord t40 lf.S 0 (3136 + 8) (.lit 0) = true ∧ hasWord t40 lf.S 0 (3144 + 8) (.lit 0) = true ∧ hasWord t40 lf.S 0 (3152 + 8) (.lit 0) = true → Lane' t (i + 1) r' st'.data := fun {lf st' r'} hl h1 h2 h3 h4 hd h5 h6 h7 ↦ by
    obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := [(2, 0, 24)]) H hAr h.at'.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl h2 (by omega) h5 rfl
      ⟨.inr ⟨1, _, rfl, rfl, Nat.le_refl _, _, C.bV.1, C.bV.2, (part_ok h.at'.mid.kept C.bV.1 (by show 24 * (64 * t + i) + 24 ≤ 24 * (64 * N); omega) (Nat.succ_pos 23)).2.2.2.2⟩, trivial⟩
    refine ⟨at_mk hm hl h1 (leaf_reg hl h3) h4 (h.at'.grow H hAr hS hp C (c := 1) (i := 1) (by omega) (by decide) rfl hsame fun j hj ↦ ?_) (by omega), ?_, ?_⟩
    · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · have := wide_word (i := 1) hA hl h6.1 rfl
        rw [v40] at this
        rw [Nat.add_zero, fill_lane (by omega) (by omega)]
        exact this
      · rw [fill_up (by omega)]
        have := wide_word (i := 1) hA hl h6.2.1 rfl
        rw [lit_zero] at this
        exact this
      · rw [fill_up (by omega)]
        have := wide_word (i := 1) hA hl h6.2.2 rfl
        rw [lit_zero] at this
        exact this
    · refine (leaf_reg hl hd).trans ?_
      show E.base 1 + 0#64 = _
      rw [b1, BitVec.add_zero, show w - 1 - i = w - (i + 1) by omega]
    · exact ⟨wide_fr hA hl h7.1, wide_fr hA hl h7.2.1, wide_fr hA hl h7.2.2⟩
  have hz0 := zero_words (k := k) (d := st.data) hA h.zero
  refine mid_walk H h.at'.mid hS hp w40 hA hE hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨h.at'.r12, h.at'.r15, h.at'.rax, h.at'.rbp, h.at'.r13, h.at'.r14, hcx, ?_, ?_, hdi, h9, trivial⟩ ⟨hz0 _ (.inl rfl), hz0 _ (.inr (.inl rfl)), hz0 _ (.inr (.inr rfl)), ⟨rfl, ?_⟩, trivial⟩ trivial ⟨hz.vec, trivial⟩
    ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · refine h.rdx.trans ?_
    show _ = E.base 1 + BitVec.ofInt 64 ((8 : Nat) : Int)
    exact p_down (j := 8 * (w * idx t + (w - 1 - i))) rfl (by omega) b1
  · refine hsi.trans ?_
    show _ = E.base 2 + BitVec.ofInt 64 ((8 : Nat) : Int)
    exact p_down (j := 24 * (64 * t + i)) rfl rfl b2
  · rw [show E.base 1 = _ from b1, v40]
    exact hw
  · have hc := (nv_not q1).symm.trans hl.2.1.1
    have hc : n % 4 ≠ i + 1 := by simpa using hc
    refine ih (i + 1) (by omega) (by omega) st' hl.2.2 (next hl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (leaf_reg hl (v := .var 20) rfl) rfl rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩) (leaf_reg hl (v := .var 24) rfl) ?_
      ((leaf_reg hl rfl).trans ed) (leaf_reg hl (v := .var 26) rfl) (zv_of (hl.1.vregs .mm0 _ rfl) (.inl rfl)) hr' cont
    refine (leaf_reg hl (v := .ptr 2 32) rfl).trans ?_
    show E.base 2 + BitVec.ofNat 64 32 = _
    rw [b2, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · have hc := (nv_not q1).symm.trans hl.2.1.1
    have hc : n % 4 = i + 1 := by simpa using hc
    have h14 : reg st'.data .r14 = BitVec.ofNat 64 (64 * t + (i + 1)) := (leaf_reg hl rfl).trans (nv_sub_neg (a := .var 20) rfl ed)
    have := next hl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h14 rfl rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    rw [← hc] at this
    exact cont st' hl.2.2 this (leaf_reg hl (v := .var 24) rfl) hr'

/-- **After the lanes one by one**: the lanes four by four, or none is left. -/
theorem lanes_four (hN : t < N) (hpc : st.pc = Host.addrOf (k + 3450)) (h : Lane' t (n % 4) (64 * t + n % 4) st.data) (hcx : reg st.data .rcx = rp + BitVec.ofNat 64 (8 * (w * idx t))) (hr : Reaches s0 st)
    (none : n % 4 = n → ∀ st', st'.pc = Host.addrOf (k + 3477) → Lane' t n (64 * t + n) st'.data → Reaches s0 st' → Go Z st')
    (four : n % 4 + 4 ≤ n → ∀ st', st'.pc = Host.addrOf (k + 3459) → Lane' t (n % 4) (64 * t + n % 4) st'.data → reg st'.data .rcx = rp + BitVec.ofNat 64 (8 * (w * idx t + (w - n))) →
      reg st'.data .rsi = vp + BitVec.ofNat 64 (24 * (64 * t + n % 4) + 80) → ZV st'.data → Reaches s0 st' → Go Z st') : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  have r1 := C.row hN
  have r2 := C.row_lt hN
  let es : List (BitVec 64 × Nat) := []
  let rs : List (BitVec 64) := [BitVec.ofNat 64 l, gp, BitVec.ofNat 64 (64 * t + n % 4), vp, BitVec.ofNat 64 (8 * (w - n)), qp + BitVec.ofNat 64 (8 * t), rp + BitVec.ofNat 64 (8 * (w * idx t)),
    rp + BitVec.ofNat 64 (8 * (w * idx t + (w - n % 4)))]
  have hA : WideAt m0 recFrame es t50 (mg m0 mA es rs []) := rfl
  have hE : Extra S m0 st.data es := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  let E := t50.envAt k (mg m0 mA es rs []) st.data
  have g2640 : (NativeRustcX64.Sym.var 3640).eval E = BitVec.ofNat 64 (n - 1) := by
    show mg m0 mA es rs [] (1000 + 2640) = _
    unfold mg
    rw [ite_eq_left (Nat.le_add_right 1000 2640), Nat.add_sub_cancel_left, C.f2640]
  have q1 := nv_lt g2640 (b := .lit 3) (y := 3) rfl (by omega) (by decide)
  have eC := pv_add' (a := .var 22) (b := .var 24) (E := E) (p := rp) rfl rfl (n := 8 * (w * idx t + (w - n))) (by omega)
  have eS := pv_add' (a := .lit 80) (i := 80) (E := E) rfl (pv_add (i := 0) (a := .var 21) (E := E) (p0 vp) (nv_mul (nv_add (a := .var 20) (E := E) rfl (nv_mul (a := .var 20) (E := E) rfl 2)) 8) rfl)
    (n := 24 * (64 * t + n % 4) + 80) (by omega)
  have next : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds E k st' → (lf.S.reg .r12 = some (.var 18) ∧ lf.S.reg .r15 = some (.var 19) ∧ lf.S.reg .rax = some (.var 21) ∧ lf.S.reg .rbp = some (.var 22)) →
      lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → lf.S.reg .r13 = some (.var 23) → lf.S.reg .r14 = some (.var 20) → lf.S.reg .rdx = some (.var 25) → writesWithin lf.S [] = true →
      hasWord t50 lf.S 0 (3136 + 8) (.lit 0) = true ∧ hasWord t50 lf.S 0 (3144 + 8) (.lit 0) = true ∧ hasWord t50 lf.S 0 (3152 + 8) (.lit 0) = true → Lane' t (n % 4) (64 * t + n % 4) st'.data := fun {lf st'} hl h1 h2 h3 h4 hd h5 h7 ↦ by
    obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := []) H hAr h.at'.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl h2 (by omega) h5 rfl trivial
    exact ⟨at_mk hm hl h1 (leaf_reg hl h3) (leaf_reg hl h4) (h.at'.stay H hAr hS hp C fun q hq ↦ hsame q hq fun x hx ↦ absurd hx List.not_mem_nil) h.at'.le, leaf_reg hl hd,
      ⟨wide_fr hA hl h7.1, wide_fr hA hl h7.2.1, wide_fr hA hl h7.2.2⟩⟩
  have hz0 := zero_words (k := k) (d := st.data) hA h.zero
  refine mid_walk H h.at'.mid hS hp w50 hA hE hpc (us := [72, 2640]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨h.at'.r12, h.at'.r15, h.at'.rax, h.at'.rbp, h.at'.r13, h.at'.r14, hcx, h.rdx, trivial⟩ ⟨hz0 _ (.inl rfl), hz0 _ (.inr (.inl rfl)), hz0 _ (.inr (.inr rfl)), trivial⟩ trivial trivial
    ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · have hc := isT q1 hl.2.1.1
    have e : n % 4 = n := by omega
    have := next hl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩
    rw [e] at this
    exact none e st' hl.2.2 this hr'
  · have hc := isF q1 hl.2.1.1
    exact four (by omega) st' hl.2.2 (next hl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩) ((leaf_reg hl rfl).trans eC) ((leaf_reg hl rfl).trans eS) (zv_of (hl.1.vregs .mm0 _ rfl) (.inr rfl)) hr'

/-- **The lanes four by four**, until all are written. -/
theorem lanes_loop (hN : t < N) : ∀ (c i : Nat), i + 4 * c = n → 0 < c → ∀ st, st.pc = Host.addrOf (k + 3459) → Lane' t i (64 * t + i) st.data → reg st.data .rcx = rp + BitVec.ofNat 64 (8 * (w * idx t + (w - n))) →
    reg st.data .rsi = vp + BitVec.ofNat 64 (24 * (64 * t + i) + 80) → ZV st.data → Reaches s0 st →
    (∀ st', st'.pc = Host.addrOf (k + 3477) → Lane' t n (64 * t + n) st'.data → Reaches s0 st' → Go Z st') → Go Z st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  have r1 := C.row hN
  have r2 := C.row_lt hN
  intro c
  induction c with
  | zero => exact fun _ _ h0 ↦ absurd h0 (Nat.lt_irrefl 0)
  | succ c ih =>
  intro i hi _ st hpc h hcx hsi hz hr cont
  obtain ⟨hE, hw⟩ := C.pair H hAr hS hp h.at'.mid (p := 64 * t + i) (c := 4) (i := w * idx t + (w - 4 - i)) (c' := 4) (by omega) (by decide) (by omega) (by decide)
  let es : List (BitVec 64 × Nat) := [(rp + BitVec.ofNat 64 (8 * (w * idx t + (w - 4 - i))), 32), (vp + BitVec.ofNat 64 (24 * (64 * t + i)), 96)]
  let rs : List (BitVec 64) := [BitVec.ofNat 64 l, gp, BitVec.ofNat 64 (64 * t + i), vp, BitVec.ofNat 64 (8 * (w - n)), qp + BitVec.ofNat 64 (8 * t), rp + BitVec.ofNat 64 (8 * (w * idx t + (w - n)))]
  let gs : Nat → BitVec 64 := fun j ↦ BitVec.ofNat 64 (G (w * idx t + (w - 4 - i) + j))
  let ws : List (BitVec 64) := [gs 0, gs 1, gs 2, gs 3]
  have hA : WideAt m0 recFrame es t59 (mg m0 mA es rs ws) := rfl
  let E := t59.envAt k (mg m0 mA es rs ws) st.data
  have b1 : E.base 1 = rp + BitVec.ofNat 64 (8 * (w * idx t + (w - 4 - i))) := wide_base' (i := 0) hA rfl
  have b2 : E.base 2 = vp + BitVec.ofNat 64 (24 * (64 * t + i)) := wide_base' (i := 1) hA rfl
  have v : ∀ j < 4, (gs j).toNat = G (w * idx t + (w - 4 - i) + j) := fun j hj ↦ toNat64 (hw j hj).2
  have e1 : (NativeRustcX64.Sym.ptr 1 0).eval E = rp + BitVec.ofNat 64 (8 * (w * idx t + (w - 4 - i))) := by
    show E.base 1 + 0#64 = _
    rw [b1, BitVec.add_zero]
  have q1 := pv_eq e1 (b := .var 24) (y := 8 * (w * idx t + (w - n))) rfl (by omega) (by omega)
  have next : ∀ {cs : List (SBool × Bool)} {d : Nat} {st' : MachineState}, (⟨cs, w59.S0, .at d⟩ : Leaf).Holds E k st' → Lane' t (i + 4) (64 * t + (i + 4)) st'.data := fun {cs d st'} hl ↦ by
    obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := [(2, 0, 96)]) H hAr h.at'.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl rfl (by omega) rfl rfl
      ⟨.inr ⟨1, _, rfl, rfl, Nat.le_refl _, _, C.bV.1, C.bV.2, (part_ok h.at'.mid.kept C.bV.1 (by show 24 * (64 * t + i) + 96 ≤ 24 * (64 * N); omega) (Nat.succ_pos 95)).2.2.2.2⟩, trivial⟩
    have zw : ∀ {o : Nat}, hasWord t59 w59.S0 2 o (.lit 0) = true → WordAt st'.data.dmem (vp + BitVec.ofNat 64 (24 * (64 * t + i)) + BitVec.ofNat 64 o) 8 0 := fun hx ↦ by
      have := wide_word (i := 1) hA hl hx rfl
      rw [lit_zero] at this
      exact this
    have gw : ∀ {o j : Nat}, j < 4 → hasWord t59 w59.S0 2 o (.var (40 + j)) = true → (NativeRustcX64.Sym.eval E (.var (40 + j))) = gs j →
        WordAt st'.data.dmem (vp + BitVec.ofNat 64 (24 * (64 * t + i)) + BitVec.ofNat 64 o) 8 (G (w * idx t + (w - 4 - i) + j)) := fun {o j} hj hx he ↦ by
      have := wide_word (i := 1) hA hl hx rfl
      rw [he, v j hj] at this
      exact this
    refine ⟨at_mk hm hl ⟨rfl, rfl, rfl, rfl⟩ (leaf_reg hl (v := .var 23) rfl) ?_ (h.at'.grow H hAr hS hp C (c := 4) (i := 1) (by omega) (by decide) rfl hsame fun j hj ↦ ?_) (by omega), ?_, ?_⟩
    · refine (leaf_reg hl rfl).trans ((nv_add (a := .lit 4) (b := .var 20) (E := E) (x := 4) (y := 64 * t + i) rfl rfl).trans ?_)
      congr 1
      omega
    · have lane : ∀ s < 4, fillVal n w G idx (3 * (64 * t + i) + 3 * s) = G (w * idx t + (w - 4 - i) + (3 - s)) := fun s hs ↦ by
        rw [show 3 * (64 * t + i) + 3 * s = 3 * (64 * t + (i + s)) by omega, fill_lane (by omega) (by omega)]
        congr 1
        omega
      have up : ∀ s, s % 3 ≠ 0 → fillVal n w G idx (3 * (64 * t + i) + s) = 0 := fun s hs ↦ fill_up (by omega)
      have hj : j < 12 := hj
      interval_cases j
      · rw [lane 0 (by decide)]; exact gw (j := 3) (by decide) rfl rfl
      · rw [up 1 (by decide)]; exact zw rfl
      · rw [up 2 (by decide)]; exact zw rfl
      · rw [lane 1 (by decide)]; exact gw (j := 2) (by decide) rfl rfl
      · rw [up 4 (by decide)]; exact zw rfl
      · rw [up 5 (by decide)]; exact zw rfl
      · rw [lane 2 (by decide)]; exact gw (j := 1) (by decide) rfl rfl
      · rw [up 7 (by decide)]; exact zw rfl
      · rw [up 8 (by decide)]; exact zw rfl
      · rw [lane 3 (by decide)]; exact gw (j := 0) (by decide) rfl rfl
      · rw [up 10 (by decide)]; exact zw rfl
      · rw [up 11 (by decide)]; exact zw rfl
    · refine (leaf_reg hl (v := .ptr 1 0) rfl).trans (e1.trans ?_)
      rw [show w - 4 - i = w - (i + 4) by omega]
    · exact ⟨wide_fr hA hl (o := 3136) (v := .lit 0) rfl, wide_fr hA hl (o := 3144) (v := .lit 0) rfl, wide_fr hA hl (o := 3152) (v := .lit 0) rfl⟩
  have hz0 := zero_words (k := k) (d := st.data) hA h.zero
  have hg : ∀ j < 4, WordAt st.data.dmem (E.base 1 + BitVec.ofNat 64 (8 * j)) 8 (gs j).toNat := fun j hj ↦ by
    rw [b1, v j hj]
    exact (hw j hj).1
  refine mid_walk H h.at'.mid hS hp w59 hA hE hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨h.at'.r12, h.at'.r15, h.at'.rax, h.at'.rbp, h.at'.r13, h.at'.r14, hcx, ?_, ?_, trivial⟩ ⟨hz0 _ (.inl rfl), hz0 _ (.inr (.inl rfl)), hz0 _ (.inr (.inr rfl)), ⟨rfl, hg 0 (by decide)⟩, ⟨rfl, hg 1 (by decide)⟩,
      ⟨rfl, hg 2 (by decide)⟩, ⟨rfl, hg 3 (by decide)⟩, trivial⟩ trivial ⟨hz.vec, trivial⟩ ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · refine h.rdx.trans ?_
    show _ = E.base 1 + BitVec.ofNat 64 32
    rw [b1, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  · refine hsi.trans ?_
    show _ = E.base 2 + BitVec.ofNat 64 80
    rw [b2, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hc := (nv_not q1).symm.trans hl.2.1.1
    simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hc
    refine ih (i + 4) (by omega) (by omega) st' hl.2.2 (next hl) (leaf_reg hl (v := .var 24) rfl) ?_ (zv_of (hl.1.vregs .mm0 _ rfl) (.inl rfl)) hr' cont
    refine (leaf_reg hl (v := .ptr 2 176) rfl).trans ?_
    show E.base 2 + BitVec.ofNat 64 176 = _
    rw [b2, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · have hc := (nv_not q1).symm.trans hl.2.1.1
    simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hc
    have e : i + 4 = n := by omega
    have := next hl
    rw [e] at this
    exact cont st' hl.2.2 this hr'

/-- **The zeros after the lanes**: the first one, where their number is odd. `i` scalars of the row are written. -/
theorem zeros_one (hN : t < N) (hpc : st.pc = Host.addrOf (k + 3477)) (h : At' t (64 * t + n) (64 * t + n) st.data) (hz : ZeroE m0 st.data) (hr : Reaches s0 st)
    (none : n = 64 → ∀ st', st'.pc = Host.addrOf (k + 3365) → At' t (64 * (t + 1)) (64 * (t + 1)) st'.data → Reaches s0 st' → Go Z st')
    (more : ∀ i, n < 64 → i = n + n % 2 → ∀ st', st'.pc = Host.addrOf (k + 3490) → At' t (64 * t + i) (64 * t + i) st'.data → ZeroE m0 st'.data → reg st'.data .rcx = BitVec.ofNat 64 (64 - i) →
      Reaches s0 st' → Go Z st') : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  have g832 : ∀ {A : Cut2} {es : List (BitVec 64 × Nat)} {rs : List (BitVec 64)}, (NativeRustcX64.Sym.var 1832).eval (A.envAt k (mg m0 mA es rs []) st.data) = BitVec.ofNat 64 (64 - n) := fun {A es rs} ↦ by
    show mg m0 mA es rs [] (1000 + 832) = _
    unfold mg
    rw [ite_eq_left (Nat.le_add_right 1000 832), Nat.add_sub_cancel_left, C.f832]
  let rs : List (BitVec 64) := [BitVec.ofNat 64 l, gp, BitVec.ofNat 64 (64 * t + n), vp, BitVec.ofNat 64 (8 * (w - n)), qp + BitVec.ofNat 64 (8 * t)]
  by_cases hn : n = 64
  · -- No zero.
    have hA : WideAt m0 recFrame [] t77z (mg m0 mA [] rs []) := rfl
    have hE : Extra S m0 st.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
    have hz0 := zero_words (k := k) (d := st.data) hA hz
    have g : (NativeRustcX64.Sym.bin .and .W64 (.var 1832) (.var 1832)).eval (t77z.envAt k (mg m0 mA [] rs []) st.data) = 0 := by
      show BinOp.apply .and .W64 _ _ = _
      rw [and_same, g832, hn]
    refine mid_walk H h.mid hS hp w77z hA hE hpc (us := [832]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.r12, h.r15, h.rax, h.rbp, h.r13, h.r14, trivial⟩
      ⟨hz0 _ (.inl rfl), hz0 _ (.inr (.inl rfl)), hz0 _ (.inr (.inr rfl)), trivial⟩ trivial trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
    · obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := []) H hAr h.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl rfl (by omega) rfl rfl trivial
      have e : 64 * (t + 1) = 64 * t + n := by omega
      rw [e] at none
      exact none hn st' hl.2.2 (at_mk hm hl ⟨rfl, rfl, rfl, rfl⟩ (leaf_reg hl (v := .var 23) rfl) (leaf_reg hl (v := .var 20) rfl) (h.stay H hAr hS hp C fun q hq ↦ hsame q hq fun x hx ↦ absurd hx List.not_mem_nil) h.le) hr'
    · exfalso
      have hc := hl.2.1.1
      rw [show SBool.eval _ (.cmp .eq .W64 (.bin .and .W64 (.var 1832) (.var 1832)) (.lit 0)) = _ from rfl] at hc
      simp only [SBool.eval, CmpOp.apply, g] at hc
      exact absurd hc (by decide)
  · have hE := C.place H hAr hS hp h.mid (p := 64 * t + n) (c := 1) (by omega) (by decide)
    let es : List (BitVec 64 × Nat) := [(vp + BitVec.ofNat 64 (24 * (64 * t + n)), 24)]
    have hA : WideAt m0 recFrame es t77 (mg m0 mA es rs []) := rfl
    let E := t77.envAt k (mg m0 mA es rs []) st.data
    have hz0 := zero_words (k := k) (d := st.data) hA hz
    have b1 : E.base 1 = vp + BitVec.ofNat 64 (24 * (64 * t + n)) := wide_base' (i := 0) hA rfl
    have g832' : (NativeRustcX64.Sym.var 1832).eval E = BitVec.ofNat 64 (64 - n) := g832
    have g2624 : (NativeRustcX64.Sym.var 3624).eval E = BitVec.ofNat 64 (64 - n - 1) := by
      show mg m0 mA es rs [] (1000 + 2624) = _
      unfold mg
      rw [ite_eq_left (Nat.le_add_right 1000 2624), Nat.add_sub_cancel_left, C.f2624 (by omega)]
    have q1 := nv_odd g832'
    have al : ∀ p' ∈ t77.aliases, p'.1.eval E = E.base p'.2.1 + BitVec.ofInt 64 p'.2.2 := fun p' hp' ↦ by
      obtain rfl := List.mem_singleton.mp hp'
      refine (pv_add (i := 0) (a := .var 21) (E := E) (p0 vp) (nv_mul (nv_add (a := .var 20) (E := E) rfl (nv_mul (a := .var 20) (E := E) rfl 2)) 8) (n := 24 * (64 * t + n)) (by omega)).trans ?_
      show _ = E.base 1 + 0#64
      rw [b1, BitVec.add_zero]
    refine mid_walk H h.mid hS hp w77 hA hE hpc (us := [832, 2624]) (os := [3136]) rfl rfl (by decide) rfl (by decide) rfl ⟨h.r12, h.r15, h.rax, h.rbp, h.r13, h.r14, trivial⟩
      ⟨hz0 _ (.inl rfl), hz0 _ (.inr (.inl rfl)), hz0 _ (.inr (.inr rfl)), trivial⟩ (allOf_of_forall al) trivial ⟨trivial, trivial, trivial, trivial⟩ hr
      ⟨fun st' hl _ ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
    · exfalso
      have h0 := (and_same _).symm.trans (cond_zero hl.2.1.1)
      have h0 := congrArg BitVec.toNat (g832'.symm.trans h0)
      rw [toNat64 (by omega)] at h0
      exact absurd (show 64 - n = 0 from h0) (by omega)
    · have hc := isT q1 hl.2.1.1
      obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := []) H hAr h.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl rfl (by omega) rfl rfl trivial
      exact more n (by omega) (by omega) st' hl.2.2 (at_mk hm hl ⟨rfl, rfl, rfl, rfl⟩ (leaf_reg hl (v := .var 23) rfl) (leaf_reg hl (v := .var 20) rfl) (h.stay H hAr hS hp C fun q hq ↦ hsame q hq fun x hx ↦ absurd hx List.not_mem_nil) h.le)
        ⟨wide_fr hA hl (o := 3136) (v := .lit 0) rfl, wide_fr hA hl (o := 3144) (v := .lit 0) rfl, wide_fr hA hl (o := 3152) (v := .lit 0) rfl⟩ ((leaf_reg hl (v := .var 1832) rfl).trans g832') hr'
    · have hc := isF q1 hl.2.1.1
      obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := [(1, 0, 24)]) H hAr h.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl rfl (by omega) rfl rfl
        ⟨.inr ⟨0, _, rfl, rfl, Nat.le_refl _, _, C.bV.1, C.bV.2, (part_ok h.mid.kept C.bV.1 (by show 24 * (64 * t + n) + 24 ≤ 24 * (64 * N); omega) (Nat.succ_pos 23)).2.2.2.2⟩, trivial⟩
      have zw : ∀ {o : Nat}, hasWord t77 w77.S2 1 o (.lit 0) = true → WordAt st'.data.dmem (vp + BitVec.ofNat 64 (24 * (64 * t + n)) + BitVec.ofNat 64 o) 8 0 := fun hx ↦ by
        have := wide_word (i := 0) hA hl hx rfl
        rw [lit_zero] at this
        exact this
      refine more (n + 1) (by omega) (by omega) st' hl.2.2 (at_mk hm hl ⟨rfl, rfl, rfl, rfl⟩ (leaf_reg hl (v := .var 23) rfl) ((leaf_reg hl rfl).trans (nv_add (a := .var 20) (b := .lit 1) (E := E) (x := 64 * t + n) (y := 1) rfl rfl))
        (h.grow H hAr hS hp C (c := 1) (i := 0) (by omega) (by decide) rfl hsame fun j hj ↦ ?_) (by omega)) ⟨wide_fr hA hl (o := 3136) (v := .lit 0) rfl, wide_fr hA hl (o := 3144) (v := .lit 0) rfl, wide_fr hA hl (o := 3152) (v := .lit 0) rfl⟩
        ((leaf_reg hl (v := .var 3624) rfl).trans (g2624.trans (by rw [Nat.sub_sub]))) hr'
      have hj : j < 3 := hj
      rw [fill_zero (Nat.le_refl n) (by omega) hj]
      interval_cases j <;> exact zw rfl

/-- **The zeros two by two** begin, or none is left. -/
theorem zeros_mid {i : Nat} (hn : n < 64) (hi : i = n + n % 2) (hpc : st.pc = Host.addrOf (k + 3490)) (h : At' t (64 * t + i) (64 * t + i) st.data) (hz : ZeroE m0 st.data)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 (64 - i)) (hr : Reaches s0 st)
    (none : ∀ st', st'.pc = Host.addrOf (k + 3365) → At' t (64 * (t + 1)) (64 * (t + 1)) st'.data → Reaches s0 st' → Go Z st')
    (more : i < 64 → ∀ st', st'.pc = Host.addrOf (k + 3498) → At' t (64 * t + i) (64 * t + i) st'.data → ZeroE m0 st'.data → reg st'.data .rcx = 0 - BitVec.ofNat 64 (64 - i) →
      reg st'.data .rsi = 0 - BitVec.ofNat 64 0 → reg st'.data .rdx = vp + BitVec.ofNat 64 (24 * (64 * t + i + 0)) → Reaches s0 st' → Go Z st') : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  let rs : List (BitVec 64) := [BitVec.ofNat 64 l, gp, BitVec.ofNat 64 (64 * t + i), vp, BitVec.ofNat 64 (8 * (w - n)), qp + BitVec.ofNat 64 (8 * t), BitVec.ofNat 64 (64 - i)]
  have hA : WideAt m0 recFrame [] t90 (mg m0 mA [] rs []) := rfl
  have hE : Extra S m0 st.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  let E := t90.envAt k (mg m0 mA [] rs []) st.data
  have hz0 := zero_words (k := k) (d := st.data) hA hz
  have g : ∀ {o v : Nat}, fv m0 mA o = v → (NativeRustcX64.Sym.var (1000 + o)).eval E = BitVec.ofNat 64 v := fun {o v} hv ↦ by
    show mg m0 mA [] rs [] (1000 + o) = _
    unfold mg
    rw [ite_eq_left (Nat.le_add_right 1000 o), Nat.add_sub_cancel_left, hv]
  have q1 := nv_eq (g C.f736) (g C.f920) (by decide) (by omega)
  refine mid_walk H h.mid hS hp w90 hA hE hpc (us := [920, 736]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.r12, h.r15, h.rax, h.rbp, h.r13, h.r14, hcx, trivial⟩
    ⟨hz0 _ (.inl rfl), hz0 _ (.inr (.inl rfl)), hz0 _ (.inr (.inr rfl)), trivial⟩ trivial trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · have hc := isT q1 hl.2.1.1
    obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := []) H hAr h.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl rfl (by omega) rfl rfl trivial
    have e : 64 * (t + 1) = 64 * t + i := by omega
    rw [e] at none
    exact none st' hl.2.2 (at_mk hm hl ⟨rfl, rfl, rfl, rfl⟩ (leaf_reg hl (v := .var 23) rfl) (leaf_reg hl (v := .var 20) rfl) (h.stay H hAr hS hp C fun q hq ↦ hsame q hq fun x hx ↦ absurd hx List.not_mem_nil) h.le) hr'
  · have hc := isF q1 hl.2.1.1
    obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := []) H hAr h.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl rfl (by omega) rfl rfl trivial
    refine more (by omega) st' hl.2.2 (at_mk hm hl ⟨rfl, rfl, rfl, rfl⟩ (leaf_reg hl (v := .var 23) rfl) (leaf_reg hl (v := .var 20) rfl) (h.stay H hAr hS hp C fun q hq ↦ hsame q hq fun x hx ↦ absurd hx List.not_mem_nil) h.le)
      ⟨wide_fr hA hl (o := 3136) (v := .lit 0) rfl, wide_fr hA hl (o := 3144) (v := .lit 0) rfl, wide_fr hA hl (o := 3152) (v := .lit 0) rfl⟩ ((leaf_reg hl rfl).trans ?_) ((leaf_reg hl (v := .lit 0) rfl).trans rfl) ((leaf_reg hl rfl).trans ?_) hr'
    · show UnOp.apply .neg .W64 (BitVec.ofNat 64 (64 - i)) = _
      simp only [UnOp.apply, low_W64, ext_W64]
      exact (BitVec.zero_sub _).symm
    · exact pv_add (i := 0) (a := .var 21) (E := E) (p0 vp) (nv_mul (nv_add (a := .var 20) (E := E) rfl (nv_mul (a := .var 20) (E := E) rfl 2)) 8) (by omega)

/-- **The zeros two by two**, until the row has 64 scalars. -/
theorem zeros_loop (hN : t < N) {i : Nat} (hi : n ≤ i) : ∀ (c j : Nat), i + j + 2 * c = 64 → 0 < c → ∀ st, st.pc = Host.addrOf (k + 3498) → At' t (64 * t + i + j) (64 * t + i) st.data → ZeroE m0 st.data →
    reg st.data .rcx = 0 - BitVec.ofNat 64 (64 - i) → reg st.data .rsi = 0 - BitVec.ofNat 64 j → reg st.data .rdx = vp + BitVec.ofNat 64 (24 * (64 * t + i + j)) → Reaches s0 st →
    (∀ st', st'.pc = Host.addrOf (k + 3365) → At' t (64 * (t + 1)) (64 * (t + 1)) st'.data → Reaches s0 st' → Go Z st') → Go Z st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  intro c
  induction c with
  | zero => exact fun _ _ h0 ↦ absurd h0 (Nat.lt_irrefl 0)
  | succ c ih =>
  intro j hj _ st hpc h hz hcx hsi hdx hr cont
  have hE := C.place H hAr hS hp h.mid (p := 64 * t + i + j) (c := 2) (by omega) (by decide)
  let es : List (BitVec 64 × Nat) := [(vp + BitVec.ofNat 64 (24 * (64 * t + i + j)), 48)]
  let rs : List (BitVec 64) := [BitVec.ofNat 64 l, gp, BitVec.ofNat 64 (64 * t + i), vp, BitVec.ofNat 64 (8 * (w - n)), qp + BitVec.ofNat 64 (8 * t), 0 - BitVec.ofNat 64 (64 - i), 0 - BitVec.ofNat 64 j]
  have hA : WideAt m0 recFrame es t98 (mg m0 mA es rs []) := rfl
  let E := t98.envAt k (mg m0 mA es rs []) st.data
  have hz0 := zero_words (k := k) (d := st.data) hA hz
  have b1 : E.base 1 = vp + BitVec.ofNat 64 (24 * (64 * t + i + j)) := wide_base' (i := 0) hA rfl
  have ed : (NativeRustcX64.Sym.bin .add .W64 (.lit 18446744073709551614) (.var 25)).eval E = 0 - BitVec.ofNat 64 (j + 2) := neg_dec2 (a := .var 25) (env := E) rfl
  have q1 := neg_eq (a := .var 24) (env := E) (x := 64 - i) rfl ed (by omega) (by omega)
  have next : ∀ {lf : Leaf} {st' : MachineState} {p' r' : Nat}, p' = 64 * t + i + (j + 2) → lf.Holds E k st' → (lf.S.reg .r12 = some (.var 18) ∧ lf.S.reg .r15 = some (.var 19) ∧ lf.S.reg .rax = some (.var 21) ∧ lf.S.reg .rbp = some (.var 22)) →
      lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → lf.S.reg .r13 = some (.var 23) → reg st'.data .r14 = BitVec.ofNat 64 r' → writesWithin lf.S [(1, 0, 48)] = true →
      (∀ s < 6, hasWord t98 lf.S 1 (8 * s) (.lit 0) = true) → At' t p' r' st'.data := fun {lf st' p' r'} hp' hl h1 h2 h3 h4 h5 h6 ↦ by
    obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := [(1, 0, 48)]) H hAr h.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl h2 (by omega) h5 rfl
      ⟨.inr ⟨0, _, rfl, rfl, Nat.le_refl _, _, C.bV.1, C.bV.2, (part_ok h.mid.kept C.bV.1 (by show 24 * (64 * t + i + j) + 48 ≤ 24 * (64 * N); omega) (Nat.succ_pos 47)).2.2.2.2⟩, trivial⟩
    subst hp'
    refine at_mk hm hl h1 (leaf_reg hl h3) h4 (h.grow H hAr hS hp C (c := 2) (i := 0) (by omega) (by decide) rfl hsame fun s hs ↦ ?_) (by omega)
    have hs : s < 6 := hs
    have hw := wide_word (i := 0) hA hl (h6 s hs) rfl
    rw [lit_zero] at hw
    have e : fillVal n w G idx (3 * (64 * t + i + j) + s) = 0 := by
      have := fill_zero (t := t) (w := w) (G := G) (idx := idx) (n := n) (i := i + j + s / 3) (j := s % 3) (by omega) (by omega) (by omega)
      rwa [show 3 * (64 * t + (i + j + s / 3)) + s % 3 = 3 * (64 * t + i + j) + s by omega] at this
    rw [e]
    exact hw
  refine mid_walk H h.mid hS hp w98 hA hE hpc (us := []) (os := [3136]) rfl rfl rfl rfl (by decide) rfl ⟨h.r12, h.r15, h.rax, h.rbp, h.r13, h.r14, hcx, hsi, ?_, trivial⟩
    ⟨hz0 _ (.inl rfl), hz0 _ (.inr (.inl rfl)), hz0 _ (.inr (.inr rfl)), trivial⟩ trivial trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · refine hdx.trans ?_
    show _ = E.base 1 + 0#64
    rw [b1, BitVec.add_zero]
  · have hc := (nv_not q1).symm.trans hl.2.1.1
    simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hc
    refine ih (j + 2) (by omega) (by omega) st' hl.2.2 (next rfl hl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (leaf_reg hl (v := .var 20) rfl) rfl (by decide +kernel))
      ⟨wide_fr hA hl (o := 3136) (v := .lit 0) rfl, wide_fr hA hl (o := 3144) (v := .lit 0) rfl, wide_fr hA hl (o := 3152) (v := .lit 0) rfl⟩ (leaf_reg hl (v := .var 24) rfl) ((leaf_reg hl rfl).trans ed) ?_ hr' cont
    refine (leaf_reg hl (v := .ptr 1 48) rfl).trans ?_
    show E.base 1 + BitVec.ofNat 64 48 = _
    rw [b1, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · have hc := (nv_not q1).symm.trans hl.2.1.1
    simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hc
    refine cont st' hl.2.2 (next (by omega) hl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl ((leaf_reg hl rfl).trans ((nv_sub_neg (a := .var 20) (env := E) (x := 64 * t + i) rfl ed).trans ?_)) rfl (by decide +kernel)) hr'
    congr 1
    omega

/-- **One query's row**: 64 scalars, the lanes of its leaf's row, the last one first, then zeros. -/
theorem row (hN : t < N) (hpc : st.pc = Host.addrOf (k + 3370)) (h : At' t (64 * t) (64 * t) st.data) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 3365) → At' t (64 * (t + 1)) (64 * (t + 1)) st'.data → Reaches s0 st' → Go Z st') : Go Z st := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  have zeros : ∀ st', st'.pc = Host.addrOf (k + 3477) → Lane' t n (64 * t + n) st'.data → Reaches s0 st' → Go Z st' := fun st1 h1 h2 h3 ↦
    zeros_one H hAr hS hp C hN h1 h2.at' h2.zero h3 (fun _ ↦ cont) fun i hn hi st2 h1 h2 h3 h4 h5 ↦
      zeros_mid H hAr hS hp C hn hi h1 h2 h3 h4 h5 cont fun hi' st3 h1 h2 h3 h4 h5 h6 h7 ↦
        zeros_loop H hAr hS hp C hN (i := i) (by omega) ((64 - i) / 2) 0 (by omega) (by omega) st3 h1 h2 h3 h4 h5 h6 h7 cont
  have fours : ∀ st', st'.pc = Host.addrOf (k + 3450) → Lane' t (n % 4) (64 * t + n % 4) st'.data → reg st'.data .rcx = rp + BitVec.ofNat 64 (8 * (w * idx t)) → Reaches s0 st' → Go Z st' := fun st1 h1 h2 h3 h4 ↦
    lanes_four H hAr hS hp C hN h1 h2 h3 h4 (fun _ ↦ zeros) fun hn st2 h1 h2 h3 h4 h5 h6 ↦ lanes_loop H hAr hS hp C hN (n / 4) (n % 4) (by omega) (by omega) st2 h1 h2 h3 h4 h5 h6 zeros
  refine to_leaf H hAr hS hp C hN hpc h hr fun st1 h1 h2 h3 h4 h5 ↦ to_lanes H hAr hS hp C hN h1 h2 h3 h4 h5 (fun hn st2 h1 h2 h3 h4 h5 h6 h7 h8 ↦ ?_) fun hn st2 h1 h2 h3 h4 ↦ ?_
  · exact lanes_one H hAr hS hp C hN (n % 4) 0 (by omega) (by omega) st2 h1 h2 h3 h4 h5 h6 h7 h8 fours
  · refine fours st2 h1 ?_ h3 h4
    rw [hn]
    exact h2

/-- **The next query**, or block `_546`. The `Vec`'s length is in the frame. -/
theorem row_next (hN : t < N) (hpc : st.pc = Host.addrOf (k + 3365)) (h : At' t (64 * (t + 1)) (64 * (t + 1)) st.data) (hr : Reaches s0 st)
    (again : t + 1 < N → ∀ st', st'.pc = Host.addrOf (k + 3370) → At' (t + 1) (64 * (t + 1)) (64 * (t + 1)) st'.data → Reaches s0 st' → Go Z st')
    (done : ∀ st', st'.pc = Host.addrOf (k + 3513) → At' N (64 * N) (64 * N) st'.data → FrWord m0 152 (64 * N) st'.data → Reaches s0 st' → Go Z st') : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  let rs : List (BitVec 64) := [BitVec.ofNat 64 l, gp, BitVec.ofNat 64 (64 * (t + 1)), vp, BitVec.ofNat 64 (8 * (w - n)), qp + BitVec.ofNat 64 (8 * t)]
  have hA : WideAt m0 recFrame [] t65 (mg m0 mA [] rs []) := rfl
  have hE : Extra S m0 st.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  let E := t65.envAt k (mg m0 mA [] rs []) st.data
  have g48 : (NativeRustcX64.Sym.var 1048).eval E = qp + BitVec.ofNat 64 (8 * N) := by
    show mg m0 mA [] rs [] (1000 + 48) = _
    unfold mg
    rw [ite_eq_left (Nat.le_add_right 1000 48), Nat.add_sub_cancel_left, C.f48]
  have e13 := pv_add' (a := .lit 8) (b := .var 23) (E := E) (p := qp) (i := 8) (j := 8 * t) rfl rfl (n := 8 * (t + 1)) (by omega)
  have q1 := pv_eq e13 g48 (by omega) (by omega)
  have next : ∀ {cs : List (SBool × Bool)} {d : Nat} {st' : MachineState}, (⟨cs, w65.S0, .at d⟩ : Leaf).Holds E k st' → At' (t + 1) (64 * (t + 1)) (64 * (t + 1)) st'.data ∧ FrWord m0 152 (64 * (t + 1)) st'.data := fun {cs d st'} hl ↦ by
    obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := [(0, 160, 168)]) H hAr h.mid hS hA hE (fun b hb ↦ .inr (C.hR b hb)) hl rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, trivial⟩
    refine ⟨at_mk hm hl ⟨rfl, rfl, rfl, rfl⟩ ((leaf_reg hl rfl).trans e13) (leaf_reg hl (v := .var 20) rfl) (h.stay H hAr hS hp C fun q hq ↦ hsame q hq fun x hx j r' e ↦ by
      obtain rfl := List.mem_singleton.mp hx
      cases e) h.le, ?_⟩
    have := wide_fr hA hl (o := 152) (v := .var 20) rfl
    rwa [show (NativeRustcX64.Sym.eval E (.var 20)).toNat = 64 * (t + 1) from toNat64 (by omega)] at this
  refine mid_walk H h.mid hS hp w65 hA hE hpc (us := [48]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.r12, h.r15, h.rax, h.rbp, h.r13, h.r14, trivial⟩ trivial trivial trivial
    ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · have hc := isT q1 hl.2.1.1
    obtain ⟨n1, n2⟩ := next hl
    have e : t + 1 = N := by omega
    rw [e] at n1 n2
    exact done st' hl.2.2 n1 n2 hr'
  · have hc := isF q1 hl.2.1.1
    exact again (by omega) st' hl.2.2 (next hl).1 hr'

/-- **All rows**: from the first query's turn to block `_546`. -/
theorem rows_all (done : ∀ st', st'.pc = Host.addrOf (k + 3513) → At' N (64 * N) (64 * N) st'.data → FrWord m0 152 (64 * N) st'.data → Reaches s0 st' → Go Z st') :
    ∀ (c t : Nat), t + c = N → 0 < c → ∀ st, st.pc = Host.addrOf (k + 3370) → At' t (64 * t) (64 * t) st.data → Reaches s0 st → Go Z st := by
  intro c
  induction c with
  | zero => exact fun _ _ h0 ↦ absurd h0 (Nat.lt_irrefl 0)
  | succ c ih =>
  intro t ht _ st hpc h hr
  exact row H hAr hS hp C (t := t) (by omega) hpc h hr fun st1 h1 h2 h3 ↦ row_next H hAr hS hp C (by omega) h1 h2 h3 (fun hlt st2 h1 h2 h3 ↦ ih (t + 1) (by omega) (by omega) st2 h1 h2 h3) done

end

end

#guard_axioms rows_all

end ProverAsm.Whir.Rec.OpenFirst
