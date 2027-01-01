module

public import ProverAsm.Whir.Rec.OpenFirst.Fill
import all ProverAsm.Whir.Rec.OpenFirst.FillWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: the scalars of one row (x86-64)

`query_step`: one turn of the loop of block `_519`. From directive 3370 with the scalars of `t` queries to the same place with those of `t + 1`, or to block `_546` (3513) when these are all.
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
  have ed : (NativeRustcX64.Sym.bin .sub .W64 (.var 25) (.lit 1)).eval E = 0 - BitVec.ofNat 64 (i + 1) := by
    show BinOp.apply .sub .W64 (0 - BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
    exact sub_sub _ _ _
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
        exact wide_word (i := 1) hA hl h6.2.1 rfl
      · rw [fill_up (by omega)]
        exact wide_word (i := 1) hA hl h6.2.2 rfl
    · refine (leaf_reg hl hd).trans ?_
      show E.base 1 + 0#64 = _
      rw [b1, BitVec.add_zero, show w - 1 - i = w - (i + 1) by omega]
    · exact ⟨wide_fr hA hl h7.1, wide_fr hA hl h7.2.1, wide_fr hA hl h7.2.2⟩
  sorry

end

end

end ProverAsm.Whir.Rec.OpenFirst
