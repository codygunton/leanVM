module

public import ProverAsm.Whir.Rec.OpenFirst.PathDrop
import all ProverAsm.Whir.Rec.OpenFirst.PathWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.OpenFirst.RowCopy
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: each known node becomes its parent (x86-64)

`halve_nodes`: from directive 4223 to 4003 the first `w` numbers of the block are halved: 16 a turn (4243), 4 a turn (4269), then one by one (4278).
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

@[expose] public section

/-- The first `j` numbers halved. -/
def halved (G : Nat → Nat) (j i : Nat) : Nat := if i < j then G i >>> 1 else G i

/-- **`j` numbers are halved.** `v` are R15 and RBX. -/
structure HalveAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own R : List (BitVec 64 × Nat)) (mA : MachineData) (sp : BitVec 64) (w : Nat) (v : Fin 2 → BitVec 64) (G : Nat → Nat) (j : Nat) (m : MachineData) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA [] ((ps, proverStateBytes) :: R) recFrame m
  kept : reg m .r10 = reg mA .r10 ∧ reg m .rsi = reg mA .rsi
  nums : Has w (halved G j) sp m
  rbp : reg m .rbp = sp
  rax : reg m .rax = BitVec.ofNat 64 w
  r15 : reg m .r15 = v 0
  rbx : reg m .rbx = v 1
  rcx : reg m .rcx = sp + BitVec.ofNat 64 (8 * w)

end

public section

theorem mask16 : ∀ w < 1001, BinOp.apply .and .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 4611686018427387888) = BitVec.ofNat 64 (w / 16 * 16) := by decide +kernel
theorem mask4 : ∀ w < 1001, BinOp.apply .and .W64 (BitVec.ofNat 64 4611686018427387900) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (w / 4 * 4) := by decide +kernel
theorem bits12 : ∀ w < 1001, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 w) (BitVec.ofNat 64 12)) (BitVec.ofNat 64 0) = decide (w % 16 < 4) := by decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st st' : MachineState} {sp : BitVec 64} {cS w j c : Nat} {v : Fin 2 → BitVec 64} {G : Nat → Nat}
  {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) (C : DropCx own R sp cS w)
include H hAr hS hp C

local notation "At'" => HalveAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R mA sp w v G
local notation "Go" => Eventually (step1 Host.exe)

/-- **A turn's leaf**: `c` more numbers are halved. -/
theorem halve_next {A : Cut2} {rest : List (BitVec 64)} (h : At' j st.data) (hc : j + c ≤ w) (h0 : 0 < c)
    (hA : Mid8At m0 [(sp + BitVec.ofNat 64 (8 * j), 8 * c)] A (mg m0 mA [(sp + BitVec.ofNat 64 (8 * j), 8 * c)] (sp :: BitVec.ofNat 64 w :: v 0 :: v 1 :: (sp + BitVec.ofNat 64 (8 * w)) :: rest) []))
    {lf : Leaf} (hl : lf.Holds (A.envAt k (mg m0 mA [(sp + BitVec.ofNat 64 (8 * j), 8 * c)] (sp :: BitVec.ofNat 64 w :: v 0 :: v 1 :: (sp + BitVec.ofNat 64 (8 * w)) :: rest) []) st.data) k st')
    (hsp : lf.S.reg .rsp = some (.ptr 0 (8 : Nat))) (hw : writesWithin lf.S [(1, 0, 8 * c)] = true) (h14 : (lf.S.reg .r14, lf.S.reg .r10, lf.S.reg .rsi) = (some (.reg .r14), some (.reg .r10), some (.reg .rsi)))
    (hv : ∀ i < c, hasWord A lf.S 1 (8 * i) (.bin .shr .W64 (.load 1 (8 * i) 8) (.lit 1)) = true)
    (hg : lf.S.reg .rbp = some (.var 18) ∧ lf.S.reg .rax = some (.var 19) ∧ lf.S.reg .r15 = some (.var 20) ∧ lf.S.reg .rbx = some (.var 21) ∧ lf.S.reg .rcx = some (.var 22)) : At' (j + c) st'.data := by
  have hcap := C.cap
  obtain ⟨hE, hO⟩ := one_part H h.mid.kept C.mem (o := j) (c := c) (by omega) h0
  obtain ⟨hm, hs⟩ := place_leaf H hAr h.mid hS hA hE hO C.sub C.mem C.off (r := 0) (o := j) (c := c) (lo := 0) (hi := 8 * c) rfl (by omega) (Nat.le_refl _) h0 hl hsp hw (congrArg Prod.fst h14)
  refine ⟨hm, ⟨(leaf_reg hl (v := .reg .r10) (congrArg (·.2.1) h14)).trans h.kept.1, (leaf_reg hl (v := .reg .rsi) (congrArg (·.2.2) h14)).trans h.kept.2⟩, has_put (o := j) (c := c) h.nums (fun i hi hx ↦ hs i (by omega) (by omega)) (fun i hi ↦ ?_) fun i hi hx ↦ ?_, leaf_reg hl hg.1, leaf_reg hl hg.2.1, leaf_reg hl hg.2.2.1, leaf_reg hl hg.2.2.2.1, leaf_reg hl hg.2.2.2.2⟩
  · have h1 := (word8 hA hl (i := 0) (o := 8 * i) (hv i hi) rfl).2
    have h2 := h.nums (j + i) (by omega)
    have h3 := load_reg (A := A) (d := st.data) (ret := (Host.addrOf (k + A.ret)).toBitVec) (r := 1) (o := 8 * i) (sz := 8 * c) (b := sp + BitVec.ofNat 64 (8 * j)) (by rw [show A.regions _ = _ from hA]; rfl)
    rw [HeapWalk.shift_add, show 8 * j + 8 * i = 8 * (j + i) by omega] at h1 h3
    rw [h2] at h3
    have hlt : halved G j (j + i) < 2 ^ 64 := h2 ▸ word_lt _ _
    refine (h1.trans (congrArg BitVec.toNat (nv_shr (n := 1) h3 hlt (by decide)))).trans ?_
    rw [toNat_of (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt)]
    unfold halved
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.shiftRight_eq_div_pow]
  · unfold halved
    by_cases hx' : i < j
    · rw [ite_eq_left hx', ite_eq_left (by omega)]
    · rw [ite_eq_right hx', ite_eq_right (by omega)]

/-- **One number a turn.** -/
theorem halve_ones (cont : ∀ st', st'.pc = Host.addrOf (k + 4003) → At' w st'.data → Reaches s0 st' → Go Z st') : ∀ (c j : Nat) (st : MachineState), j + (c + 1) = w → st.pc = Host.addrOf (k + 4278) → At' j st.data →
    reg st.data .r9 = sp + BitVec.ofNat 64 (8 * j) → Reaches s0 st → Go Z st := by
  have hfew := C.few; have hcap := C.cap
  -- A turn.
  have turn : ∀ (j : Nat) (st : MachineState), j < w → st.pc = Host.addrOf (k + 4278) → At' j st.data → reg st.data .r9 = sp + BitVec.ofNat 64 (8 * j) → Reaches s0 st →
      (∀ st', (j + 1 ≠ w ∧ st'.pc = Host.addrOf (k + 4278) ∨ j + 1 = w ∧ st'.pc = Host.addrOf (k + 4003)) → At' (j + 1) st'.data → reg st'.data .r9 = sp + BitVec.ofNat 64 (8 * (j + 1)) → Reaches s0 st' → Go Z st') → Go Z st := by
    intro j st hj hpc h h9 hr go
    obtain ⟨hE, hO⟩ := one_part H h.mid.kept C.mem (o := j) (c := 1) (by omega) (by decide)
    let es : List (BitVec 64 × Nat) := [(sp + BitVec.ofNat 64 (8 * j), 8 * 1)]
    let rs : List (BitVec 64) := [sp, BitVec.ofNat 64 w, v 0, v 1, sp + BitVec.ofNat 64 (8 * w), 0, 0, sp + BitVec.ofNat 64 (8 * j)]
    have hA : Mid8At m0 es p4278 (mg m0 mA es rs []) := rfl
    let E := p4278.envAt k (mg m0 mA es rs []) st.data
    have b1 : E.base 1 = sp + BitVec.ofNat 64 (8 * j) := base8' (i := 0) hA rfl
    have al1 : (NativeRustcX64.Sym.var 25).eval E = E.base 1 + BitVec.ofInt 64 0 := by rw [b1]; exact at0 _
    have r9 : (NativeRustcX64.Sym.bin .add .W64 (.lit 8) (.var 25)).eval E = sp + BitVec.ofNat 64 (8 * (j + 1)) := pv_add' (a := .lit 8) (i := 8) (b := .var 25) (E := E) (p := sp) (j := 8 * j) rfl rfl (by omega)
    have q : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.var 25)) (.var 22)).eval E = decide (8 * (j + 1) = 8 * w) := pv_eq r9 rfl (by omega) (by omega)
    refine mid_walk8 H hAr h.mid hS hp q4278 hA hE hO hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.rax, h.r15, h.rbx, h.rcx, h9, trivial⟩ trivial ⟨al1, trivial⟩ trivial
      ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
    all_goals have h' := halve_next H hAr hS hp C h (c := 1) hj (by decide) hA hl rfl rfl rfl (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact go st' (.inl ⟨fun e ↦ isN q hl.2.1.1 (by rw [e]), hl.2.2⟩) h' ((leaf_reg hl rfl).trans r9) hr'
    · exact go st' (.inr ⟨by have := isNN q hl.2.1.1; omega, hl.2.2⟩) h' ((leaf_reg hl rfl).trans r9) hr'
  intro c
  induction c with
  | zero =>
    intro j st hj hpc h h9 hr
    refine turn j st (by omega) hpc h h9 hr fun st' hx h' _ hr' ↦ ?_
    rcases hx with ⟨e, -⟩ | ⟨e, hpc'⟩
    · omega
    · rw [e] at h'
      exact cont st' hpc' h' hr'
  | succ c ih =>
    intro j st hj hpc h h9 hr
    refine turn j st (by omega) hpc h h9 hr fun st' hx h' h9' hr' ↦ ?_
    rcases hx with ⟨-, hpc'⟩ | ⟨e, -⟩
    · exact ih (j + 1) st' (by omega) hpc' h' h9' hr'
    · omega

/-- **Four numbers a turn**, up to the last multiple of four. -/
theorem halve_fours (cont : ∀ st', st'.pc = Host.addrOf (k + 4003) → At' w st'.data → Reaches s0 st' → Go Z st') : ∀ (c j : Nat) (st : MachineState), j + 4 * (c + 1) = w / 4 * 4 → st.pc = Host.addrOf (k + 4269) → At' j st.data →
    reg st.data .rdx = BitVec.ofNat 64 w → reg st.data .rdi = BitVec.ofNat 64 j → reg st.data .r9 = sp + BitVec.ofNat 64 (8 * (w / 4 * 4)) → reg st.data .r8 = BitVec.ofNat 64 (w / 4 * 4) → Reaches s0 st → Go Z st := by
  have hfew := C.few; have hcap := C.cap
  intro c
  induction c with
  | zero => ?_
  | succ c ih => ?_
  all_goals
    intro j st hj hpc h hdx hdi h9 h8 hr
    obtain ⟨hE, hO⟩ := one_part H h.mid.kept C.mem (o := j) (c := 4) (by omega) (by decide)
    let es : List (BitVec 64 × Nat) := [(sp + BitVec.ofNat 64 (8 * j), 8 * 4)]
    let rs : List (BitVec 64) := [sp, BitVec.ofNat 64 w, v 0, v 1, sp + BitVec.ofNat 64 (8 * w), BitVec.ofNat 64 w, BitVec.ofNat 64 j, sp + BitVec.ofNat 64 (8 * (w / 4 * 4)), BitVec.ofNat 64 (w / 4 * 4)]
    have hA : Mid8At m0 es p4269 (mg m0 mA es rs []) := rfl
    let E := p4269.envAt k (mg m0 mA es rs []) st.data
    have b1 : E.base 1 = sp + BitVec.ofNat 64 (8 * j) := base8' (i := 0) hA rfl
    have al1 : (pw (.var 18) (.var 24)).eval E = E.base 1 + BitVec.ofInt 64 0 := (pw_eval (E := E) (sp := sp) rfl (x := j) rfl).trans (by rw [b1]; exact at0 _)
    have di : (NativeRustcX64.Sym.bin .add .W64 (.lit 4) (.var 24)).eval E = BitVec.ofNat 64 (j + 4) := (nv_add (a := .lit 4) (x := 4) (b := .var 24) (y := j) rfl rfl).trans (by rw [Nat.add_comm])
    have q := nv_eq (a := .var 26) (E := E) (x := w / 4 * 4) rfl di (by omega) (by omega)
    have q2 := nv_eq (a := .var 23) (b := .var 26) (E := E) (x := w) (y := w / 4 * 4) rfl rfl (by omega) (by omega)
    refine mid_walk8 H hAr h.mid hS hp q4269 hA hE hO hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.rax, h.r15, h.rbx, h.rcx, hdx, hdi, h9, h8, trivial⟩ trivial ⟨al1, trivial⟩ trivial
      ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
    all_goals have h' := halve_next H hAr hS hp C h (c := 4) (by omega) (by decide) hA hl rfl rfl rfl (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd (isN q hl.2.1.1) (by omega)
  · have e := isT q2 hl.2.1.1
    rw [show j + 4 = w by omega] at h'
    exact cont st' hl.2.2 h' hr'
  · have e := isF q2 hl.2.1.1
    rw [show j + 4 = w / 4 * 4 by omega] at h'
    exact halve_ones H hAr hS hp C cont (w - w / 4 * 4 - 1) _ st' (by omega) hl.2.2 h' (leaf_reg hl (v := .var 25) rfl) hr'
  · exact ih (j + 4) st' (by omega) hl.2.2 h' (leaf_reg hl (v := .var 23) rfl) ((leaf_reg hl rfl).trans di) (leaf_reg hl (v := .var 25) rfl) (leaf_reg hl (v := .var 26) rfl) hr'
  · exact absurd (isNN q hl.2.1.2.1) (by omega)
  · exact absurd (isNN q hl.2.1.2.1) (by omega)

/-- **Sixteen numbers a turn**, up to the last multiple of sixteen. -/
theorem halve_sixteens (cont : ∀ st', st'.pc = Host.addrOf (k + 4003) → At' w st'.data → Reaches s0 st' → Go Z st') : ∀ (c j : Nat) (st : MachineState), j + 16 * (c + 1) = w / 16 * 16 → st.pc = Host.addrOf (k + 4243) → At' j st.data →
    reg st.data .rdx = BitVec.ofNat 64 w → reg st.data .rdi = BitVec.ofNat 64 (w / 16 * 16) → reg st.data .r9 = sp + BitVec.ofNat 64 (8 * (w / 16 * 16)) → reg st.data .r8 = BitVec.ofNat 64 j → Reaches s0 st → Go Z st := by
  have hfew := C.few; have hcap := C.cap
  intro c
  induction c with
  | zero => ?_
  | succ c ih => ?_
  all_goals
    intro j st hj hpc h hdx hdi h9 h8 hr
    obtain ⟨hE, hO⟩ := one_part H h.mid.kept C.mem (o := j) (c := 16) (by omega) (by decide)
    let es : List (BitVec 64 × Nat) := [(sp + BitVec.ofNat 64 (8 * j), 8 * 16)]
    let rs : List (BitVec 64) := [sp, BitVec.ofNat 64 w, v 0, v 1, sp + BitVec.ofNat 64 (8 * w), BitVec.ofNat 64 w, BitVec.ofNat 64 (w / 16 * 16), sp + BitVec.ofNat 64 (8 * (w / 16 * 16)), BitVec.ofNat 64 j]
    have hA : Mid8At m0 es p4243 (mg m0 mA es rs []) := rfl
    let E := p4243.envAt k (mg m0 mA es rs []) st.data
    have b1 : E.base 1 = sp + BitVec.ofNat 64 (8 * j) := base8' (i := 0) hA rfl
    have al1 : (pw (.var 18) (.var 26)).eval E = E.base 1 + BitVec.ofInt 64 0 := (pw_eval (E := E) (sp := sp) rfl (x := j) rfl).trans (by rw [b1]; exact at0 _)
    have d8 : (NativeRustcX64.Sym.bin .add .W64 (.lit 16) (.var 26)).eval E = BitVec.ofNat 64 (j + 16) := (nv_add (a := .lit 16) (x := 16) (b := .var 26) (y := j) rfl rfl).trans (by rw [Nat.add_comm])
    have q := nv_eq (a := .var 24) (E := E) (x := w / 16 * 16) rfl d8 (by omega) (by omega)
    have q2 := nv_eq (a := .var 23) (b := .var 24) (E := E) (x := w) (y := w / 16 * 16) rfl rfl (by omega) (by omega)
    have q3 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 23) (.lit 12)) (.lit 0)).eval E = decide (w % 16 < 4) := bits12 w (by omega)
    have m4 : (NativeRustcX64.Sym.bin .and .W64 (.lit 4611686018427387900) (.var 23)).eval E = BitVec.ofNat 64 (w / 4 * 4) := mask4 w (by omega)
    refine mid_walk8 H hAr h.mid hS hp q4243 hA hE hO hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.rax, h.r15, h.rbx, h.rcx, hdx, hdi, h9, h8, trivial⟩ trivial ⟨al1, trivial⟩ trivial
      ⟨trivial, trivial, trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
    all_goals have h' := halve_next H hAr hS hp C h (c := 16) (by omega) (by decide) hA hl rfl rfl rfl (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd (isN q hl.2.1.1) (by omega)
  · have e := isT q2 hl.2.1.1
    rw [show j + 16 = w by omega] at h'
    exact cont st' hl.2.2 h' hr'
  · have e := isF q2 hl.2.1.2.1
    rw [show j + 16 = w / 16 * 16 by omega] at h'
    exact halve_ones H hAr hS hp C cont (w - w / 16 * 16 - 1) _ st' (by omega) hl.2.2 h' (leaf_reg hl (v := .var 25) rfl) hr'
  · have e3 := isF q3 hl.2.1.1
    rw [show j + 16 = w / 16 * 16 by omega] at h'
    exact halve_fours H hAr hS hp C cont ((w / 4 * 4 - w / 16 * 16) / 4 - 1) _ st' (by omega) hl.2.2 h' (leaf_reg hl (v := .var 23) rfl) (leaf_reg hl (v := .var 24) rfl) ((leaf_reg hl rfl).trans (pw_eval (E := E) (sp := sp) rfl m4))
      ((leaf_reg hl rfl).trans m4) hr'
  · exact ih (j + 16) st' (by omega) hl.2.2 h' (leaf_reg hl (v := .var 23) rfl) (leaf_reg hl (v := .var 24) rfl) (leaf_reg hl (v := .var 25) rfl) ((leaf_reg hl rfl).trans d8) hr'
  · exact absurd (isNN q hl.2.1.2.1) (by omega)
  · exact absurd (isNN q hl.2.1.2.2.1) (by omega)
  · exact absurd (isNN q hl.2.1.2.2.1) (by omega)

omit H hAr hS hp C in
theorem back_bytes (sp : BitVec 64) {w : Nat} (h : 0 < w) : sp + BitVec.ofNat 64 (8 * w) + (0 - 8#64 - sp) = BitVec.ofNat 64 (8 * (w - 1)) := by
  rw [show 8 * w = 8 * (w - 1) + 8 by omega, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (8 * (w - 1)) = x
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl]
  bv_omega

/-- **Each of the `w` nodes becomes its parent.** -/
theorem halve_nodes (h0 : 0 < w) (w192 : FrWord m0 192 (0 - 8#64 - sp).toNat mA) (hpc : st.pc = Host.addrOf (k + 4223)) (h : At' 0 st.data) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 4003) → At' w st'.data → Reaches s0 st' → Go Z st') : Go Z st := by
  have hfew := C.few; have hcap := C.cap
  let rs : List (BitVec 64) := [sp, BitVec.ofNat 64 w, v 0, v 1, sp + BitVec.ofNat 64 (8 * w)]
  have hA : Mid8At m0 [] p4223 (mg m0 mA [] rs []) := rfl
  let E := p4223.envAt k (mg m0 mA [] rs []) st.data
  have g192 : (NativeRustcX64.Sym.var (1000 + 192)).eval E = 0 - 8#64 - sp := gfv.trans (by rw [show fv m0 mA 192 = _ from w192.2, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have di : (NativeRustcX64.Sym.bin .add .W64 (.var 22) (.var (1000 + 192))).eval E = BitVec.ofNat 64 (8 * (w - 1)) := by
    refine Eq.trans ?_ (back_bytes sp h0)
    show BinOp.apply .add .W64 (sp + BitVec.ofNat 64 (8 * w)) ((NativeRustcX64.Sym.var (1000 + 192)).eval E) = _
    rw [g192, ProverX64V3Clmul.Whir.ChunkWalk.add64]
  have dx : (NativeRustcX64.Sym.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.var 22) (.var (1000 + 192))) (.lit 3)) (.lit 1)).eval E = BitVec.ofNat 64 w :=
    (nv_add (nv_shr (n := 3) di (by omega) (by decide)) (b := .lit 1) (y := 1) rfl).trans (by congr 1; omega)
  have m16 : (NativeRustcX64.Sym.bin .and .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.var 22) (.var (1000 + 192))) (.lit 3)) (.lit 1)) (.lit 4611686018427387888)).eval E = BitVec.ofNat 64 (w / 16 * 16) :=
    (congrArg (fun x ↦ BinOp.apply .and .W64 x (BitVec.ofNat 64 4611686018427387888)) dx).trans (mask16 w (by omega))
  have m4 : (NativeRustcX64.Sym.bin .and .W64 (.lit 4611686018427387900) (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.var 22) (.var (1000 + 192))) (.lit 3)) (.lit 1))).eval E = BitVec.ofNat 64 (w / 4 * 4) :=
    (congrArg (fun x ↦ BinOp.apply .and .W64 (BitVec.ofNat 64 4611686018427387900) x) dx).trans (mask4 w (by omega))
  have q1 := nv_lt di (b := .lit 24) (y := 24) rfl (by omega) (by decide)
  have q2 := nv_lt di (b := .lit 120) (y := 120) rfl (by omega) (by decide)
  refine mid_walk8 H hAr h.mid hS hp q4223 hA extra_nil .nil hpc (us := [192]) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.rax, h.r15, h.rbx, h.rcx, trivial⟩ trivial trivial trivial
    ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hm, hs⟩ := still_leaf H hAr h.mid hS hA extra_nil .nil C.sub C.mem hl rfl rfl
    have h' : At' 0 _ := ⟨hm, ⟨(leaf_reg hl (v := .reg .r10) rfl).trans h.kept.1, (leaf_reg hl (v := .reg .rsi) rfl).trans h.kept.2⟩, h.nums.same fun i hi ↦ hs i (Nat.lt_of_lt_of_le hi C.cap), leaf_reg hl (v := .var 18) rfl, leaf_reg hl (v := .var 19) rfl, leaf_reg hl (v := .var 20) rfl, leaf_reg hl (v := .var 21) rfl, leaf_reg hl (v := .var 22) rfl⟩
  · exact halve_ones H hAr hS hp C cont (w - 1) 0 st' (by omega) hl.2.2 h' ((leaf_reg hl (v := .var 18) rfl).trans (p0 sp)) hr'
  · have hc := isN q2 hl.2.1.1
    exact halve_sixteens H hAr hS hp C cont (w / 16 - 1) 0 st' (by omega) hl.2.2 h' ((leaf_reg hl rfl).trans dx) ((leaf_reg hl rfl).trans m16) ((leaf_reg hl rfl).trans (pw_eval (E := E) (sp := sp) rfl m16)) (leaf_reg hl (v := .lit 0) rfl) hr'
  · have hc := isF q1 hl.2.1.2.1
    exact halve_fours H hAr hS hp C cont (w / 4 - 1) 0 st' (by omega) hl.2.2 h' ((leaf_reg hl rfl).trans dx) (leaf_reg hl (v := .lit 0) rfl) ((leaf_reg hl rfl).trans (pw_eval (E := E) (sp := sp) rfl m4)) ((leaf_reg hl rfl).trans m4) hr'

end

end

end ProverAsm.Whir.Rec.OpenFirst
