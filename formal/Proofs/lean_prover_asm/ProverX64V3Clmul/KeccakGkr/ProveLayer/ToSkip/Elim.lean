module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Powers
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
public import Elf.X64.Sym.LinSound
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunArr
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: the elimination of `PowerBasis::new` (x86-64)

- `find_run`: from `1546` to `1554`: the search for row `r`'s pivot;
- `swap_run`: from `1554` to `1574`: the two columns change places, the pivot's column is in `ymm0` and `xmm1`;
- `mask_run`: from `1574` to `1592`: each other column with bit `r` adds it;
- `elim_run`: from `1530` to `1598`: all rows.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

def aS (a b : Sym) : Sym := .bin .add .W64 a b
def emS : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))
def toE0 : To where
  stop := .at 1536
  regs := same [.rbx, .r13] ++ [(.rax, .lit 18446744073709551615), (.r9, .lit 0), (.rcx, .lit 0), (.rdx, .reg .rbx), (.r12, .lit 9223372036854775808)]

/-- Eight times the limb of row `r9`. -/
def tS8 : Sym := .bin .mul .W64 (.bin .shr .W64 (.reg .r9) (.lit 6)) (.lit 8)
def toE1h : To where
  stop := .at 1546
  regs := same [.rbx, .r13, .rax, .rcx, .rdx, .r12, .r9] ++ [(.rsi, aS (.reg .r9) (.lit 1)), (.rdi, aS (.reg .rbx) tS8), (.r10, aS (.reg .rdx) tS8), (.r8, .bin .and .W32 (.un .trunc .W32 (.reg .r9)) (.lit 63)), (.r11, .reg .rax)]

/-- The registers that the search keeps. -/
def fdR : List Reg64 := [.rbx, .r13, .rax, .rcx, .rdx, .r12, .r9, .rsi, .rdi, .r8]
/-- The limb of column `r11 + 1` at region `1`. -/
def fdS : SState := withB [] (withV [] (vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .var 0⟩] [] [(.reg .r10, 1, 0)]))
def fdD : List (SBool × Bool) := [(.cmp .eq .W64 (.reg .r11) (.lit 191), true)]
def toFd (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same fdR ++ [(.r11, aS (.reg .r11) (.lit 1)), (.r10, aS (.lit 48) (.reg .r10))]
  conds := [(.not (.cmp .bit .W64 (.var 0) (.reg .r8)), b)]

/-- The offset of column `r`. -/
def sh4 (r : Reg64) : Sym := .bin .shl .W64 (aS (.reg r) (.bin .mul .W64 (.reg r) (.lit 2))) (.lit 4)
def swD : List (Nat × Nat) := [(11472, 11520)]
def swR : List Reg64 := [.rbx, .r13, .rax, .rcx, .rdx, .r12, .rsi, .rdi, .r8]
/-- The words of the region `r`. -/
def w6 (r : Nat) : List Sym := (List.range 6).map fun j ↦ .load r (8 * j) 8
/-- The pivot's column at region `2`, or at region `1`, where row `r`'s is. -/
def swS : SState := withB [alignFactAt 0 11472 32] (withV [] (vS [48, 48] [] [(.rsp, .ptr 0 16)] [] [] [(aS (.reg .rbx) (sh4 .r9), 1, 0), (aS (.reg .rbx) (sh4 .r11), 2, 0)]))
def swS1 : SState := withB [alignFactAt 0 11472 32] (withV [] (vS [48] [] [(.rsp, .ptr 0 16)] [] [] [(aS (.reg .rbx) (sh4 .r9), 1, 0), (aS (.reg .rbx) (sh4 .r11), 1, 0)]))
def toSw (p : Nat) : To where
  stop := .at 1574
  regs := same swR ++ [(.r9, .lit 0)]
  words := (List.range 6).flatMap fun j ↦ [(1, 8 * j, .load p (8 * j) 8), (p, 8 * j, .load 1 (8 * j) 8)]
  fr := swD
  hp := (List.range p).map fun r ↦ (r + 1, [(0, 48)])
  more := nrm [] [(.mm0, (w6 p).take 4), (.mm1, (w6 p).drop 4)]

def mkR : List Reg64 := [.rbx, .r13, .rax, .rcx, .rdx, .r12, .rsi, .rdi, .r8]
def mkV : List (RegMm × List Sym) := [(.mm0, [.var 0, .var 1, .var 2, .var 3]), (.mm1, [.var 4, .var 5])]
/-- A column at region `1`, its limb `t` tested. -/
def mkS (t : Nat) : SState := withB [] (withV mkV (vS [48] [] [(.rsp, .ptr 0 16)] [] [] [(aS (.reg .rbx) (.reg .r9), 1, 0), (aS (.reg .rdi) (.reg .r9), 1, 8 * t)]))
def mskS (t : Nat) : Sym := .un .neg .W64 (.ite (.not (.cmp .eq .W64 (.reg .rcx) (.reg .r9))) (.bin .and .W32 (.bin .shr .W64 (.load 1 (8 * t) 8) (.reg .r8)) (.lit 1)) (.lit 0))
def toMk (t j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same mkR ++ [(.r9, aS (.lit 48) (.reg .r9))]
  words := (List.range 6).map fun n ↦ (1, 8 * n, .bin .xor .W64 (.bin .and .W64 (.var n) (mskS t)) (.load 1 (8 * n) 8))
  hp := [(1, [(0, 48)])]
  conds := [(.not (.cmp .eq .W64 (aS (.lit 48) (.reg .r9)) (.lit 9216)), b)]
  more := nrm [] mkV

def toNx (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same [.rbx, .r13, .r12] ++ [(.rax, aS (.reg .rax) (.lit 1)), (.rdx, aS (.lit 48) (.reg .rdx)), (.rcx, aS (.lit 48) (.reg .rcx)), (.r9, .reg .rsi)]
  conds := [(.not (.cmp .eq .W64 (.reg .rsi) (.lit 192)), b)]

end

public section

sym_walk ke0 := run Rows.layerCode jumpTargets [1536] 1530 emS
sym_walk ke1 := run Rows.layerCode jumpTargets [1546] 1536 emS
sym_walk kfd := run Rows.layerCode jumpTargets [1546, 1554, 9954] 1546 fdS
sym_walk ksw := run Rows.layerCode jumpTargets [1574] 1554 swS
sym_walk ksw1 := run Rows.layerCode jumpTargets [1574] 1554 swS1
sym_walk kmk0 := run Rows.layerCode jumpTargets [1574, 1592] 1574 (mkS 0)
sym_walk kmk1 := run Rows.layerCode jumpTargets [1574, 1592] 1574 (mkS 1)
sym_walk kmk2 := run Rows.layerCode jumpTargets [1574, 1592] 1574 (mkS 2)
sym_walk knx := run Rows.layerCode jumpTargets [1536, 1598] 1592 emS

theorem oke0 : ∃ lv, run Rows.layerCode jumpTargets [1536] 1530 emS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toE0].any (·.ok lf)) = true := ⟨_, ke0, by heavy_decide⟩
theorem oke1 : ∃ lv, run Rows.layerCode jumpTargets [1546] 1536 emS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toE1h].any (·.ok lf)) = true := ⟨_, ke1, by heavy_decide⟩
theorem okfd : ∃ lv, run Rows.layerCode jumpTargets [1546, 1554, 9954] 1546 fdS = some lv ∧ lv.all (fun lf ↦ deadLf fdD lf || [toFd 1546 true, toFd 1554 false].any (·.ok lf)) = true := ⟨_, kfd, by heavy_decide⟩
theorem oksw : ∃ lv, run Rows.layerCode jumpTargets [1574] 1554 swS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSw 2].any (·.ok lf)) = true := ⟨_, ksw, by heavy_decide⟩
theorem oksw1 : ∃ lv, run Rows.layerCode jumpTargets [1574] 1554 swS1 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSw 1].any (·.ok lf)) = true := ⟨_, ksw1, by heavy_decide⟩
theorem okmk {t : Nat} (ht : t < 3) : ∃ lv, run Rows.layerCode jumpTargets [1574, 1592] 1574 (mkS t) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toMk t 1574 true, toMk t 1592 false].any (·.ok lf)) = true := by
  match t, ht with
  | 0, _ => exact ⟨_, kmk0, by heavy_decide⟩
  | 1, _ => exact ⟨_, kmk1, by heavy_decide⟩
  | 2, _ => exact ⟨_, kmk2, by heavy_decide⟩
theorem oknx : ∃ lv, run Rows.layerCode jumpTargets [1536, 1598] 1592 emS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toNx 1536 true, toNx 1598 false].any (·.ok lf)) = true := ⟨_, knx, by heavy_decide⟩

end

public section

/-! ## Values -/

theorem colF_word (cols : Nat → Column) (b : Nat) {j : Nat} (hj : j < 6) : colF cols (6 * b + j) = (cw (cols b) j).toNat := by
  unfold colF
  rw [show (6 * b + j) / 6 = b by omega, show (6 * b + j) % 6 = j by omega]

theorem sh4_ap : ∀ r < 192, BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BinOp.apply .mul .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (48 * r) := by decide +kernel
theorem ts8_ap : ∀ r < 192, BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * (r / 64)) := by decide +kernel
theorem bitn_ap : ∀ r < 192, BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 r)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (r % 64) := by decide +kernel

theorem bit_ap (x : BitVec 64) {n : Nat} (hn : n < 64) : CmpOp.apply .bit .W64 x (BitVec.ofNat 64 n) = x.getLsbD n := by
  simp only [CmpOp.apply, low_W64, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

section
variable [Kraken.Labels] {env : Env} {d : DataMem} {q : BitVec 64} {cols : Nat → Column}

omit [Kraken.Labels] in
/-- Word `j` of column `b`. -/
theorem col_word (h : Arr 8 d q 1152 (colF cols)) {b j : Nat} (hb : b < 192) (hj : j < 6) : WordAt d (q + BitVec.ofNat 64 (48 * b) + BitVec.ofNat 64 (8 * j)) 8 (cw (cols b) j).toNat := by
  have := h (6 * b + j) (by omega)
  rwa [colF_word cols b hj, show 8 * (6 * b + j) = 48 * b + 8 * j by omega, ← Prove.add_add_ofNat] at this

theorem col_load (h : Arr 8 env.mem0 q 1152 (colF cols)) {b j i : Nat} (hi : env.regions[i]? = some (q + BitVec.ofNat 64 (48 * b), 48)) (hb : b < 192) (hj : j < 6) : (Sym.load i (8 * j) 8).eval env = cw (cols b) j := by
  rw [ev_loadE]
  exact load_ap hi (col_word h hb hj)

end

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {q : BitVec 64} {cols : Nat → Column} {r p : Nat}

/-- The columns after a stretch that writes no block. -/
theorem Arr.ke {rs : List Reg64} {dr : List (Nat × Nat)} (h : Arr 8 s.data.dmem q 1152 (colF cols)) (he : LEntry c) (R : LRun c lines bl sp' pf' pv σc s.data) (hq : (q, 9216) ∈ bl)
    (K : Ke c rs dr (fun _ ↦ False) (fun _ ↦ False) σc σc s st) : Arr 8 st.data.dmem q 1152 (colF cols) := h.agree fun j hj ↦
  (K.blk he R (bl' := [(q, 9216)]) (fun _ h ↦ List.mem_singleton.mp h ▸ hq) fun _ _ _ _ ↦ ⟨id, id⟩) _ (List.mem_singleton_self _) _ (inRange_of_lt _ (by omega))

/-- **The search for the pivot.** -/
theorem find_run (hp : Placed Rows.layerCode k) (he : LEntry c) (Hs : AtL k c lines bl sp' pf' pv σc 1546 s) (hq : (q, 9216) ∈ bl) (hpv : pivot cols r = some p) (hA : Arr 8 s.data.dmem q 1152 (colF cols))
    (r8 : reg s.data .r8 = BitVec.ofNat 64 (r % 64)) : ∀ n b, b + n = p → r ≤ b → ∀ st, AtL k c lines bl sp' pf' pv σc 1546 st → Ke c fdR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st →
      reg st.data .r11 = BitVec.ofNat 64 b - 1#64 → reg st.data .r10 = q + BitVec.ofNat 64 (48 * b + 8 * (r / 64)) →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 1554 st' ∧ Ke c fdR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st' ∧ reg st'.data .r11 = BitVec.ofNat 64 p) st := by
  obtain ⟨p1, p2, p3, p4⟩ := pivot_spec hpv
  intro n
  induction n with
  | zero | succ n ih => ?_
  all_goals
    intro b hb hrb st H K r11 r10
    have hA' := Arr.ke hA he Hs.run hq K
    have hS : Sub (q, 9216) q 9216 := Sub.refl _
    have hw := col_word hA' (b := b) (j := r / 64) (by omega) (by omega)
    rw [cw_lo (by omega), Prove.add_add_ofNat] at hw
    have r8' := (K.regs .r8 (by simp [fdR])).trans r8
    have cnd : ∀ v, (SBool.not (.cmp .bit .W64 (.var 0) (.reg .r8))).eval (VEnv st.data c.dc [(q + BitVec.ofNat 64 (48 * b + 8 * (r / 64)), 8)] [1] (vals [(cols b).1 (r / 64)])) = v → v = !bitL (cols b).1 r := fun v h ↦ by
      rw [← h, ev_not, ev_cmp, ev_reg, env_reg, r8', ev_var, env_var, bit_ap _ (Nat.mod_lt _ (by decide))]
      rfl
    refine H.goW hp he [(q + BitVec.ofNat 64 (48 * b + 8 * (r / 64)), 8)] (vals [(cols b).1 (r / 64)]) okfd ⟨rfl, trivial⟩ rfl ⟨hS.reg he H.run hq (by decide) (by omega), trivial⟩ (ap_one _ _) trivial
      ⟨by show WordAt _ (_ + 0#64) 8 _; rw [BitVec.add_zero]; exact hw, trivial⟩ ⟨r10.trans (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm, trivial⟩ trivial trivial ⟨?_, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ?_
  · dsimp only
    rw [ev_cmp, ev_reg, env_reg, r11, ev_lit]
    intro h
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at h
    bv_omega
  · refine ⟨fun st' _ W ↦ ?_, fun st' H' W ↦ .done _ ⟨H', K.tf (W.kf (rs := fdR) (by simp [toFd, same, fdR])), ?_⟩, trivial⟩
    · have := cnd _ (W.conds _ (List.mem_singleton_self _))
      rw [show b = p by omega, p1] at this
      cases this
    · rw [W.reg (v := aS (.reg .r11) (.lit 1)) (by simp [toFd]) rfl, aS, ev_bin, ev_reg, env_reg, r11, ev_lit, ProverX64V3Clmul.Trace.add_apply, show b = p by omega]
      exact BitVec.sub_add_cancel _ _
  · dsimp only
    rw [ev_cmp, ev_reg, env_reg, r11, ev_lit]
    intro h
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at h
    bv_omega
  · refine ⟨fun st' H' W ↦ ?_, fun st' _ W ↦ ?_, trivial⟩
    · refine ih (b + 1) (by omega) (by omega) st' H' (K.tf (W.kf (rs := fdR) (by simp [toFd, same, fdR]))) ?_ ?_
      · rw [W.reg (v := aS (.reg .r11) (.lit 1)) (by simp [toFd]) rfl, aS, ev_bin, ev_reg, env_reg, r11, ev_lit, ProverX64V3Clmul.Trace.add_apply, BitVec.ofNat_add]
        bv_omega
      · rw [W.reg (v := aS (.lit 48) (.reg .r10)) (by simp [toFd]) rfl, aS, ev_bin, ev_reg, env_reg, r10, ev_lit, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, Prove.add_add_ofNat]
        congr 2
        omega
    · have := cnd _ (W.conds _ (List.mem_singleton_self _))
      rw [p4 b hrb (by omega)] at this
      cases this

/-- A column that a walk does not write. -/
theorem col_keep {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') (he : LEntry c) (R : LRun c lines bl sp' pf' pv σc st.data) (hq : (q, 9216) ∈ bl) {b : Nat} (hb : b < 192)
    (h : ∀ x ∈ T.hp, ∃ b', b' < 192 ∧ b' ≠ b ∧ env.regions[x.1]? = some (q + BitVec.ofNat 64 (48 * b'), 48)) : ∀ j < 48, st'.data.dmem.get? (q + BitVec.ofNat 64 (48 * b + j)) = st.data.dmem.get? (q + BitVec.ofNat 64 (48 * b + j)) := fun j hj ↦ by
  refine R.block_keep he hq W.lst (inRange_of_lt _ (show _ < 9216 by omega)) id fun ⟨x, hx, b2, n2, hr, hin⟩ ↦ ?_
  obtain ⟨b', h1, h2, h3⟩ := h x hx
  rw [h3] at hr
  cases hr
  exact not_part (o := 48 * b') (k := 48) (by omega) (by omega) (by omega) hin

omit [Host] in
/-- The columns that a walk writes are in the block. -/
theorem col_heap [Kraken.Labels] {env : Env} {T : To} (h : ∀ x ∈ T.hp, ∃ b', b' < 192 ∧ env.regions[x.1]? = some (q + BitVec.ofNat 64 (48 * b'), 48)) {a : BitVec 64} (ha : T.Heap env a) : InRange q 9216 a := by
  obtain ⟨x, hx, b2, n2, hr, hin⟩ := ha
  obtain ⟨b', h1, h3⟩ := h x hx
  rw [h3] at hr
  cases hr
  exact inRange_sub hin (by omega)

/-- **The two columns have changed places.** -/
structure SwAt [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (q : BitVec 64) (cols : Nat → Column) (r p : Nat) (st st' : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc 1574 st'
  ke : Ke c swR [(0, 16), (11472, 11520)] (fun _ ↦ False) (InRange q 9216) σc σc st st'
  r9 : reg st'.data .r9 = 0#64
  arr : Arr 8 st'.data.dmem q 1152 (colF (swapCols cols r p))
  v0 : Lanes (st'.data.zmms.get512 .mm0) [cw (cols p) 0, cw (cols p) 1, cw (cols p) 2, cw (cols p) 3]
  v1 : Lanes (st'.data.zmms.get512 .mm1) [cw (cols p) 4, cw (cols p) 5]

/-- The state after the walk, `i` the region of the pivot's column. -/
theorem sw_out {env : Env} {i : Nat} {st' : MachineState} (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc 1554 st) (hq : (q, 9216) ∈ bl) (hr : r < 192) (hp : p < 192) (hA : Arr 8 st.data.dmem q 1152 (colF cols)) (e0 : env.mem0 = st.data.dmem)
    (er : ∀ r, env.regs r = reg st.data r) (e1 : env.regions[1]? = some (q + BitVec.ofNat 64 (48 * r), 48)) (ei : env.regions[i]? = some (q + BitVec.ofNat 64 (48 * p), 48)) (hi : i = 2 ∨ i = 1 ∧ r = p)
    (H' : AtL k c lines bl sp' pf' pv σc 1574 st') (W : Went k c lines bl sp' pf' pv σc env (toSw i) st st') : SwAt k c lines bl sp' pf' pv σc q cols r p st st' := by
  have hpw : ∀ x ∈ (toSw i).hp, ∃ b', b' < 192 ∧ (b' = r ∨ b' = p) ∧ env.regions[x.1]? = some (q + BitVec.ofNat 64 (48 * b'), 48) := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy := List.mem_range.mp hy
    rcases hi with rfl | ⟨rfl, -⟩
    · match y, hy with
      | 0, _ => exact ⟨r, hr, .inl rfl, e1⟩
      | 1, _ => exact ⟨p, hp, .inr rfl, ei⟩
    · match y, hy with
      | 0, _ => exact ⟨r, hr, .inl rfl, e1⟩
  have lp : ∀ {j}, j < 6 → (Sym.load i (8 * j) 8).eval env = cw (cols p) j := fun hj ↦ col_load (by rw [e0]; exact hA) ei hp hj
  have l1 : ∀ {j}, j < 6 → (Sym.load 1 (8 * j) 8).eval env = cw (cols r) j := fun hj ↦ col_load (by rw [e0]; exact hA) e1 hr hj
  have l := fun (r : RegMm) (ls : List Sym) h ↦ W.lanes (T := toSw i) (rg := []) rfl (r := r) (ls := ls) h
  refine ⟨H', W.kd (rs := swR) rfl (by simp [toSw, same, swR]) (fun _ h ↦ h) (fun _ h ↦ col_heap (fun x hx ↦ (hpw x hx).imp fun _ h ↦ ⟨h.1, h.2.2⟩) h) er, W.reg (v := .lit 0) (by simp [toSw]) rfl, ?_, ?_, ?_⟩
  · refine Arr.cols (m := 192) (n := 192) hA fun b hb ↦ ?_
    by_cases b1 : b = r
    · subst b1
      refine .inr fun j hj ↦ ?_
      rw [show swapCols cols b p b = cols p from ite_eq_left rfl]
      exact W.hw (r := 1) (v := .load i (8 * j) 8) (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self ..⟩) e1 (lp hj)
    by_cases b2 : b = p
    · subst b2
      refine .inr fun j hj ↦ ?_
      rw [show swapCols cols r b b = cols r from (ite_eq_right b1).trans (ite_eq_left rfl)]
      exact W.hw (r := i) (v := .load 1 (8 * j) 8) (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩) ei (l1 hj)
    · exact .inl ⟨hb, (ite_eq_right b1).trans (ite_eq_right b2), col_keep W he H.run hq hb fun x hx ↦ (hpw x hx).imp fun b' h ↦ ⟨h.1, fun e ↦ h.2.1.elim (fun h ↦ b1 (e ▸ h)) fun h ↦ b2 (e ▸ h), h.2.2⟩⟩
  · have := l .mm0 ((w6 i).take 4) (by simp)
    rw [show ((w6 i).take 4).map (·.eval env) = [cw (cols p) 0, cw (cols p) 1, cw (cols p) 2, cw (cols p) 3] from ?_] at this
    · exact this
    · show [_, _, _, _] = _
      beta_reduce
      rw [lp (j := 0) (by decide), lp (j := 1) (by decide), lp (j := 2) (by decide), lp (j := 3) (by decide)]
  · have := l .mm1 ((w6 i).drop 4) (by simp)
    rw [show ((w6 i).drop 4).map (·.eval env) = [cw (cols p) 4, cw (cols p) 5] from ?_] at this
    · exact this
    · show [_, _] = _
      beta_reduce
      rw [lp (j := 4) (by decide), lp (j := 5) (by decide)]

omit [Host] in
/-- The frame's place where the code keeps the column is a multiple of `32`. -/
theorem al32_ok [Kraken.Labels] (he : LEntry c) {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} : ((alignFactAt 0 11472 32).1.eval (VEnv m c.dc rs ro vs)).toNat < (alignFactAt 0 11472 32).2 := by
  refine Round.align_eval (o := 11472) (k := 5) (b := c.l) (sz := 74480) rfl rfl (by decide) ?_
  have h := he.l_ok
  have : (c.l + BitVec.ofNat 64 11472).toNat = c.l.toNat + 11472 := by
    have := (rspOf c.m0).isLt
    exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  rw [this]
  omega

/-- **The change of the two columns.** -/
theorem swap_run (hp : Placed Rows.layerCode k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc 1554 st) (hq : (q, 9216) ∈ bl) (hrp : r ≤ p) (hp1 : p < 192) (hA : Arr 8 st.data.dmem q 1152 (colF cols)) (rbx : reg st.data .rbx = q)
    (r9 : reg st.data .r9 = BitVec.ofNat 64 r) (r11 : reg st.data .r11 = BitVec.ofNat 64 p) : Eventually (step1 Host.exe) (SwAt k c lines bl sp' pf' pv σc q cols r p st) st := by
  have hS : Sub (q, 9216) q 9216 := Sub.refl _
  have hnw : q.toNat + 9216 ≤ 2 ^ 64 := (H.run.block_reg he hq).2.2.1
  have g : ∀ {x : Reg64} {b : Nat} {rs}, b < 192 → reg st.data x = BitVec.ofNat 64 b → (aS (.reg .rbx) (sh4 x)).eval (VEnv st.data c.dc rs [] fun _ ↦ 0) = q + BitVec.ofNat 64 (48 * b) + BitVec.ofInt 64 0 := fun hb hx ↦ by
    unfold aS sh4 aS
    rw [ev_bin, ev_bin, ev_bin, ev_bin, ev_reg, ev_reg, env_reg, env_reg, rbx, hx, ev_lit, ev_lit, sh4_ap _ hb, ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have heap : ∀ {T : To} {env : Env}, (∀ x ∈ T.hp, ∃ b', b' < 192 ∧ env.regions[x.1]? = some (q + BitVec.ofNat 64 (48 * b'), 48)) → ∀ a, T.Heap env a → Ours c bl a := fun h a ha ↦ .inr ⟨_, hq, col_heap h ha⟩
  by_cases e : r = p
  · subst e
    refine H.goW hp he [(q + BitVec.ofNat 64 (48 * r), 48)] (fun _ ↦ 0) oksw1 ⟨rfl, trivial⟩ rfl ⟨hS.reg he H.run hq (by decide) (by omega), trivial⟩ (ap_one _ _) trivial trivial ⟨g hp1 r9, g hp1 r11, trivial⟩ trivial ⟨al32_ok he, trivial⟩ trivial
      ⟨heap fun x hx ↦ ⟨r, hp1, ?_⟩, trivial⟩ ⟨fun st' H' W ↦ .done _ (sw_out (i := 1) he H hq hp1 hp1 hA rfl (fun _ ↦ rfl) rfl rfl (.inr ⟨rfl, rfl⟩) H' W), trivial⟩
    obtain rfl := List.mem_singleton.mp hx
    rfl
  · have ap : Apart (q + BitVec.ofNat 64 (48 * r)) 48 (q + BitVec.ofNat 64 (48 * p)) 48 := by
      unfold Apart
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    refine H.goW hp he [(q + BitVec.ofNat 64 (48 * r), 48), (q + BitVec.ofNat 64 (48 * p), 48)] (fun _ ↦ 0) oksw ⟨rfl, rfl, trivial⟩ rfl ⟨hS.reg he H.run hq (by decide) (by omega), hS.reg he H.run hq (by decide) (by omega), trivial⟩ ?_ trivial trivial
      ⟨g (by omega) r9, g hp1 r11, trivial⟩ trivial ⟨al32_ok he, trivial⟩ trivial ⟨heap fun x hx ↦ ?_, trivial⟩ ⟨fun st' H' W ↦ .done _ (sw_out (i := 2) he H hq (by omega) hp1 hA rfl (fun _ ↦ rfl) rfl rfl (.inl rfl) H' W), trivial⟩
    · intro i j a b hi hj hij _
      match i, j, hi, hj with
      | 0, 0, _, _ => exact absurd rfl hij
      | 1, 1, _, _ => exact absurd rfl hij
      | 0, 1, hi, hj => cases hi; cases hj; exact ap
      | 1, 0, hi, hj => cases hi; cases hj; exact ap.symm
      | _ + 2, _, hi, _ => cases hi
      | _, _ + 2, _, hj => cases hj
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨r, by omega, rfl⟩
      · obtain rfl := List.mem_singleton.mp hx
        exact ⟨p, hp1, rfl⟩

/-- The mask of column `j`. -/
theorem msk_ap {env : Env} {t j : Nat} {x : BitVec 64} (hx : (Sym.load 1 (8 * t) 8).eval env = x) (rcx : env.regs .rcx = BitVec.ofNat 64 (48 * r)) (r9 : env.regs .r9 = BitVec.ofNat 64 (48 * j)) (r8 : env.regs .r8 = BitVec.ofNat 64 (r % 64))
    (hr : r < 192) (hj : j < 192) : (mskS t).eval env = 0#64 - ((x >>> (r % 64)) &&& if j ≠ r then 1#64 else 0#64) := by
  unfold mskS
  rw [ev_un, ev_ite, ev_not, ev_cmp, ev_reg, ev_reg, rcx, r9, ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega), ev_bin, ev_bin, hx, ev_reg, r8, Lin.shr_apply _ (Nat.mod_lt _ (by decide)), ev_lit, ev_lit, Lin.and32_apply _ (by decide)]
  have hn : ∀ y : BitVec 64, UnOp.apply .neg .W64 y = 0#64 - y := fun y ↦ by simp only [UnOp.apply, low_W64, ext_W64, BitVec.zero_sub]
  rw [hn]
  by_cases e : j = r
  · subst e; simp
  · rw [ite_eq_left (show j ≠ r from e), decide_eq_false (by omega)]
    rfl

/-- The pivot's column in `ymm0` and `xmm1`. -/
structure PvV (x : Column) (d : MachineData) : Prop where
  v0 : Lanes (d.zmms.get512 .mm0) [cw x 0, cw x 1, cw x 2, cw x 3]
  v1 : Lanes (d.zmms.get512 .mm1) [cw x 4, cw x 5]

/-- **The pass over the columns.** -/
theorem mask_run (hp : Placed Rows.layerCode k) (he : LEntry c) (hq : (q, 9216) ∈ bl) (hr : r < 192) (rbx : reg s.data .rbx = q) (rdi : reg s.data .rdi = q + BitVec.ofNat 64 (8 * (r / 64))) (r8 : reg s.data .r8 = BitVec.ofNat 64 (r % 64))
    (rcx : reg s.data .rcx = BitVec.ofNat 64 (48 * r)) : ∀ m j, m + 1 + j = 192 → ∀ st, AtL k c lines bl sp' pf' pv σc 1574 st → Ke c mkR [(0, 16)] (fun _ ↦ False) (InRange q 9216) σc σc s st → reg st.data .r9 = BitVec.ofNat 64 (48 * j) →
      PvV (cols r) st.data → Arr 8 st.data.dmem q 1152 (colF (mixE cols r j)) →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 1592 st' ∧ Ke c mkR [(0, 16)] (fun _ ↦ False) (InRange q 9216) σc σc s st' ∧ Arr 8 st'.data.dmem q 1152 (colF (eliminate cols r))) st := by
  have hS : Sub (q, 9216) q 9216 := Sub.refl _
  have turn : ∀ j < 192, ∀ st, AtL k c lines bl sp' pf' pv σc 1574 st → Ke c mkR [(0, 16)] (fun _ ↦ False) (InRange q 9216) σc σc s st → reg st.data .r9 = BitVec.ofNat 64 (48 * j) →
      PvV (cols r) st.data → Arr 8 st.data.dmem q 1152 (colF (mixE cols r j)) → Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc (if j + 1 = 192 then 1592 else 1574) st' ∧
        Ke c mkR [(0, 16)] (fun _ ↦ False) (InRange q 9216) σc σc s st' ∧ reg st'.data .r9 = BitVec.ofNat 64 (48 * (j + 1)) ∧ PvV (cols r) st'.data ∧ Arr 8 st'.data.dmem q 1152 (colF (mixE cols r (j + 1)))) st := by
    intro j hj st H K r9 V hA
    have kr := fun (x : Reg64) (h : x ∈ mkR) ↦ K.regs x h
    have hq1 : ∀ {i b}, ∀ x ∈ (toMk (r / 64) i b).hp, ∃ b', b' < 192 ∧ b' = j ∧ (VEnv st.data c.dc [(q + BitVec.ofNat 64 (48 * j), 48)] [] (vals [cw (cols r) 0, cw (cols r) 1, cw (cols r) 2, cw (cols r) 3, cw (cols r) 4, cw (cols r) 5])).regions[x.1]? =
        some (q + BitVec.ofNat 64 (48 * b'), 48) := fun x hx ↦ by
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨j, hj, rfl, rfl⟩
    have heap : ∀ {i b}, ∀ a, (toMk (r / 64) i b).Heap (VEnv st.data c.dc [(q + BitVec.ofNat 64 (48 * j), 48)] [] (vals [cw (cols r) 0, cw (cols r) 1, cw (cols r) 2, cw (cols r) 3, cw (cols r) 4, cw (cols r) 5])) a → InRange q 9216 a :=
      fun a ha ↦ col_heap (fun x hx ↦ (hq1 x hx).imp fun _ h ↦ ⟨h.1, h.2.2⟩) ha
    have key : ∀ (i : Nat) (b : Bool) st', i = (if j + 1 = 192 then 1592 else 1574) → AtL k c lines bl sp' pf' pv σc i st' →
        Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc [(q + BitVec.ofNat 64 (48 * j), 48)] [] (vals [cw (cols r) 0, cw (cols r) 1, cw (cols r) 2, cw (cols r) 3, cw (cols r) 4, cw (cols r) 5])) (toMk (r / 64) i b) st st' →
        AtL k c lines bl sp' pf' pv σc (if j + 1 = 192 then 1592 else 1574) st' ∧ Ke c mkR [(0, 16)] (fun _ ↦ False) (InRange q 9216) σc σc s st' ∧ reg st'.data .r9 = BitVec.ofNat 64 (48 * (j + 1)) ∧ PvV (cols r) st'.data ∧
          Arr 8 st'.data.dmem q 1152 (colF (mixE cols r (j + 1))) := fun i b st' hi H' W ↦ by
      refine ⟨hi ▸ H', K.tt (W.kd (rs := mkR) rfl (by simp [toMk, same, mkR]) (fun _ h ↦ h) heap), W.reg (v := aS (.lit 48) (.reg .r9)) (by simp [toMk]) (by unfold aS; ev [r9]; congr 1; omega),
        ⟨W.lanes (T := toMk (r / 64) i b) (rg := []) rfl (ls := [.var 0, .var 1, .var 2, .var 3]) (by simp [mkV]), W.lanes (T := toMk (r / 64) i b) (rg := []) rfl (ls := [.var 4, .var 5]) (by simp [mkV])⟩, ?_⟩
      refine Arr.cols (m := 192) (n := 192) hA fun b' hb ↦ ?_
      by_cases e : b' = j
      · subst e
        refine .inr fun n hn ↦ W.hw (r := 1) (v := .bin .xor .W64 (.bin .and .W64 (.var n) (mskS (r / 64))) (.load 1 (8 * n) 8)) (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩) rfl ?_
        have ld : ∀ {n}, n < 6 → (Sym.load 1 (8 * n) 8).eval (VEnv st.data c.dc [(q + BitVec.ofNat 64 (48 * b'), 48)] [] (vals [cw (cols r) 0, cw (cols r) 1, cw (cols r) 2, cw (cols r) 3, cw (cols r) 4, cw (cols r) 5])) = cw (cols b') n := fun hn ↦ by
          have := col_load (env := VEnv st.data c.dc [(q + BitVec.ofNat 64 (48 * b'), 48)] [] (vals [cw (cols r) 0, cw (cols r) 1, cw (cols r) 2, cw (cols r) 3, cw (cols r) 4, cw (cols r) 5])) (i := 1) hA rfl hb hn
          rw [this]
          unfold mixE
          rw [ite_eq_right (Nat.lt_irrefl _)]
        have hv : vals [cw (cols r) 0, cw (cols r) 1, cw (cols r) 2, cw (cols r) 3, cw (cols r) 4, cw (cols r) 5] n = cw (cols r) n := by
          match n, hn with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl
          | 3, _ => rfl
          | 4, _ => rfl
          | 5, _ => rfl
        rw [show mixE cols r (b' + 1) b' = eliminate cols r b' from ite_eq_left (Nat.lt_succ_self _), cw_eliminate, ev_bin, xor_ap, ev_bin, Lin.and_apply, ld hn, ev_var, env_var, hv,
          msk_ap (ld (n := r / 64) (by omega)) ((kr .rcx (by simp [mkR])).trans rcx) r9 ((kr .r8 (by simp [mkR])).trans r8) hr hb, cw_lo (c := cols b') (k := r / 64) (by omega), BitVec.xor_comm]
      · refine .inl ⟨hb, ?_, col_keep W he H.run hq hb fun x hx ↦ (hq1 x hx).imp fun b2 h ↦ ⟨h.1, fun e' ↦ e (e' ▸ h.2.1), h.2.2⟩⟩
        unfold mixE
        by_cases h1 : b' < j
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
    have cnd : ∀ v, (SBool.not (.cmp .eq .W64 (aS (.lit 48) (.reg .r9)) (.lit 9216))).eval (VEnv st.data c.dc [(q + BitVec.ofNat 64 (48 * j), 48)] [] (vals [cw (cols r) 0, cw (cols r) 1, cw (cols r) 2, cw (cols r) 3, cw (cols r) 4, cw (cols r) 5])) = v →
        v = !decide (j + 1 = 192) := fun v h ↦ by
      rw [← h]
      unfold aS
      ev [r9]
      congr 1
      exact decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    refine H.goW hp he [(q + BitVec.ofNat 64 (48 * j), 48)] (vals [cw (cols r) 0, cw (cols r) 1, cw (cols r) 2, cw (cols r) 3, cw (cols r) 4, cw (cols r) 5]) (okmk (t := r / 64) (by omega)) ⟨rfl, trivial⟩ rfl ⟨hS.reg he H.run hq (by decide) (by omega), trivial⟩
      (ap_one _ _) trivial trivial ⟨?_, ?_, trivial⟩ ⟨V.v0, V.v1, trivial⟩ trivial trivial ⟨fun a ha ↦ .inr ⟨_, hq, heap a ha⟩, fun a ha ↦ .inr ⟨_, hq, heap a ha⟩, trivial⟩ ⟨fun st' H' W ↦ .done _ (key 1574 true st' ?_ H' W), fun st' H' W ↦ .done _ (key 1592 false st' ?_ H' W), trivial⟩
    · dsimp only
      unfold aS
      rw [ev_bin, ev_reg, ev_reg, env_reg, env_reg, (kr .rbx (by simp [mkR])).trans rbx, r9, ProverX64V3Clmul.Trace.add_apply]
      exact (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
    · dsimp only
      unfold aS
      rw [ev_bin, ev_reg, ev_reg, env_reg, env_reg, (kr .rdi (by simp [mkR])).trans rdi, r9, ProverX64V3Clmul.Trace.add_apply, Prove.add_add_ofNat, Nat.add_comm, ← Prove.add_add_ofNat]
      exact congrArg _ (BitVec.ofInt_natCast 64 (8 * (r / 64))).symm
    · have := cnd _ (W.conds _ (List.mem_singleton_self _))
      simp at this
      rw [ite_eq_right (by omega)]
    · have := cnd _ (W.conds _ (List.mem_singleton_self _))
      simp at this
      rw [ite_eq_left (by omega)]
  intro m
  induction m with
  | zero =>
    intro j hj st H K r9 V hA
    obtain rfl : j = 191 := by omega
    refine (turn 191 (by decide) st H K r9 V hA).mono fun st' ⟨h1, h2, _, _, h5⟩ ↦ ⟨h1, h2, h5.congr fun i hi ↦ ?_⟩
    unfold colF
    rw [mixE_all cols r (by omega)]
  | succ m ih =>
    intro j hj st H K r9 V hA
    refine (turn j (by omega) st H K r9 V hA).bind fun st' ⟨h1, h2, h3, h4, h5⟩ ↦ ?_
    rw [ite_eq_right (by omega)] at h1
    exact ih (j + 1) (by omega) st' h1 h2 h3 h4 h5

/-- **At `j` with the rows below `r` eliminated.** -/
structure ElAt [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (q : BitVec 64) (cs : Nat → Nat → Column) (s : MachineState) (j r : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc j st
  ke : Ke c [.rbx, .r13] [(0, 16), (11472, 11520)] (fun _ ↦ False) (InRange q 9216) σc σc s st
  rbx : reg st.data .rbx = q
  rax : reg st.data .rax = BitVec.ofNat 64 r - 1#64
  r9 : reg st.data .r9 = BitVec.ofNat 64 r
  rcx : reg st.data .rcx = BitVec.ofNat 64 (48 * r)
  rdx : reg st.data .rdx = q + BitVec.ofNat 64 (48 * r)
  r12 : reg st.data .r12 = 9223372036854775808#64
  arr : Arr 8 st.data.dmem q 1152 (colF (cs r))

/-- **One row.** -/
theorem row_run (hp : Placed Rows.layerCode k) (he : LEntry c) (hq : (q, 9216) ∈ bl) {cs : Nat → Nat → Column} (hr : r < 192) (hpv : pivot (cs r) r = some p) (hcs : cs (r + 1) = eliminate (swapCols (cs r) r p) r)
    (P : ElAt k c lines bl sp' pf' pv σc q cs s 1536 r st) : Eventually (step1 Host.exe) (ElAt k c lines bl sp' pf' pv σc q cs s (if r + 1 = 192 then 1598 else 1536) (r + 1)) st := by
  obtain ⟨-, p2, p3, -⟩ := pivot_spec hpv
  refine P.at_.goW hp he [] (fun _ ↦ 0) oke1 trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
  have ts : ∀ {x : Reg64} {y : BitVec 64} {rs ro vs}, reg st.data x = y → (aS (.reg x) tS8).eval (VEnv st.data c.dc rs ro vs) = y + BitVec.ofNat 64 (8 * (r / 64)) := fun hx ↦ by
    unfold aS tS8
    rw [ev_bin, ev_bin, ev_bin, ev_reg, ev_reg, env_reg, env_reg, hx, P.r9, ev_lit, ev_lit, ts8_ap r hr, ProverX64V3Clmul.Trace.add_apply]
  have K1 := W1.kf (rs := [.rbx, .r13, .rax, .rcx, .rdx, .r12, .r9]) (by simp [toE1h, same])
  have A1 := Arr.ke P.arr he P.at_.run hq K1
  have r8₁ : reg st1.data .r8 = BitVec.ofNat 64 (r % 64) := W1.reg (v := .bin .and .W32 (.un .trunc .W32 (.reg .r9)) (.lit 63)) (by simp [toE1h]) (by rw [ev_bin, ev_un, ev_reg, env_reg, P.r9, ev_lit]; exact bitn_ap r hr)
  have rdi₁ : reg st1.data .rdi = q + BitVec.ofNat 64 (8 * (r / 64)) := W1.reg (v := aS (.reg .rbx) tS8) (by simp [toE1h]) (ts P.rbx)
  have rsi₁ : reg st1.data .rsi = BitVec.ofNat 64 (r + 1) := W1.reg (v := aS (.reg .r9) (.lit 1)) (by simp [toE1h]) (by unfold aS; ev [P.r9])
  refine (find_run hp he H1 hq hpv A1 r8₁ (p - r) r (by omega) (Nat.le_refl _) st1 H1 ((Ke.refl he H1 _)) ((W1.reg (v := .reg .rax) (by simp [toE1h]) rfl).trans P.rax)
    ((W1.reg (v := aS (.reg .rdx) tS8) (by simp [toE1h]) (ts P.rdx)).trans (Prove.add_add_ofNat _ _ _))).bind fun st2 ⟨H2, K2, r11⟩ ↦ ?_
  have g1 : ∀ x ∈ [Reg64.rbx, .r13, .rax, .rcx, .rdx, .r12, .r9], reg st1.data x = reg st.data x := K1.regs
  have g2 : ∀ x ∈ fdR, reg st2.data x = reg st1.data x := K2.regs
  refine (swap_run hp he H2 hq p2 p3 (Arr.ke A1 he H1.run hq K2) ((g2 .rbx (by simp [fdR])).trans ((g1 .rbx (by simp)).trans P.rbx)) ((g2 .r9 (by simp [fdR])).trans ((g1 .r9 (by simp)).trans P.r9)) r11).bind fun st3 S3 ↦ ?_
  have g3 : ∀ x ∈ swR, reg st3.data x = reg st2.data x := S3.ke.regs
  have e : swapCols (cs r) r p r = cs r p := ite_eq_left rfl
  refine (mask_run hp he hq (cols := swapCols (cs r) r p) hr ((g3 .rbx (by simp [swR])).trans ((g2 .rbx (by simp [fdR])).trans ((g1 .rbx (by simp)).trans P.rbx))) ((g3 .rdi (by simp [swR])).trans ((g2 .rdi (by simp [fdR])).trans rdi₁))
    ((g3 .r8 (by simp [swR])).trans ((g2 .r8 (by simp [fdR])).trans r8₁)) ((g3 .rcx (by simp [swR])).trans ((g2 .rcx (by simp [fdR])).trans ((g1 .rcx (by simp)).trans P.rcx))) 191 0 (by decide) st3 S3.at_
    ((Ke.refl he S3.at_ _).mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h.elim) S3.r9 ⟨by rw [e]; exact S3.v0, by rw [e]; exact S3.v1⟩ (by rw [mixE_zero]; exact S3.arr)).bind fun st4 ⟨H4, K4, A4⟩ ↦ ?_
  have g4 : ∀ x ∈ mkR, reg st4.data x = reg st3.data x := K4.regs
  rw [← hcs] at A4
  have rsi₄ : reg st4.data .rsi = BitVec.ofNat 64 (r + 1) := (g4 .rsi (by simp [mkR])).trans ((g3 .rsi (by simp [swR])).trans ((g2 .rsi (by simp [fdR])).trans rsi₁))
  have g := fun (x : Reg64) (h1 : x ∈ mkR) (h2 : x ∈ swR) (h3 : x ∈ fdR) (h4 : x ∈ [Reg64.rbx, .r13, .rax, .rcx, .rdx, .r12, .r9]) ↦ (g4 x h1).trans ((g3 x h2).trans ((g2 x h3).trans (g1 x h4)))
  have K : Ke c [.rbx, .r13] [(0, 16), (11472, 11520)] (fun _ ↦ False) (InRange q 9216) σc σc s st4 := by
    have m : ∀ {rs : List Reg64} {a b : MachineState}, (∀ x ∈ [Reg64.rbx, .r13], x ∈ rs) → Ke c rs [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc a b → Ke c [.rbx, .r13] [(0, 16), (11472, 11520)] (fun _ ↦ False) (InRange q 9216) σc σc a b :=
      fun h K ↦ K.mono h (fun _ h ↦ List.mem_cons.mpr (.inl (List.mem_singleton.mp h))) (fun _ h ↦ h) fun _ h ↦ h.elim
    exact (((P.ke.tt (m (by simp) K1)).tt (m (by simp [fdR]) K2)).tt (S3.ke.mono (by simp [swR]) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h)).tt (K4.mono (by simp [mkR]) (fun _ h ↦ List.mem_cons.mpr (.inl (List.mem_singleton.mp h))) (fun _ h ↦ h) fun _ h ↦ h)
  refine H4.goW hp he [] (fun _ ↦ 0) oknx trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, ours0 rfl, trivial⟩ ?_
  have out : ∀ (i : Nat) (b : Bool) st', i = (if r + 1 = 192 then 1598 else 1536) → AtL k c lines bl sp' pf' pv σc i st' → Went k c lines bl sp' pf' pv σc (VEnv st4.data c.dc [] [] fun _ ↦ 0) (toNx i b) st4 st' →
      ElAt k c lines bl sp' pf' pv σc q cs s (if r + 1 = 192 then 1598 else 1536) (r + 1) st' := fun i b st' hi H' W ↦ by
    have K5 := W.kf (rs := [.rbx, .r13]) (by simp [toNx, same])
    refine ⟨hi ▸ H', K.tt (K5.mono (fun _ h ↦ h) (fun _ h ↦ List.mem_cons.mpr (.inl (List.mem_singleton.mp h))) (fun _ h ↦ h) fun _ h ↦ h.elim), (K5.regs .rbx (by simp)).trans ((g .rbx (by simp [mkR]) (by simp [swR]) (by simp [fdR]) (by simp)).trans P.rbx), ?_,
      W.reg (v := .reg .rsi) (by simp [toNx]) rsi₄, ?_, ?_, W.sam ((g .r12 (by simp [mkR]) (by simp [swR]) (by simp [fdR]) (by simp)).trans P.r12) (by simp [toNx, same]), Arr.ke A4 he H4.run hq K5⟩
    · refine W.reg (v := aS (.reg .rax) (.lit 1)) (by simp [toNx]) ?_
      rw [aS, ev_bin, ev_reg, env_reg, (g .rax (by simp [mkR]) (by simp [swR]) (by simp [fdR]) (by simp)).trans P.rax, ev_lit, ProverX64V3Clmul.Trace.add_apply, BitVec.ofNat_add]
      bv_omega
    · refine W.reg (v := aS (.lit 48) (.reg .rcx)) (by simp [toNx]) ?_
      unfold aS
      ev [(g .rcx (by simp [mkR]) (by simp [swR]) (by simp [fdR]) (by simp)).trans P.rcx]
      congr 1
      omega
    · refine W.reg (v := aS (.lit 48) (.reg .rdx)) (by simp [toNx]) ?_
      rw [aS, ev_bin, ev_reg, env_reg, (g .rdx (by simp [mkR]) (by simp [swR]) (by simp [fdR]) (by simp)).trans P.rdx, ev_lit, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, Prove.add_add_ofNat]
      rfl
  have cnd : ∀ v, (SBool.not (.cmp .eq .W64 (.reg .rsi) (.lit 192))).eval (VEnv st4.data c.dc [] [] fun _ ↦ 0) = v → v = !decide (r + 1 = 192) := fun v h ↦ by
    rw [← h]
    ev [rsi₄]
  refine ⟨fun st' H' W ↦ .done _ (out 1536 true st' ?_ H' W), fun st' H' W ↦ .done _ (out 1598 false st' ?_ H' W), trivial⟩
  · have := cnd _ (W.conds _ (List.mem_singleton_self _))
    simp at this
    rw [ite_eq_right (by omega)]
  · have := cnd _ (W.conds _ (List.mem_singleton_self _))
    simp at this
    rw [ite_eq_left (by omega)]

/-- **The elimination.** -/
theorem elim_run (hp : Placed Rows.layerCode k) (he : LEntry c) (hq : (q, 9216) ∈ bl) {cs : Nat → Nat → Column} (hcs : ∀ r < 192, ∃ p, pivot (cs r) r = some p ∧ cs (r + 1) = eliminate (swapCols (cs r) r p) r)
    (H : AtL k c lines bl sp' pf' pv σc 1530 s) (rbx : reg s.data .rbx = q) (hA : Arr 8 s.data.dmem q 1152 (colF (cs 0))) : Eventually (step1 Host.exe) (ElAt k c lines bl sp' pf' pv σc q cs s 1598 192) s := by
  refine H.goW hp he [] (fun _ ↦ 0) oke0 trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
  have K1 := W1.kf (rs := [.rbx, .r13]) (by simp [toE0, same])
  have P0 : ElAt k c lines bl sp' pf' pv σc q cs s 1536 0 st1 := ⟨H1, K1.mono (fun _ h ↦ h) (fun _ h ↦ List.mem_cons.mpr (.inl (List.mem_singleton.mp h))) (fun _ h ↦ h) fun _ h ↦ h.elim, (K1.regs .rbx (by simp)).trans rbx,
    W1.reg (v := .lit 18446744073709551615) (by simp [toE0]) rfl, W1.reg (v := .lit 0) (by simp [toE0]) rfl, W1.reg (v := .lit 0) (by simp [toE0]) rfl, (W1.reg (v := .reg .rbx) (by simp [toE0]) rbx).trans (BitVec.add_zero _).symm,
    W1.reg (v := .lit 9223372036854775808) (by simp [toE0]) rfl, Arr.ke hA he H.run hq K1⟩
  have loop : ∀ m r, m + 1 + r = 192 → ∀ st, ElAt k c lines bl sp' pf' pv σc q cs s 1536 r st → Eventually (step1 Host.exe) (ElAt k c lines bl sp' pf' pv σc q cs s 1598 192) st := by
    intro m
    induction m with
    | zero =>
      intro r hr st P
      obtain rfl : r = 191 := by omega
      obtain ⟨p, h1, h2⟩ := hcs 191 (by decide)
      exact row_run hp he hq (by decide) h1 h2 P
    | succ m ih =>
      intro r hr st P
      obtain ⟨p, h1, h2⟩ := hcs r (by omega)
      refine (row_run hp he hq (by omega) h1 h2 P).bind fun st' P' ↦ ?_
      rw [ite_eq_right (by omega)] at P'
      exact ih (r + 1) (by omega) st' P'
  exact loop 191 0 (by decide) st1 P0

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.elim_run
