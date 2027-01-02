module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupDigits
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupDigits
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: where a group's buckets start (x86-64)

- `counts_run`: from directive `406` to `421`: `starts` has at `v + 1` the number of positions with digit `v`;
- `sums_run`: from `421` to `436`: the sums of the counts, `startsOf`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Callees (startsOf)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (keccakBits)

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

/-- The address of a word of two bytes: `b + 2 v`. -/
def slS (b : Reg64) (v : Sym) : Sym := .bin .add .W64 (.reg b) (.bin .mul .W64 v (.lit 2))

/-- What the loops over the digits keep. -/
def cnR : List Reg64 := [.rsi, .r13, .r14, .r15, .rbx]
/-- The digit `var 0` at region `1`, its count `var 1` at region `2`. `o`: RAX's offset from the digit's word. -/
def cnS (o : Int) : SState := withB [] (withV [] (vS [8, 2] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .var 0⟩, ⟨2, 0, 2, .var 1⟩] [] [(.bin .add .W64 (.reg .r13) (.reg .rax), 1, o), (slS .rsi (.var 0), 2, -2)]))
def cnV : Sym := .bin .add .W16 (.un (.bytes 0 2) .W64 (.var 1)) (.lit 1)
def cnDead : List (SBool × Bool) := [(.and (.not (.cmp .ult .W64 (.bin .add .W64 (.var 0) (.lit 1)) (.lit 256))) (.not (.cmp .eq .W64 (.bin .add .W64 (.var 0) (.lit 1)) (.lit 256))), true)]
def toCa : To where
  stop := .at 413
  regs := same (.rax :: cnR)
  hp := [(2, [(0, 2)])]
  more := wrote [(2, 0, 2, cnV)]
def toCb (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same cnR ++ [(.rax, .bin .add .W64 (.lit 16) (.reg .rax))]
  hp := [(2, [(0, 2)])]
  conds := [(.not (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .rax)) (.lit 12808)), b)]
  more := wrote [(2, 0, 2, cnV)]

/-- The first start. -/
def sm0 : SState := withB [] (withV [] (vS [2] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 2, .var 0⟩] [] [(.reg .rsi, 1, 0)]))
def toSm0 : To where
  stop := .at 424
  regs := same cnR ++ [(.rax, .un (.zext .W16) .W32 (.un (.bytes 0 2) .W64 (.var 0))), (.rcx, .lit 0)]

/-- Four sums. -/
def smS : SState := withB [] (withV [] (vS [8] [] [(.rsp, .ptr 0 16)] [] [] [(slS .r15 (.reg .rcx), 1, 6)]))
/-- RAX after `j` sums. -/
def smV : Nat → Sym
  | 0 => .reg .rax
  | j + 1 => .bin .merge .W16 (smV j) (.bin .add .W16 (.load 1 (2 * j) 2) (smV j))
def toSm (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same cnR ++ [(.rcx, .bin .add .W64 (.lit 4) (.reg .rcx)), (.rax, smV 4)]
  hp := [(1, [(0, 8)])]
  conds := [(.not (.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.reg .rcx)) (.lit 256)), b)]
  more := wrote [(1, 0, 2, .un .trunc .W16 (smV 1)), (1, 2, 2, .un .trunc .W16 (smV 2)), (1, 4, 2, .un .trunc .W16 (smV 3)), (1, 6, 2, .un .trunc .W16 (smV 4))]

end

public section

sym_walk kcnA := run Rows.layerCode jumpTargets [413, 9364] 406 (cnS 8)
sym_walk kcnB := run Rows.layerCode jumpTargets [406, 421, 9364] 413 (cnS 0)
sym_walk ksm0 := run Rows.layerCode jumpTargets [424] 421 sm0
sym_walk ksm := run Rows.layerCode jumpTargets [424, 436] 424 smS

theorem okcnA : ∃ lv, run Rows.layerCode jumpTargets [413, 9364] 406 (cnS 8) = some lv ∧ lv.all (fun lf ↦ deadLf cnDead lf || [toCa].any (·.ok lf)) = true := ⟨_, kcnA, by heavy_decide⟩
theorem okcnB : ∃ lv, run Rows.layerCode jumpTargets [406, 421, 9364] 413 (cnS 0) = some lv ∧ lv.all (fun lf ↦ deadLf cnDead lf || [toCb 406 true, toCb 421 false].any (·.ok lf)) = true := ⟨_, kcnB, by heavy_decide⟩
theorem oksm0 : ∃ lv, run Rows.layerCode jumpTargets [424] 421 sm0 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSm0].any (·.ok lf)) = true := ⟨_, ksm0, by heavy_decide⟩
theorem oksm : ∃ lv, run Rows.layerCode jumpTargets [424, 436] 424 smS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSm 424 true, toSm 436 false].any (·.ok lf)) = true := ⟨_, ksm, by heavy_decide⟩

/-! ## Values of sixteen bits -/

/-- A count and one. -/
theorem inc_ap {x : Nat} (h : x < 65535) : BinOp.apply .add .W16 (UnOp.apply (.bytes 0 2) .W64 (BitVec.ofNat 64 x)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, Sym.bytesOf, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add, Width.bits]
  omega

theorem z16_ap {x : Nat} (h : x < 65536) : UnOp.apply (.zext .W16) .W32 (UnOp.apply (.bytes 0 2) .W64 (BitVec.ofNat 64 x)) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, Sym.bytesOf, ext, low, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

/-- A sum into the low half of a register's low half. -/
theorem mrg_ap {r : BitVec 64} {x y : Nat} (h : r.toNat % 65536 = x) (hl : y + x < 65536) : (BinOp.apply .merge .W16 r (BinOp.apply .add .W16 (BitVec.ofNat 64 y) r)).toNat % 65536 = y + x := by
  have e : (BinOp.apply .add .W16 (BitVec.ofNat 64 y) r).toNat = y + x := by
    simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add, Width.bits]
    omega
  have e2 : ∀ v : BitVec 64, (BinOp.apply .merge .W16 r v).setWidth 16 = v.setWidth 16 := fun v ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BinOp.apply, BitVec.replaceLow, low, Width.bits]
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.append_eq, BitVec.getLsbD_append]
    simp [hi]
    exact fun _ ↦ by omega
  have := congrArg BitVec.toNat (e2 (BinOp.apply .add .W16 (BitVec.ofNat 64 y) r))
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, e] at this
  rw [show 65536 = 2 ^ 16 from rfl, this]
  omega

theorem t16_ap (r : BitVec 64) : (UnOp.apply .trunc .W16 r).toNat = r.toNat % 65536 := by
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

theorem n64 {x n : Nat} (h : x < n) (hn : n ≤ 2 ^ 64 := by decide) : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st s : MachineState} {g r : BitVec 64} {B : Region} {ds : Nat → Nat}

/-- The regions and the variables of position `n`: its digit, the count at it. -/
abbrev cnRs (g r : BitVec 64) (ds : Nat → Nat) (n : Nat) : List (BitVec 64 × Nat) := [(g + BitVec.ofNat 64 (8 * n), 8), (r + BitVec.ofNat 64 (2 * (ds n + 1)), 2)]
abbrev cnVs (ds : Nat → Nat) (n : Nat) : Nat → BitVec 64 := vals [BitVec.ofNat 64 (ds n), BitVec.ofNat 64 (cntF ds n (ds n + 1))]

/-- What one count writes. -/
theorem count_mem (he : LEntry c) {i : Nat} (H : AtL k c lines bl sp' pf' pv σc i st) (hb : B ∈ bl) (hr : Sub B r 514) {n : Nat} (hn : n < 1600) (hds : ∀ p, ds p < 256) (hA : Arr 2 st.data.dmem r 257 (cntF ds n)) {T : To} (h1 : T.hp = [(2, [(0, 2)])])
    (h2 : T.more = wrote [(2, 0, 2, cnV)]) {e : BitVec 64 × Nat} {st' : MachineState}
    (W : Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc [e, (r + BitVec.ofNat 64 (2 * (ds n + 1)), 2)] [1] (cnVs ds n)) T st st') :
    Arr 2 st'.data.dmem r 257 (cntF ds (n + 1)) := by
  have hv := hds n
  have hc := cntF_le ds n (ds n + 1)
  rw [cntF_succ]
  refine hA.set ?_ fun j hj h ↦ W.off he H.run hb hr h1 (o := 2 * (ds n + 1)) (m := 2) rfl (by omega) (by omega) h
  have := W.wr h2 (List.mem_singleton_self _) (b := r + BitVec.ofNat 64 (2 * (ds n + 1))) (sz := 2) rfl (by decide) (x := cntF ds n (ds n + 1) + 1) ?_ (by omega)
  · rw [BitVec.add_zero] at this
    exact this
  · show (BinOp.apply .add .W16 (UnOp.apply (.bytes 0 2) .W64 (BitVec.ofNat 64 (cntF ds n (ds n + 1)))) (BitVec.ofNat 64 1)).toNat = _
    rw [inc_ap (by omega), n64 (n := 65536) (by omega)]

/-- **The counts of the digits**, two a turn. -/
theorem counts_run (hp : Placed Rows.layerCode k) (he : LEntry c) (Hs : AtL k c lines bl sp' pf' pv σc 406 s) (hg : (g, 12800) ∈ bl) (hb : B ∈ bl) (hne : B ≠ (g, 12800)) (hr : Sub B r 514) (hds : ∀ p, ds p < 256)
    (hD : Arr 8 s.data.dmem g 1600 ds) (r13 : reg s.data .r13 = g) (rsi : reg s.data .rsi = r) :
    ∀ m i, m + 1 + i = 800 → ∀ st, AtL k c lines bl sp' pf' pv σc 406 st → Ke c cnR [(0, 16)] (fun _ ↦ False) (InRange r 514) σc σc s st → reg st.data .rax = BitVec.ofNat 64 (16 * i + 8) → Arr 2 st.data.dmem r 257 (cntF ds (2 * i)) →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 421 st' ∧ Ke c cnR [(0, 16)] (fun _ ↦ False) (InRange r 514) σc σc s st' ∧ Arr 2 st'.data.dmem r 257 (cntF ds keccakBits)) st := by
  have hsg : Sub (g, 12800) g 12800 := Sub.refl _
  have hR0 : ∀ q, InRange r 514 q → InRange B.1 B.2 q := fun q hq ↦ hr.inR (o := 0) (m := 514) (by decide) (by rw [show r + BitVec.ofNat 64 0 = r from BitVec.add_zero _]; exact hq)
  -- the digits stay
  have hDt : ∀ {st : MachineState}, Ke c cnR [(0, 16)] (fun _ ↦ False) (InRange r 514) σc σc s st → Arr 8 st.data.dmem g 1600 ds := fun K ↦ hD.agree fun j hj ↦
    (K.blk he Hs.run (bl' := [(g, 12800)]) (fun b h ↦ List.mem_singleton.mp h ▸ hg) fun b h q hq ↦ ⟨id, fun hq' ↦ Hs.run.blk_off he hb hg hne (List.mem_singleton.mp h ▸ hq) (hR0 q hq')⟩) _ (List.mem_singleton_self _) _ (inRange_of_lt _ (by omega))
  -- one half of a turn
  have half : ∀ {i n st} (o : Nat), AtL k c lines bl sp' pf' pv σc i st → Ke c cnR [(0, 16)] (fun _ ↦ False) (InRange r 514) σc σc s st → n < 1600 → reg st.data .rax = BitVec.ofNat 64 (8 * n + o) → Arr 2 st.data.dmem r 257 (cntF ds n) →
      AllOf (Reg1 c.dc st.data) (cnRs g r ds n) ∧ Apart (r + BitVec.ofNat 64 (2 * (ds n + 1))) 2 (g + BitVec.ofNat 64 (8 * n)) 8 ∧
        AllOf (fun w : Write ↦ WordAt st.data.dmem ((VEnv st.data c.dc (cnRs g r ds n) [1] (cnVs ds n)).base w.r + BitVec.ofNat 64 w.off) w.n
          (w.v.eval (VEnv st.data c.dc (cnRs g r ds n) [1] (cnVs ds n))).toNat) [⟨1, 0, 8, .var 0⟩, ⟨2, 0, 2, .var 1⟩] ∧
        (Sym.bin .add .W64 (.reg .r13) (.reg .rax)).eval (VEnv st.data c.dc (cnRs g r ds n) [1] (cnVs ds n)) =
          g + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 o ∧
        (slS .rsi (.var 0)).eval (VEnv st.data c.dc (cnRs g r ds n) [1] (cnVs ds n)) =
          r + BitVec.ofNat 64 (2 * (ds n + 1)) + BitVec.ofInt 64 (-2) ∧
        AllOf (fun p : SBool × Bool ↦ p.1.eval (VEnv st.data c.dc (cnRs g r ds n) [1] (cnVs ds n)) ≠ p.2) cnDead := by
    intro i n st o H K hn rax hA
    have hv := hds n
    have hc := cntF_le ds n (ds n + 1)
    have r13' := (K.regs .r13 (by simp [cnR])).trans r13
    have rsi' := (K.regs .rsi (by simp [cnR])).trans rsi
    refine ⟨⟨hsg.reg he H.run hg (by decide) (by omega), hr.reg he H.run hb (by decide) (by omega), trivial⟩, hr.apart he H.run hb hg hne hsg (by decide) (by decide) (by omega) (by omega), ⟨?_, ?_, trivial⟩, ?_, ?_, ⟨?_, trivial⟩⟩
    · show WordAt _ (g + BitVec.ofNat 64 (8 * n) + 0#64) 8 (BitVec.ofNat 64 (ds n)).toNat
      rw [BitVec.add_zero, n64 (n := 256) hv]
      exact hDt K n hn
    · show WordAt _ (r + BitVec.ofNat 64 (2 * (ds n + 1)) + 0#64) 2 (BitVec.ofNat 64 (cntF ds n (ds n + 1))).toNat
      rw [BitVec.add_zero, n64 (n := 1601) (by omega)]
      exact hA _ (by omega)
    · ev [r13', rax]
      rw [ProverX64V3Clmul.Trace.add_apply, Prove.add_add_ofNat]
    · unfold slS
      ev [rsi']
      rw [ProverX64V3Clmul.Trace.add_apply, show BitVec.ofInt 64 (-2) = BitVec.ofNat 64 (2 ^ 64 - 2) by decide, Prove.add_add_ofNat]
      refine congrArg (r + ·) ?_
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · dsimp only
      ev []
      simp
      omega
  intro m
  induction m with
  | zero | succ m ih => ?_
  all_goals
    intro i hi st H K rax hA
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := half (n := 2 * i) 8 H K (by omega) (by rw [rax]; congr 1; omega) hA
    have hin : ∀ n < 1600, ∀ {T : To} {st : MachineState} {vs : Nat → BitVec 64}, T.hp = [(2, [(0, 2)])] → ∀ q, T.Heap (VEnv st.data c.dc (cnRs g r ds n) [1] vs) q → InRange r 514 q :=
      fun n _ T st vs h q hq ↦ inRange_sub (heap1 h rfl hq) (by have := hds n; omega)
    have hos : ∀ n < 1600, ∀ {T : To} {st : MachineState} {vs : Nat → BitVec 64}, T.hp = [(2, [(0, 2)])] → ∀ q, T.Heap (VEnv st.data c.dc (cnRs g r ds n) [1] vs) q → Ours c bl q :=
      fun n hn T st vs h q hq ↦ .inr ⟨_, hb, hR0 q (hin n hn h q hq)⟩
    refine H.goW hp he (cnRs g r ds (2 * i)) (cnVs ds (2 * i)) okcnA ⟨rfl, rfl, trivial⟩ rfl p1 (ap_two p2) trivial p3 ⟨p4, p5, trivial⟩ trivial trivial p6 ⟨hos _ (by omega) rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
    have K1 := K.tt (W1.kd (rs := cnR) rfl (by simp [toCa, same, cnR]) (fun _ h ↦ h) (hin _ (by omega) rfl))
    have hA1 := count_mem he H hb hr (by omega) hds hA rfl rfl W1
    have rax1 : reg st1.data .rax = BitVec.ofNat 64 (16 * i + 8) := W1.sam rax (by simp [toCa, same])
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := half (n := 2 * i + 1) 0 H1 K1 (by omega) (by rw [rax1]; congr 1; omega) hA1
    refine H1.goW hp he (cnRs g r ds (2 * i + 1)) (cnVs ds (2 * i + 1)) okcnB ⟨rfl, rfl, trivial⟩ rfl p1 (ap_two p2) trivial p3 ⟨p4, p5, trivial⟩ trivial trivial p6 ⟨hos _ (by omega) rfl, hos _ (by omega) rfl, trivial⟩ ?_
  · refine ⟨fun st' _ W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · have := W.conds _ (List.mem_singleton_self _)
      ev [rax1] at this
      simp at this
      omega
    · have hA2 := count_mem he H1 hb hr (by omega) hds hA1 rfl rfl W
      rw [show 2 * i + 1 + 1 = keccakBits by rw [bits1600]; omega] at hA2
      exact .done _ ⟨H', K1.tt (W.kd (rs := cnR) rfl (by simp [toCb, same, cnR]) (fun _ h ↦ h) (hin _ (by omega) rfl)), hA2⟩
  · refine ⟨fun st' H' W ↦ ?_, fun st' _ W ↦ ?_, trivial⟩
    · exact ih (i + 1) (by omega) st' H' (K1.tt (W.kd (rs := cnR) rfl (by simp [toCb, same, cnR]) (fun _ h ↦ h) (hin _ (by omega) rfl))) (W.reg (v := .bin .add .W64 (.lit 16) (.reg .rax)) (by simp [toCb]) (by ev [rax1]; congr 1; omega))
        (count_mem he H1 hb hr (by omega) hds hA1 rfl rfl W)
    · have := W.conds _ (List.mem_singleton_self _)
      ev [rax1] at this
      simp at this
      omega

/-- RAX's low half after `j` sums. -/
theorem smV_low {env : Env} {a : Nat} (ha : a + 4 ≤ 256) (h0 : (env.regs .rax).toNat % 65536 = startsOf ds a) (hw : ∀ j < 4, (Sym.load 1 (2 * j) 2).eval env = BitVec.ofNat 64 (cntF ds keccakBits (a + j + 1))) :
    ∀ j ≤ 4, ((smV j).eval env).toNat % 65536 = startsOf ds (a + j)
  | 0, _ => h0
  | j + 1, hj => by
    have h2 := startsOf_step ds (w := a + j) (by omega)
    have h3 := startsOf_le ds (w := a + j + 1) (by omega)
    unfold smV
    rw [ev_bin, ev_bin, hw j (by omega), show a + (j + 1) = a + j + 1 from rfl, h2]
    exact mrg_ap (smV_low ha h0 hw j (by omega)) (by omega)

/-- **The starts of the buckets**: the sums of the counts, four a turn. -/
theorem sums_loop (hp : Placed Rows.layerCode k) (he : LEntry c) (hb : B ∈ bl) (hr : Sub B r 514) (r15 : reg s.data .r15 = r + 8#64) :
    ∀ m i, m + 1 + i = 64 → ∀ st, AtL k c lines bl sp' pf' pv σc 424 st → Ke c cnR [(0, 16)] (fun _ ↦ False) (InRange r 514) σc σc s st → reg st.data .rcx = BitVec.ofNat 64 (4 * i) → (reg st.data .rax).toNat % 65536 = startsOf ds (4 * i) →
      Arr 2 st.data.dmem r 257 (mixF ds (4 * i)) →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 436 st' ∧ Ke c cnR [(0, 16)] (fun _ ↦ False) (InRange r 514) σc σc s st' ∧ Arr 2 st'.data.dmem r 257 (startsOf ds)) st := by
  have hR0 : ∀ q, InRange r 514 q → InRange B.1 B.2 q := fun q hq ↦ hr.inR (o := 0) (m := 514) (by decide) (by rw [show r + BitVec.ofNat 64 0 = r from BitVec.add_zero _]; exact hq)
  intro m
  induction m with
  | zero | succ m ih => ?_
  all_goals
    intro i hi st H K rcx rax hA
    have r15' := (K.regs .r15 (by simp [cnR])).trans r15
    have hin : ∀ {T : To}, T.hp = [(1, [(0, 8)])] → ∀ q, T.Heap (VEnv st.data c.dc [(r + BitVec.ofNat 64 (2 * (4 * i + 1)), 8)] [] fun _ ↦ 0) q → InRange r 514 q := fun h q hq ↦ inRange_sub (heap1 h rfl hq) (by omega)
    refine H.goW hp he [(r + BitVec.ofNat 64 (2 * (4 * i + 1)), 8)] (fun _ ↦ 0) oksm ⟨rfl, trivial⟩ rfl ⟨hr.reg he H.run hb (by decide) (by omega), trivial⟩ (ap_one _ _) trivial trivial ⟨?_, trivial⟩ trivial trivial trivial
      ⟨fun q hq ↦ .inr ⟨_, hb, hR0 q (hin rfl q hq)⟩, fun q hq ↦ .inr ⟨_, hb, hR0 q (hin rfl q hq)⟩, trivial⟩ ?_
    · show (slS .r15 (.reg .rcx)).eval _ = r + BitVec.ofNat 64 (2 * (4 * i + 1)) + BitVec.ofNat 64 6
      unfold slS
      ev [r15', rcx]
      rw [Prove.add_add_ofNat]
      congr 2
      omega
    have hw : ∀ j < 4, (Sym.load 1 (2 * j) 2).eval (VEnv st.data c.dc [(r + BitVec.ofNat 64 (2 * (4 * i + 1)), 8)] [] fun _ ↦ 0) = BitVec.ofNat 64 (cntF ds keccakBits (4 * i + j + 1)) := fun j hj ↦ by
      have := hA (4 * i + j + 1) (by omega)
      unfold mixF at this
      rw [ite_eq_right (by omega)] at this
      refine ProverX64V3Clmul.Trace.eval_load ?_
      show WordAt _ (r + BitVec.ofNat 64 (2 * (4 * i + 1)) + BitVec.ofNat 64 (2 * j)) 2 _
      rw [Prove.add_add_ofNat, show 2 * (4 * i + 1) + 2 * j = 2 * (4 * i + j + 1) by omega]
      exact this
    have low := smV_low (ds := ds) (env := VEnv st.data c.dc [(r + BitVec.ofNat 64 (2 * (4 * i + 1)), 8)] [] fun _ ↦ 0) (a := 4 * i) (by omega) rax hw
    have key : ∀ j b st', Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc [(r + BitVec.ofNat 64 (2 * (4 * i + 1)), 8)] [] fun _ ↦ 0) (toSm j b) st st' →
        Ke c cnR [(0, 16)] (fun _ ↦ False) (InRange r 514) σc σc s st' ∧ reg st'.data .rcx = BitVec.ofNat 64 (4 * (i + 1)) ∧ (reg st'.data .rax).toNat % 65536 = startsOf ds (4 * (i + 1)) ∧
          Arr 2 st'.data.dmem r 257 (mixF ds (4 * (i + 1))) := fun j b st' W ↦ by
      refine ⟨K.tt (W.kd rfl (by simp [toSm, same, cnR]) (fun _ h ↦ h) (hin rfl)), W.reg (v := .bin .add .W64 (.lit 4) (.reg .rcx)) (by simp [toSm]) (by ev [rcx]; congr 1; omega), ?_, ?_⟩
      · rw [W.reg (v := smV 4) (by simp [toSm]) rfl]
        exact low 4 (by decide)
      · have wr : ∀ t < 4, WordAt st'.data.dmem (r + BitVec.ofNat 64 (2 * (4 * i + 1)) + BitVec.ofNat 64 (2 * t)) 2 (startsOf ds (4 * i + (t + 1))) := fun t ht ↦ by
          have hm : (1, 2 * t, 2, Sym.un .trunc .W16 (smV (t + 1))) ∈ [(1, 0, 2, Sym.un .trunc .W16 (smV 1)), (1, 2, 2, .un .trunc .W16 (smV 2)), (1, 4, 2, .un .trunc .W16 (smV 3)), (1, 6, 2, .un .trunc .W16 (smV 4))] := by
            match t, ht with
            | 0, _ => exact .head _
            | 1, _ => exact .tail _ (.head _)
            | 2, _ => exact .tail _ (.tail _ (.head _))
            | 3, _ => exact .tail _ (.tail _ (.tail _ (.head _)))
          refine W.wr rfl hm rfl (by omega) ?_ (by have := startsOf_le ds (w := 4 * i + (t + 1)) (by omega); omega)
          rw [ev_un, t16_ap]
          exact low (t + 1) (by omega)
        refine hA.put (4 * i + 1) 4 (fun a _ h1 h2 ↦ ?_) (fun a _ h ↦ ?_) fun j' hj' h ↦ W.off he H.run hb hr rfl (o := 2 * (4 * i + 1)) (m := 8) rfl (by omega) (by omega) (by omega)
        · have := wr (a - (4 * i + 1)) (by omega)
          rw [Prove.add_add_ofNat, show 2 * (4 * i + 1) + 2 * (a - (4 * i + 1)) = 2 * a by omega, show 4 * i + (a - (4 * i + 1) + 1) = a by omega] at this
          unfold mixF
          rw [ite_eq_left (by omega)]
          exact this
        · unfold mixF
          rcases h with h | h
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · refine ⟨fun st' _ W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · have := W.conds _ (List.mem_singleton_self _)
      ev [rcx] at this
      simp at this
      omega
    · obtain ⟨k1, -, -, k4⟩ := key _ _ st' W
      rw [show 4 * (i + 1) = 256 by omega] at k4
      exact .done _ ⟨H', k1, k4.congr fun _ h ↦ mixF_all ds h⟩
  · refine ⟨fun st' H' W ↦ ?_, fun st' _ W ↦ ?_, trivial⟩
    · obtain ⟨k1, k2, k3, k4⟩ := key _ _ st' W
      exact ih (i + 1) (by omega) st' H' k1 k2 k3 k4
    · have := W.conds _ (List.mem_singleton_self _)
      ev [rcx] at this
      simp at this
      omega

/-- From the counts to the starts. -/
theorem sums_run (hp : Placed Rows.layerCode k) (he : LEntry c) (Hs : AtL k c lines bl sp' pf' pv σc 421 s) (hb : B ∈ bl) (hr : Sub B r 514) (r15 : reg s.data .r15 = r + 8#64) (rsi : reg s.data .rsi = r)
    (hA : Arr 2 s.data.dmem r 257 (cntF ds keccakBits)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 436 st' ∧ Ke c cnR [(0, 16)] (fun _ ↦ False) (InRange r 514) σc σc s st' ∧ Arr 2 st'.data.dmem r 257 (startsOf ds)) s := by
  refine Hs.goW hp he [(r, 2)] (vals [BitVec.ofNat 64 0]) oksm0 ⟨rfl, trivial⟩ rfl ⟨?_, trivial⟩ (ap_one _ _) trivial ⟨?_, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st' H' W ↦ ?_, trivial⟩
  · have := hr.reg he Hs.run hb (o := 0) (m := 2) (by decide) (by decide)
    rwa [show r + BitVec.ofNat 64 0 = r from BitVec.add_zero _] at this
  · have := hA 0 (by decide)
    rw [cntF_z] at this
    exact this
  · exact rsi.trans (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
  · refine sums_loop hp he hb hr r15 63 0 (by decide) st' H' (W.kd rfl (by simp [toSm0, same, cnR]) (fun _ h ↦ h) fun _ h ↦ absurd h (heap0 rfl)) (W.reg (v := .lit 0) (by simp [toSm0]) rfl) ?_ ?_
    · rw [W.reg (v := .un (.zext .W16) .W32 (.un (.bytes 0 2) .W64 (.var 0))) (by simp [toSm0]) (z16_ap (x := 0) (by decide)), startsOf_z]
      rfl
    · rw [mixF_zero]
      exact hA.agree fun j hj ↦ Hs.run.block_keep he hb W.lst (hr.at hj (Hs.run.block_reg he hb).2.2.1) id (heap0 rfl)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.counts_run
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.sums_run
