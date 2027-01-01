module

public import ProverAsm.Runtime.X64.Hrk.Calls
public import ProverAsm.Runtime.X64.Hrk.CalleeWalks
public import Elf.X64.Sym.ReplaceLow
import all ProverAsm.Runtime.X64.Hrk.Walks
import all ProverAsm.Runtime.X64.Hrk.CalleeWalks

/-!
# `hashmap_random_keys`: a walk's step

The values of the walks' conditions, `is_interrupted` (`intr_ok`), and in the function's body: `mwalk`, a walk from a
state of the body; `leaf_mid` and `leaf_stat`, the body's state at a leaf that wrote its locals or one static;
`panic_end` and `fail_end`, the two real stops.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit (Runs)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- Every call among the leaves returns to directive `j`. -/
def rets (j : Nat) (lv : List Leaf) : Bool := lv.all fun lf ↦ match lf.stop with
  | .call _ i => i == j
  | .callAt _ i => i == j
  | _ => true

end

public section

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env} {a b : Sym}

theorem eq64 : (SBool.cmp .eq .W64 a b).eval env = decide (a.eval env = b.eval env) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff]
  simp

theorem ult64 : (SBool.cmp .ult .W64 a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rfl

theorem not_eval {c : SBool} : (SBool.not c).eval env = !c.eval env := by simp only [SBool.eval]

theorem eval_of_not_true {c : SBool} (h : (SBool.not c).eval env = true) : c.eval env = false := by
  rw [not_eval] at h
  exact (Bool.not_eq_true' _).mp h

theorem eval_of_not_false {c : SBool} (h : (SBool.not c).eval env = false) : c.eval env = true := by
  rw [not_eval] at h
  exact (Bool.not_eq_false' _).mp h

theorem and64 : (Sym.bin .and .W64 a a).eval env = a.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact BitVec.and_self

theorem sub64 : (Sym.bin .sub .W64 a b).eval env = a.eval env - b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem add64 : (Sym.bin .add .W64 a b).eval env = a.eval env + b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem or64 : (Sym.bin .or .W64 a b).eval env = a.eval env ||| b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem zero8 : (SBool.cmp .eq .W8 (.bin .and .W8 a a) (.lit 0)).eval env = decide ((a.eval env).setWidth 8 = 0#8) := by
  have h : (((a.eval env).setWidth 8 &&& (a.eval env).setWidth 8).setWidth 64).setWidth 8 =
      (a.eval env).setWidth 8 := by
    rw [BitVec.and_self]
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; omega)
  have h' : (SBool.cmp .eq .W8 (.bin .and .W8 a a) (.lit 0)).eval env =
      (((((a.eval env).setWidth 8 &&& (a.eval env).setWidth 8).setWidth 64).setWidth 8) == (0#64).setWidth 8) := rfl
  rw [h', h, Bool.eq_iff_iff]
  simp

/-- The low byte of a register after a write of it. -/
theorem merge8 {n : Nat} : ((Sym.bin .merge .W8 a (.lit n)).eval env).setWidth 8 = BitVec.ofNat 8 n := by
  show ((a.eval env).replaceLow ((BitVec.ofNat 64 n).setWidth 8 : BitVec 8)).setWidth 8 = _
  rw [setWidth_replaceLow]
  exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)

end

/-- The word of all ones, its literal taken as `N`. -/
theorem ofNat_neg_one {N : Nat} (hN : N + 1 = 2 ^ 64) : BitVec.ofNat 64 N = -1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

theorem neg1 [Kraken.Labels] {env : Env} : (Sym.lit 18446744073709551615).eval env = -1#64 :=
  ofNat_neg_one (by decide)

/-- A register's low half, sign-extended, kept and cut again. -/
theorem low_sext (x : BitVec 64) :
    ((((((x.setWidth 32).signExtend 64).setWidth 64).setWidth 32).setWidth 64).setWidth 32) = x.setWidth 32 := by
  rw [BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    show i < 64 by omega, ite_true]

/-- The return address's word. -/
theorem wordAt_ret {m : MachineData} (hm : Mapped m.dmem (rspOf m) 8) :
    WordAt m.dmem (rspOf m) 8 (retOf m).toBitVec.toNat := by
  have h := wordAt_self hm
  have hl : wordOf m.dmem (rspOf m) 8 < 2 ^ 64 := Nat.lt_of_lt_of_eq (wordOf_lt_pow m.dmem (rspOf m) 8) (by decide)
  have hr : (retOf m).toBitVec = BitVec.ofNat 64 (wordOf m.dmem (rspOf m) 8) := by
    rw [retOf_eq_word, word_of_wordAt h]
    rfl
  rw [hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  exact h

theorem rets_ok [Host] {env : Env} {k j : Nat} {lv : List Leaf} (h : rets j lv = true)
    (hr : env.ret = (Host.addrOf (k + j)).toBitVec) : ∀ lf ∈ lv, lf.stop.RetOk env k := fun lf hlf ↦ by
  have := List.all_eq_true.mp h lf hlf
  obtain ⟨c, s, stop⟩ := lf
  cases stop with
  | call l i =>
    obtain rfl : i = j := beq_iff_eq.mp this
    exact hr
  | callAt t i =>
    obtain rfl : i = j := beq_iff_eq.mp this
    exact hr
  | _ => exact trivial

/-! ## `is_interrupted` -/

/-- **`is_interrupted`**: AL is whether EDI is `EINTR`; it changes no memory and no other register but the flags. -/
theorem intr_ok [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code k) {st : MachineState}
    (hpc : st.pc = Kraken.label! hrkIsInterrupted) (hs : StackOk st.data 0) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → st'.data.dmem = st.data.dmem →
      (∀ r, r ≠ .rsp → r ≠ .rax → reg st'.data r = reg st.data r) → st'.data.df = st.data.df →
      ((reg st'.data .rax).setWidth 8 = 0#8 ↔ (reg st.data .rdi).setWidth 32 ≠ 4#32) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hmap : Mapped st.data.dmem (rspOf st.data) 8 := fun i hi ↦ by
    have := hs.2.2 i (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
  have hwf : (Env.ofMachine st.data [(rspOf st.data, 8)] (fun _ ↦ 0) 0).WFRo :=
    wfRo_split [(rspOf st.data, 8)] [] rfl rfl
      (fun r hr ↦ by
        rw [List.append_nil, List.mem_singleton] at hr
        subst hr
        exact ⟨hmap, hs.2.1⟩) (List.pairwise_singleton _ _) fun _ _ _ hr ↦ nomatch hr
  have hm : Match (Env.ofMachine st.data [(rspOf st.data, 8)] (fun _ ↦ 0) 0) (init [8] [(.rsp, .ptr 0 0)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial (aliases := []) trivial
  have hpc' : st.pc = Host.addrOf (k + 0) := hpc.trans (hp.label (j := 0) rfl)
  refine walk_run hp Intr.wEntry hwf (fun lf hlf ↦ ?_) hpc' hm [] (fun lf hlf ↦ ?_) fun lf hlf st' h _ _ ↦ ?_ <;>
    rw [List.mem_singleton] at hlf <;> subst hlf
  · exact trivial
  · rfl
  obtain ⟨hm', -, hpc''⟩ := h
  refine cont st' ?_ (hm'.regs .rsp _ rfl) (hm'.dmem_eq_ro hwf rfl) (fun r h1 h2 ↦ ?_) hm'.df ?_
  · refine (show st'.pc = Int64.ofBitVec _ from hpc'').trans ?_
    rw [show (Sym.load 0 0 8).eval (Env.ofMachine st.data [(rspOf st.data, 8)] (fun _ ↦ 0) 0) = _ from
      load_reg (BitVec.add_zero _) (wordAt_ret hmap)]
    exact Int64.ofBitVec_toBitVec _
  · have hk : Intr.wEntry.S0.reg r = some (.reg r) := by
      cases r <;> first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | rfl
    exact hm'.regs r (.reg r) hk
  · have e : reg st'.data .rax = (reg st.data .rax).replaceLow
        ((if ((reg st.data .rdi).setWidth 32 == 4#32) = true then 1#64 else 0#64).setWidth 8 : BitVec 8) :=
      hm'.regs .rax _ rfl
    rw [e, setWidth_replaceLow]
    split
    · next hd => exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (beq_iff_eq.mp hd) h⟩
    · next hd => exact ⟨fun _ h ↦ hd (beq_iff_eq.mpr h), fun _ ↦ rfl⟩

end

namespace Main

open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys (code jumpTargets)

@[expose] public section

/-- The registers the function's loops keep: RBX, R12 and R14. -/
def SameR (m m' : MachineData) : Prop :=
  reg m' .rbx = reg m .rbx ∧ reg m' .r12 = reg m .r12 ∧ reg m' .r14 = reg m .r14

end

public section

theorem SameR.trans {m m1 m2 : MachineData} (h1 : SameR m m1) (h2 : SameR m1 m2) : SameR m m2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem SameR.of_saved {m m' : MachineData} (h : Regs6 m m') : SameR m m' :=
  ⟨h .rbx rfl, h .r12 rfl, h .r14 rfl⟩

theorem SameR.buf {m0 m m' : MachineData} (h : SameR m m') (hB : Buf m0 m) : Buf m0 m' := hB.congr h.1 h.2.2

section
variable [Host] {N : MachineState → Prop} {s0 : MachineState} {V : Seen} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {m0 m m1 : MachineData} {ret e : BitVec 64}
  {ex : Option (BitVec 64)} {k : Nat}

/-- **A walk of the body**, `errno` at `ex` where it reads it, its calls returning to directive `j`. -/
theorem mwalk (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hM : Body rt S σ0 m0 σ st.data) (ex : Option (BitVec 64)) (hex : ∀ a, ex = some a → ErrnoOwned σ st.data.dmem a)
    {cuts : List Nat} {i : Nat} {regs : List (Reg64 × Sym)} {bd : List (Sym × Nat)} {kn : List Write} {lv : List Leaf}
    (hw : run code jumpTargets cuts i (cut ex.toList.length regs bd kn) = some lv) (j : Nat)
    (lim : List (Nat × Nat × Nat)) (hret : rets j lv = true) (hlim : lv.all (fun lf ↦ writesWithin lf.S lim) = true)
    (hpc : st.pc = Host.addrOf (k + i))
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (envAt m0 st.data (Host.addrOf (k + j)).toBitVec ex)) regs)
    (hb : AllOf (fun p ↦ (p.1.eval (envAt m0 st.data (Host.addrOf (k + j)).toBitVec ex)).toNat < p.2) bd)
    (hk : ∀ w ∈ kn, ∀ i < w.n,
      st.data.dmem.get? ((envAt m0 st.data (Host.addrOf (k + j)).toBitVec ex).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (envAt m0 st.data (Host.addrOf (k + j)).toBitVec ex)) i))
    {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (envAt m0 st.data (Host.addrOf (k + j)).toBitVec ex) k st' →
      Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (InLim (envAt m0 st.data (Host.addrOf (k + j)).toBitVec ex) lim) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  walk_run hp hw (env_wf he hS hM hex) (rets_ok hret rfl) hpc (run_match he hM.run hr hb hk) lim
    (fun lf hlf ↦ List.all_eq_true.mp hlim lf hlf) cont

/-- **The body's state at a leaf** that wrote its locals only. -/
theorem leaf_mid (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hM : Mid rt S σ0 m0 σ m) {S1 : SState}
    (hm : Match (envAt m0 m ret ex) S1 m1) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem (InLim (envAt m0 m ret ex) [(0, 0, 64)]))
    (h1 : S1.reg .rsp = some (.ptr 0 8)) (h2 : S1.reg .rbp = some (.ptr 0 104)) :
    Mid rt S σ0 m0 σ m1 ∧ Quiet σ m m1 :=
  let ⟨hr, hq⟩ := run_low he hS hM.toBody hk hs
  ⟨hM.low he hS hr (hm.regs .rsp _ h1) (hm.regs .rbp _ h2) (hm.df.trans hM.df), hq⟩

/-- The leaf of a stretch from a state after a poisoned `Once`. -/
theorem leaf_body (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hM : Body rt S σ0 m0 σ m) {S1 : SState}
    (hm : Match (envAt m0 m ret ex) S1 m1) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem (InLim (envAt m0 m ret ex) [(0, 0, 64)]))
    (h1 : S1.reg .rsp = some (.ptr 0 8)) (h2 : S1.reg .rbp = some (.ptr 0 104)) : Body rt S σ0 m0 σ m1 :=
  let ⟨hr, _⟩ := run_low he hS hM hk hs
  ⟨hM.run.trans (hr.mono fun _ hp ↦ low_wr he hp), hm.regs .rsp _ h1, hm.regs .rbp _ h2, hm.df.trans hM.df⟩

/-- **The body's state at a leaf that wrote one static**, region `r`, not `DEVICE`; the flag it wrote a `bool`, or `OS_FUNCTIONS` as `OsStep` says. -/
theorem leaf_stat (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hM : Mid rt S σ0 m0 σ m) {S1 : SState}
    (hm : Match (envAt m0 m ret ex) S1 m1) (hk : Kept m.dmem m1.dmem) {r n : Nat} {w : BitVec 64 × Nat}
    (hw : (wrs m0)[r + 1]? = some w) (hn : n ≤ w.2)
    (hs : SameOutside m.dmem m1.dmem (InLim (envAt m0 m ret ex) [(r + 1, 0, n)]))
    (h1 : S1.reg .rsp = some (.ptr 0 8)) (h2 : S1.reg .rbp = some (.ptr 0 104))
    (ha : r = 0 → ∃ b ≤ 1, WordAt m1.dmem (la hrkAvail) 1 b)
    (hi : r = 1 → ∃ b ≤ 1, WordAt m1.dmem (la hrkInsecure) 1 b) (hd : r ≠ 2) (ho : r = 3 → OsStep m.dmem m1.dmem) :
    Mid rt S σ0 m0 σ m1 ∧ Quiet σ m m1 := by
  have h1' := he.rt.1.1
  have h2' := he.rt.1.2.1
  have hf := fr_toNat he.rt hS
  have hwm : w ∈ wrs m0 := List.mem_of_getElem? hw
  have hw' : w ∈ hrkWrites := (stat_regions (m0 := m0)).mp (List.mem_of_getElem? (i := r) hw)
  have hnw := (he.write hS hwm).1
  have hin : ∀ p, InLim (envAt m0 m ret ex) [(r + 1, 0, n)] p → InRange w.1 w.2 p := by
    rintro p ⟨q, hq, b, sz, hb, h3, h4⟩
    rw [List.mem_singleton] at hq
    subst hq
    have hlt := (List.getElem?_eq_some_iff.mp hw).1
    have hb' : some w = some (b, sz) :=
      ((List.getElem?_append_left hlt).trans hw).symm.trans hb
    obtain rfl := Option.some.inj hb'
    rw [Sym.inRange_iff hnw]
    simp only at h3 h4 hn ⊢
    omega
  have hs' : SameOutside m.dmem m1.dmem (InRange w.1 w.2) := fun p hp ↦ hs p fun h ↦ hp (hin p h)
  have hst : ∀ p, InRange w.1 w.2 p → Stat p := fun p hp ↦ ⟨w, hw', hp⟩
  have hown : ∀ p, InRange w.1 w.2 p → ¬ σ.own p := fun p hp ↦ hM.wr_own he (.inr (hst p hp))
  have hos : OsStep m.dmem m1.dmem := by
    by_cases h : r = 3
    · exact ho h
    have hl2 := (List.getElem?_eq_some_iff.mp hw)
    obtain ⟨hl2, rfl⟩ := hl2
    have hl1 : 4 < (wrs m0).length := by simp [wrs]
    have hpw := List.pairwise_iff_getElem.mp (he.apart hS).1
    have hap : Apart (la hrkOsFunctions) 8 (wrs m0)[r + 1].1 (wrs m0)[r + 1].2 := by
      rcases Nat.lt_or_gt_of_ne (show 4 ≠ r + 1 by omega) with hlt | hlt
      · exact hpw 4 _ hl1 hl2 hlt
      · exact (hpw _ 4 hl2 hl1 hlt).symm
    exact he.toBase.os_same hs' fun p hp ho ↦
      not_inRange_of_apart (he.st (la hrkOsFunctions, 8) (by simp [hrkWrites])).2.1 hnw hap ho hp
  have hr : Run rt σ σ (Wr S m0) m m1 := (Run.of_writes hM.run.rtAt hk hs' hown
    (fun p hp ↦ hM.wr_map he (.inr (hst p hp))) (fun l hl i hi h ↦ he.wr_got l hl i hi (.inr (hst _ h))) hos).mono
      fun p hp ↦ .inr (hst p hp)
  have hkeep : ∀ (j : Nat) (w' : BitVec 64 × Nat) (q v : Nat), (wrs m0)[j]? = some w' → j ≠ r + 1 → q ≤ w'.2 →
      WordAt m.dmem w'.1 q v → WordAt m1.dmem w'.1 q v := fun j w' q v hj hne hq h ↦ by
    have hap : Apart w'.1 w'.2 w.1 w.2 := by
      obtain ⟨hl1, rfl⟩ := List.getElem?_eq_some_iff.mp hj
      obtain ⟨hl2, rfl⟩ := List.getElem?_eq_some_iff.mp hw
      have hpw := List.pairwise_iff_getElem.mp (he.apart hS).1
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hpw _ _ hl1 hl2 hlt
      · exact (hpw _ _ hl2 hl1 hlt).symm
    have hnw' := (he.write hS (List.mem_of_getElem? hj)).1
    exact h.of_off hs' fun i hi ↦ not_inRange_of_apart hnw' hnw hap (inRange_at hnw' (by omega))
  refine ⟨⟨⟨hM.run.trans hr, hm.regs .rsp _ h1, hm.regs .rbp _ h2, hm.df.trans hM.df⟩, fun q hq ↦ ?_, ?_⟩,
    Quiet.of_same hs' hown⟩
  · have hq1 : 64 ≤ q.1 ∧ q.1 ≤ 112 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (hM.saved q hq).of_off hs' fun i hi hp ↦ (he.stat_ok (hst _ hp)).2.2 ?_
    rw [scratchRet_iff h1' h2', addr_add, toNat_add_of_lt (by omega)]
    omega
  · obtain ⟨⟨a, ha', h4⟩, ⟨b, hb, h5⟩, h6⟩ := hM.stat
    refine ⟨?_, ?_, h6.imp (hkeep 3 (la hrkDevice, 8) 4 _ rfl (by omega) (by simp))
      (hkeep 3 (la hrkDevice, 8) 4 _ rfl (by omega) (by simp))⟩
    · by_cases h : r = 0
      · exact ha h
      · exact ⟨a, ha', hkeep 1 (la hrkAvail, 1) 1 a rfl (by omega) (by simp) h4⟩
    · by_cases h : r = 1
      · exact hi h
      · exact ⟨b, hb, hkeep 2 (la hrkInsecure, 1) 1 b rfl (by omega) (by simp) h5⟩

/-- **The first real stop**: the panic for an error of `getrandom` std does not handle. -/
theorem panic_end (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hM : Body rt S σ0 m0 σ st.data) (hw : Refused V e) (hpc : st.pc = Host.addrOf (k + 168)) :
    Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st :=
  mwalk he hS hp hM none (fun _ h ↦ nomatch h) w168 182 [(0, 0, 64)] rfl rfl hpc (body_ok hM) trivial
    (fun _ h ↦ nomatch h) fun lf hlf st' h _ _ ↦ by
      rw [List.mem_singleton] at hlf
      subst hlf
      exact stopped_of h.2.2 ((h.1.regs .rsp _ rfl).trans (BitVec.add_zero _)) (.inl ⟨rfl, rfl, hw⟩)

/-- **The second real stop**: `/dev/urandom` does not open or cannot be read. -/
theorem fail_end (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hM : Body rt S σ0 m0 σ st.data) (hw : PathMaskAt m0.dmem → NoDevice V e m0) (hpc : st.pc = Host.addrOf (k + 194)) :
    Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st :=
  mwalk he hS hp hM none (fun _ h ↦ nomatch h) w194 202 [(0, 0, 64)] rfl rfl hpc (body_ok hM) trivial
    (fun _ h ↦ nomatch h) fun lf hlf st' h _ _ ↦ by
      rw [List.mem_singleton] at hlf
      subst hlf
      exact stopped_of h.2.2 ((h.1.regs .rsp _ rfl).trans (BitVec.add_zero _)) (.inr ⟨rfl, rfl, hw⟩)

end

end

end Main

end ProverAsm.Runtime.Hrk
