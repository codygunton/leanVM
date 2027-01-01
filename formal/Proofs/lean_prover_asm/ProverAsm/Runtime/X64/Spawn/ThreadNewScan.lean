module

public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadNew
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadNew
public import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Spawn.Contract
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `Thread::new`: the search for a zero byte

`scan`: from directive `13`, the address in RDX and the length in RCX of a name with no zero byte, the code reaches `79`, with
memory and the other registers as they were. It does not reach `106`, a zero byte found, where it would panic: each way there
has read a zero byte of the name (`byte_zero`).

`At` is where the search is, `μ` a bound on what is left.

## The walks

They read the name only (`roS`). The cuts: `19`, a short name, byte by byte; `40`, up to an address that is a multiple
of `8`; `49`, the constants; `53`, 16 bytes at a time; `66`, the rest, and `73`, byte by byte. It ends at `79`.
-/

namespace ProverAsm.Runtime.Spawn.ThreadNew

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.PerfCores
open ProverX64V3Clmul.Runtime.ThreadNew (code jumpTargets)

@[expose] public section

/-- The byte at `x + y`. -/
def byteS (x y : Reg64) : SState := roS [1] [] [] [((.bin .add .W64 (.reg x) (.reg y)), 0, 0)] []

/-- The constant, aligned. -/
def constS : SState := roS [16] [(".LCPI1071_0", 0)] [((.bin .and .W64 (.ptr 0 0) (.lit 15)), 1)] [] []

/-- 16 bytes of the name, the constant in `xmm0`. -/
def vecS : SState := roS [16] [] [] [((.bin .add .W64 (.reg .rdx) (.reg .rsi)), 0, 0)] [.mm0]

end

set_option Elab.async false

sym_walk w13 := run code jumpTargets [19, 40, 49, 79] 13 (roS [] [] [] [] [])
sym_walk w19 := run code jumpTargets [19, 106, 79] 19 (byteS .rdx .rdi)
sym_walk w40 := run code jumpTargets [40, 106, 49, 66] 40 (byteS .rdx .rdi)
sym_walk w49 := run code jumpTargets [53] 49 constS
sym_walk w53 := run code jumpTargets [53, 66] 53 vecS
sym_walk w66 := run code jumpTargets [73, 79] 66 (roS [] [] [] [] [])
sym_walk w73 := run code jumpTargets [73, 106, 79] 73 (byteS .r9 .rdi)

@[expose] public section

/-- The registers the search changes. -/
def scanCl : List Reg64 := [.rsi, .rdi, .r8, .r9, .r10]

/-- **What the search starts from**: the name of `n` bytes at `b`, readable, none of them zero, and the constant, all
bytes of `Ok`. -/
structure Ctx [Kraken.Labels] (Ok : BitVec 64 → Prop) (b n : Nat) (m : MachineData) : Prop where
  hb : (reg m .rdx).toNat = b
  hn : (reg m .rcx).toNat = n
  rd : Rd m.dmem (reg m .rdx) n
  cs : Rd m.dmem tnConst 16
  al : tnConst.toNat % 16 = 0
  no : ∀ i < n, Ok (reg m .rdx + BitVec.ofNat 64 i)
  co : ∀ i < 16, Ok (tnConst + BitVec.ofNat 64 i)
  nz : ∀ i < n, m.dmem.get? (reg m .rdx + BitVec.ofNat 64 i) ≠ some 0

/-- Where the search is. -/
def At [Host] (k b n μ : Nat) (st : MachineState) : Prop :=
  (∃ i, i < n ∧ (reg st.data .rdi).toNat = i ∧ st.pc = Host.addrOf (k + 19) ∧ μ = n - i) ∨
    (16 ≤ n ∧ ∃ e, (reg st.data .rsi).toNat = e ∧
      ((∃ i, i < e ∧ e ≤ 7 ∧ (reg st.data .rdi).toNat = i ∧ st.pc = Host.addrOf (k + 40) ∧ μ = 16 * n + 32 - i) ∨
        (e + 16 ≤ n ∧ (reg st.data .rdi).toNat = n - 16 ∧ st.pc = Host.addrOf (k + 49) ∧ μ = 16 * n + 20) ∨
        (e + 16 ≤ n ∧ (reg st.data .rdi).toNat = n - 16 ∧ st.pc = Host.addrOf (k + 53) ∧ μ = 16 * (n - e) + 4) ∨
        (e ≤ n ∧ st.pc = Host.addrOf (k + 66) ∧ μ = 16 * (n - e) + 3) ∨
        ∃ i, e + i < n ∧ (reg st.data .rdi).toNat = i ∧ (reg st.data .r9).toNat = b + e ∧
          (reg st.data .r8).toNat = n - e ∧ st.pc = Host.addrOf (k + 73) ∧ μ = 16 * (n - e - i) + 2))

/-- Where it ends. -/
def Done [Host] (k : Nat) (st : MachineState) : Prop := st.pc = Host.addrOf (k + 79)

/-- After a step: only the search's registers changed, and it is done or further. -/
def Nx [Host] (k b n μ : Nat) (st st' : MachineState) : Prop :=
  Kp scanCl st.data st'.data ∧ (Done k st' ∨ ∃ μ' < μ, At k b n μ' st')

end

public section

theorem Ctx.kp [Kraken.Labels] {Ok : BitVec 64 → Prop} {b n : Nat} {m m' : MachineData}
    (h : Ctx Ok b n m) (hk : Kp scanCl m m') :
    Ctx Ok b n m' := by
  have h1 := hk.regs .rdx rfl
  have h2 := hk.regs .rcx rfl
  exact ⟨by rw [h1]; exact h.hb, by rw [h2]; exact h.hn, by rw [h1, hk.mem]; exact h.rd, by rw [hk.mem]; exact h.cs,
    h.al, by rw [h1]; exact h.no, h.co, by rw [h1, hk.mem]; exact h.nz⟩

theorem Ctx.lt [Kraken.Labels] {Ok : BitVec 64 → Prop} {b n : Nat} {m : MachineData} (h : Ctx Ok b n m) :
    n < 2 ^ 64 ∧ b + n ≤ 2 ^ 64 := by
  have h1 := h.rd.2
  unfold NoWrap at h1
  rw [h.hb] at h1
  exact ⟨h.hn ▸ (reg m .rcx).isLt, h1⟩

/-- Part of the bytes of `Ok`. -/
theorem ok_at {Ok : BitVec 64 → Prop} {a p : BitVec 64} {n o k : Nat} (h : ∀ i < n, Ok (a + BitVec.ofNat 64 i))
    (hp : p.toNat = a.toNat + o) (hk : o + k ≤ n) : ∀ i < k, Ok (p + BitVec.ofNat 64 i) := fun i hi ↦ by
  have e : p = a + BitVec.ofNat 64 o := by
    apply BitVec.eq_of_toNat_eq
    have := p.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega), ← hp, Nat.mod_eq_of_lt this]
  rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

/-- **A byte of the name that a walk found to be zero**: there is none. -/
theorem byte_zero [Kraken.Labels] {m : MachineData} {b p : BitVec 64} {n o : Nat} (hrd : Rd m.dmem b n)
    (hnz : m.dmem.get? (b + BitVec.ofNat 64 o) ≠ some 0) (ho : o < n) (hp : p.toNat = b.toNat + o)
    (h : (SBool.cmp .eq .W8 (.load 0 0 1) (.lit 0)).eval (roE m [(p, 1)]) = true) : False := by
  have e : p = b + BitVec.ofNat 64 o := by
    apply BitVec.eq_of_toNat_eq
    have := p.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega), ← hp, Nat.mod_eq_of_lt this]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hrd.1 o ho)
  have hl : (Sym.load 0 0 1).eval (roE m [(p, 1)]) = BitVec.ofNat 64 x.toNat := by
    show BitVec.ofInt 64 (Int.ofBytes [(m.dmem.get? (p + BitVec.ofNat 64 0)).getD 0]) = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, e, hx, Option.getD_some]
    simp [Int.ofBytes]
  have h : (low .W8 ((Sym.load 0 0 1).eval (roE m [(p, 1)])) == low .W8 (BitVec.ofNat 64 0)) = true := h
  rw [hl, beq_iff_eq] at h
  have h : (BitVec.setWidth 8 (BitVec.ofNat 64 x.toNat)).toNat = (BitVec.setWidth 8 (BitVec.ofNat 64 0)).toNat :=
    congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
  have hb := x.toNat_lt
  refine hnz (hx.trans (congrArg some (UInt8.toNat_inj.mp ?_)))
  show x.toNat = 0
  omega

/-- `ro_walk` under a step relation that takes the steps that read `Ok` only. -/
theorem ro_walkO [Host] {tr : Steps} {Ok : BitVec 64 → Prop}
    (hlift : ∀ s P, step1Acc Ok (fun _ ↦ False) Host.exe s P → Eventually tr P s) {code : List Directive} {k : Nat}
    {jt : List (Nat × Nat)} {cuts : List Nat} (hp : NativeRustcX64.Placed code k) {i : Nat} {sizes : List Nat}
    {labels : List (Label × Nat)} {bounds : List (Sym × Nat)} {aliases : List (Sym × Nat × Int)} {vs : List RegMm}
    {lv : List Leaf} (hw : run code jt cuts i (roS sizes labels bounds aliases vs) = some lv) (hok : roOk lv = true)
    (cl : List Reg64) (hcl : lv.all (fun lf ↦ keepsR cl lf.S) = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (rg : List (BitVec 64 × Nat))
    (hz : RegionsOk sizes rg) (hlen : sizes.length = rg.length)
    (hrd : AllOf (fun r ↦ Rd st.data.dmem r.1 r.2) rg)
    (hin : AllOf (fun r ↦ ∀ i < r.2, Ok (r.1 + BitVec.ofNat 64 i)) rg)
    (hl : AllOf (fun p ↦ (roE st.data rg).base p.2 = (Kraken.Labels.label! p.1).toBitVec) labels)
    (hb : AllOf (fun p ↦ (p.1.eval (roE st.data rg)).toNat < p.2) bounds)
    (ha : AllOf (fun p ↦ p.1.eval (roE st.data rg) = (roE st.data rg).base p.2.1 + BitVec.ofInt 64 p.2.2) aliases)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', (∀ r v, lf.S.reg r = some v → reg st'.data r = v.eval (roE st.data rg)) →
      CondsOk (roE st.data rg) lf.conds → lf.stop.Ok (roE st.data rg) k st' → Kp cl st.data st'.data →
      Eventually tr R st') lv) : Eventually tr R st := by
  have hwf := roE_wf hrd
  have ho := List.all_eq_true.mp hok
  obtain ⟨m, pc⟩ := st
  have hpc : pc = Host.addrOf (k + i) := hpc
  subst hpc
  refine Eventually.thenR hlift (run_reachesAcc hp hw hwf (fun lf hlf ↦ ?_) (roE_match hz hlen hl hb ha)
    (fun _ b n h ↦ mem_of_allOf hin (List.mem_of_getElem? h)) fun r b n h hr ↦
      absurd (List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1) hr) fun st' ⟨lf, hlf, h⟩ ↦ ?_
  · have := ho lf hlf
    obtain ⟨c, s, stop⟩ := lf
    cases stop <;> first | trivial | simp at this
  · obtain ⟨hm, hc, hs⟩ := h
    have he : lf.S.mem = [] := by
      have := ho lf hlf
      simp only [Bool.and_eq_true, List.isEmpty_iff] at this
      exact this.1
    refine mem_of_allOf cont hlf st' (fun r v h ↦ hm.regs r v h) hc hs ⟨hm.dmem_eq_ro hwf he, hm.df, fun r hr ↦ ?_⟩
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcl lf hlf) r (mem_allRegs r)
    rw [hr, Bool.false_or, beq_iff_eq] at h1
    exact hm.regs r _ h1

section
variable [Host] {tr : Steps} {Ok : BitVec 64 → Prop} {k b n : Nat} {st : MachineState}

/-- **The start.** -/
theorem start (hlift : ∀ s P, step1Acc Ok (fun _ ↦ False) Host.exe s P → Eventually tr P s)
    (hp : NativeRustcX64.Placed code k) (h : Ctx Ok b n st.data) (hpc : st.pc = Host.addrOf (k + 13)) :
    Eventually tr (Nx k b n (16 * n + 33) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  have hn := h.hn
  refine ro_walkO hlift hp w13 (by decide +kernel) scanCl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial
    trivial trivial ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_,
      fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl hs⟩,
      fun st' hr hc hs hk ↦ ?_, trivial⟩
  · -- up to a multiple of `8`
    have e3 := hr .rsi (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.reg .rdx) (.lit 7))
      (.lit 18446744073709551608)) (.reg .rdx)) rfl
    have e4 := hr .rdi (.lit 0) rfl
    evals at e3 e4 hc
    rw [hn] at hc
    have h16 : 16 ≤ n := by nums at hc; omega
    have x3 : (reg st'.data .rsi).toNat ≤ 7 := by rw [e3]; exact up8 (by omega) (by decide)
    have x4 : 0 < (reg st'.data .rsi).toNat := by rw [e3]; exact sub_pos hc.1
    exact .done _ ⟨hk, .inr ⟨16 * n + 32 - 0, by omega, .inr ⟨h16, _, rfl,
      .inl ⟨0, x4, x3, by rw [e4]; exact nlit (by omega), hs, rfl⟩⟩⟩⟩
  · -- 16 bytes at a time at once
    have e3 := hr .rsi (.lit 0) rfl
    have e4 := hr .rdi (.bin .add .W64 (.reg .rcx) (.lit 18446744073709551600)) rfl
    evals at e3 e4 hc
    rw [hn] at hc
    have h16 : 16 ≤ n := by nums at hc; omega
    exact .done _ ⟨hk, .inr ⟨16 * n + 20, by omega, .inr ⟨h16, 0, by rw [e3]; exact nlit (by omega),
      .inr (.inl ⟨by omega, by rw [e4, nneg16 (by omega), hn], hs, rfl⟩)⟩⟩⟩
  · -- a short name
    have e4 := hr .rdi (.lit 0) rfl
    evals at e4 hc
    simp only [BitVec.and_self] at hc
    rw [hn] at hc
    have h0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hc
    exact .done _ ⟨hk, .inr ⟨n - 0, by omega, .inl ⟨0, by omega, by rw [e4]; exact nlit (by omega), hs, rfl⟩⟩⟩

theorem step19 (hlift : ∀ s P, step1Acc Ok (fun _ ↦ False) Host.exe s P → Eventually tr P s)
    (hp : NativeRustcX64.Placed code k) (h : Ctx Ok b n st.data) {i : Nat} (hi : i < n)
    (h3 : (reg st.data .rdi).toNat = i)
    (hpc : st.pc = Host.addrOf (k + 19)) : Eventually tr (Nx k b n (n - i) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  have hn := h.hn
  refine ro_walkO hlift hp w19 (by decide +kernel) scanCl (by decide +kernel) hpc
    [(reg st.data .rdx + reg st.data .rdi, 1)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := i) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩
    ⟨ok_at h.no (o := i) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evals; rfl), trivial⟩
    ⟨fun _ _ hc _ _ ↦ (byte_zero (p := reg st.data .rdx + reg st.data .rdi) h.rd (h.nz _ hi) (o := i) hi (by rw [nadd (by omega)]; omega) hc.1).elim, fun st' hr hc hs hk ↦ ?_,
      fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl hs⟩, trivial⟩
  have e4 := hr .rdi (.bin .add .W64 (.reg .rdi) (.lit 1)) rfl
  have c1 := hc.1
  evals at e4 c1
  rw [ninc (by omega), hn, h3] at c1
  exact .done _ ⟨hk, .inr ⟨n - (i + 1), by omega, .inl ⟨i + 1, by omega, by rw [e4, ninc (by omega), h3], hs, rfl⟩⟩⟩

theorem step40 (hlift : ∀ s P, step1Acc Ok (fun _ ↦ False) Host.exe s P → Eventually tr P s)
    (hp : NativeRustcX64.Placed code k) (h : Ctx Ok b n st.data) (h16 : 16 ≤ n) {e i : Nat}
    (he : (reg st.data .rsi).toNat = e) (hi : i < e) (he7 : e ≤ 7) (h3 : (reg st.data .rdi).toNat = i)
    (hpc : st.pc = Host.addrOf (k + 40)) : Eventually tr (Nx k b n (16 * n + 32 - i) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  have hn := h.hn
  refine ro_walkO hlift hp w40 (by decide +kernel) scanCl (by decide +kernel) hpc
    [(reg st.data .rdx + reg st.data .rdi, 1)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := i) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩
    ⟨ok_at h.no (o := i) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evals; rfl), trivial⟩
    ⟨fun _ _ hc _ _ ↦ (byte_zero (p := reg st.data .rdx + reg st.data .rdi) h.rd (h.nz _ (by omega)) (o := i) (by omega) (by rw [nadd (by omega)]; omega) hc.1).elim, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_,
      fun st' hr hc hs hk ↦ ?_, trivial⟩ <;>
    have x3 : (reg st'.data .rsi).toNat = e := (congrArg BitVec.toNat (hr .rsi (.reg .rsi) rfl)).trans he
  · have e4 := hr .rdi (.bin .add .W64 (.reg .rdi) (.lit 1)) rfl
    have c1 := hc.1
    evals at e4 c1
    rw [ninc (by omega), he, h3] at c1
    exact .done _ ⟨hk, .inr ⟨16 * n + 32 - (i + 1), by omega, .inr ⟨h16, e, x3,
      .inl ⟨i + 1, by omega, he7, by rw [e4, ninc (by omega), h3], hs, rfl⟩⟩⟩⟩
  · exact .done _ ⟨hk, .inr ⟨16 * (n - e) + 3, by omega, .inr ⟨h16, e, x3,
      .inr (.inr (.inr (.inl ⟨by omega, hs, rfl⟩)))⟩⟩⟩
  · have e4 := hr .rdi (.bin .add .W64 (.reg .rcx) (.lit 18446744073709551600)) rfl
    have c1 := hc.1
    evals at e4 c1
    rw [nneg16 (by omega), hn, he] at c1
    exact .done _ ⟨hk, .inr ⟨16 * n + 20, by omega, .inr ⟨h16, e, x3,
      .inr (.inl ⟨by omega, by rw [e4, nneg16 (by omega), hn], hs, rfl⟩)⟩⟩⟩

theorem step49 (hlift : ∀ s P, step1Acc Ok (fun _ ↦ False) Host.exe s P → Eventually tr P s)
    (hp : NativeRustcX64.Placed code k) (h : Ctx Ok b n st.data) (h16 : 16 ≤ n) {e : Nat}
    (he : (reg st.data .rsi).toNat = e) (hle : e + 16 ≤ n) (h3 : (reg st.data .rdi).toNat = n - 16)
    (hpc : st.pc = Host.addrOf (k + 49)) : Eventually tr (Nx k b n (16 * n + 20) st) st := by
  refine ro_walkO hlift hp w49 (by decide +kernel) scanCl (by decide +kernel) hpc [(tnConst, 16)] ⟨rfl, trivial⟩ rfl
    ⟨h.cs, trivial⟩ ⟨h.co, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial ⟨fun st' hr hc hs hk ↦ ?_, trivial⟩
  · -- the constant's alignment
    have h15 : ((Sym.bin .and .W64 (.ptr 0 0) (.lit 15)).eval (roE st.data [(tnConst, 16)])) =
        tnConst &&& BitVec.ofNat 64 15 := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show (tnConst + BitVec.ofInt 64 0) &&& _ = _
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    show ((Sym.bin .and .W64 (.ptr 0 0) (.lit 15)).eval _).toNat < 1
    rw [h15, BitVec.toNat_and, nlit (by omega), show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := h.al
    omega
  · exact .done _ ⟨hk, .inr ⟨16 * (n - e) + 4, by omega, .inr ⟨h16, e,
      (congrArg BitVec.toNat (hr .rsi (.reg .rsi) rfl)).trans he, .inr (.inr (.inl ⟨hle,
        (congrArg BitVec.toNat (hr .rdi (.reg .rdi) rfl)).trans h3, hs, rfl⟩))⟩⟩⟩

theorem step53 (hlift : ∀ s P, step1Acc Ok (fun _ ↦ False) Host.exe s P → Eventually tr P s)
    (hp : NativeRustcX64.Placed code k) (h : Ctx Ok b n st.data) (h16 : 16 ≤ n) {e : Nat}
    (he : (reg st.data .rsi).toNat = e) (hle : e + 16 ≤ n) (h3 : (reg st.data .rdi).toNat = n - 16)
    (hpc : st.pc = Host.addrOf (k + 53)) : Eventually tr (Nx k b n (16 * (n - e) + 4) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  refine ro_walkO hlift hp w53 (by decide +kernel) scanCl (by decide +kernel) hpc
    [(reg st.data .rdx + reg st.data .rsi, 16)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := e) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩
    ⟨ok_at h.no (o := e) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evals; rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, trivial⟩
  · exact .done _ ⟨hk, .inr ⟨16 * (n - e) + 3, by omega, .inr ⟨h16, e,
      (congrArg BitVec.toNat (hr .rsi (.reg .rsi) rfl)).trans he, .inr (.inr (.inr (.inl ⟨by omega, hs, rfl⟩)))⟩⟩⟩
  all_goals
    have x0 : (BitVec.ofNat 64 16 + reg st.data .rsi).toNat = e + 16 := by
      rw [nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]; omega
    have e3 := hr .rsi (.bin .add .W64 (.lit 16) (.reg .rsi)) rfl
    have c1 := hc.1
    evals at e3 c1
  · rw [x0, h3] at c1
    exact .done _ ⟨hk, .inr ⟨16 * (n - (e + 16)) + 4, by omega, .inr ⟨h16, e + 16, by rw [e3]; exact x0,
      .inr (.inr (.inl ⟨by omega, (congrArg BitVec.toNat (hr .rdi (.reg .rdi) rfl)).trans h3, hs, rfl⟩))⟩⟩⟩
  · exact .done _ ⟨hk, .inr ⟨16 * (n - (e + 16)) + 3, by omega, .inr ⟨h16, e + 16, by rw [e3]; exact x0,
      .inr (.inr (.inr (.inl ⟨by omega, hs, rfl⟩)))⟩⟩⟩

theorem step66 (hlift : ∀ s P, step1Acc Ok (fun _ ↦ False) Host.exe s P → Eventually tr P s)
    (hp : NativeRustcX64.Placed code k) (h : Ctx Ok b n st.data) (h16 : 16 ≤ n) {e : Nat}
    (he : (reg st.data .rsi).toNat = e) (hle : e ≤ n) (hpc : st.pc = Host.addrOf (k + 66)) :
    Eventually tr (Nx k b n (16 * (n - e) + 3) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  have hn := h.hn
  refine ro_walkO hlift hp w66 (by decide +kernel) scanCl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial
    trivial trivial ⟨fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl hs⟩, fun st' hr hc hs hk ↦ ?_, trivial⟩
  have e1 := hr .r9 (.bin .add .W64 (.reg .rdx) (.reg .rsi)) rfl
  have e2 := hr .r8 (.bin .sub .W64 (.reg .rcx) (.reg .rsi)) rfl
  have e3 := hr .rdi (.lit 0) rfl
  have c1 := hc.1
  evals at e1 e2 e3 c1
  rw [hn, he] at c1
  exact .done _ ⟨hk, .inr ⟨16 * (n - e - 0) + 2, by omega, .inr ⟨h16, e,
    (congrArg BitVec.toNat (hr .rsi (.reg .rsi) rfl)).trans he, .inr (.inr (.inr (.inr ⟨0, by omega,
      by rw [e3]; exact nlit (by omega), by rw [e1, nadd (by omega)]; omega, by rw [e2, nsub (by omega)]; omega, hs,
      rfl⟩)))⟩⟩⟩

theorem step73 (hlift : ∀ s P, step1Acc Ok (fun _ ↦ False) Host.exe s P → Eventually tr P s)
    (hp : NativeRustcX64.Placed code k) (h : Ctx Ok b n st.data) (h16 : 16 ≤ n) {e i : Nat}
    (he : (reg st.data .rsi).toNat = e) (hi : e + i < n) (h3 : (reg st.data .rdi).toNat = i)
    (h4 : (reg st.data .r9).toNat = b + e) (h5 : (reg st.data .r8).toNat = n - e)
    (hpc : st.pc = Host.addrOf (k + 73)) :
    Eventually tr (Nx k b n (16 * (n - e - i) + 2) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  refine ro_walkO hlift hp w73 (by decide +kernel) scanCl (by decide +kernel) hpc
    [(reg st.data .r9 + reg st.data .rdi, 1)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := e + i) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩
    ⟨ok_at h.no (o := e + i) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evals; rfl), trivial⟩
    ⟨fun _ _ hc _ _ ↦ (byte_zero (p := reg st.data .r9 + reg st.data .rdi) h.rd (h.nz _ hi) (o := e + i) hi (by rw [nadd (by omega)]; omega) hc.1).elim, fun st' hr hc hs hk ↦ ?_,
      fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl hs⟩, trivial⟩
  have e4 := hr .rdi (.bin .add .W64 (.reg .rdi) (.lit 1)) rfl
  have c1 := hc.1
  evals at e4 c1
  rw [ninc (by omega), h5, h3] at c1
  exact .done _ ⟨hk, .inr ⟨16 * (n - e - (i + 1)) + 2, by omega, .inr ⟨h16, e,
    (congrArg BitVec.toNat (hr .rsi (.reg .rsi) rfl)).trans he, .inr (.inr (.inr (.inr ⟨i + 1, by omega,
      by rw [e4, ninc (by omega), h3], (congrArg BitVec.toNat (hr .r9 (.reg .r9) rfl)).trans h4,
      (congrArg BitVec.toNat (hr .r8 (.reg .r8) rfl)).trans h5, hs, rfl⟩)))⟩⟩⟩

/-- **One step of the search.** -/
theorem step (hlift : ∀ s P, step1Acc Ok (fun _ ↦ False) Host.exe s P → Eventually tr P s)
    (hp : NativeRustcX64.Placed code k) (h : Ctx Ok b n st.data) {μ : Nat} (ha : At k b n μ st) :
    Eventually tr (Nx k b n μ st) st := by
  rcases ha with ⟨i, hi, h3, hpc, rfl⟩ | ⟨h16, e, he, ⟨i, hi, he7, h3, hpc, rfl⟩ | ⟨hle, h3, hpc, rfl⟩ |
    ⟨hle, h3, hpc, rfl⟩ | ⟨hle, hpc, rfl⟩ | ⟨i, hi, h3, h4, h5, hpc, rfl⟩⟩
  · exact step19 hlift hp h hi h3 hpc
  · exact step40 hlift hp h h16 he hi he7 h3 hpc
  · exact step49 hlift hp h h16 he hle h3 hpc
  · exact step53 hlift hp h h16 he hle h3 hpc
  · exact step66 hlift hp h h16 he hle hpc
  · exact step73 hlift hp h h16 he hi h3 h4 h5 hpc

/-- **The search ends**, with memory as it was. -/
theorem scan (hlift : ∀ s P, step1Acc Ok (fun _ ↦ False) Host.exe s P → Eventually tr P s)
    (hp : NativeRustcX64.Placed code k) (h : Ctx Ok b n st.data) (hpc : st.pc = Host.addrOf (k + 13)) :
    Eventually tr (fun st' ↦ Kp scanCl st.data st'.data ∧ Done k st') st := by
  refine Eventually.bindR (start hlift hp h hpc) fun s1 ⟨hk1, h1⟩ ↦ ?_
  rcases h1 with h1 | ⟨μ, -, h1⟩
  · exact .done _ ⟨hk1, h1⟩
  exact loop (fun μ s ↦ Kp scanCl st.data s.data ∧ At k b n μ s)
    (fun μ s hs ↦ (step hlift hp (h.kp hs.1) hs.2).monoR fun s' h' ↦
      h'.2.imp (fun hd ↦ ⟨hs.1.trans h'.1, hd⟩) fun ⟨μ', hμ, ha⟩ ↦ ⟨μ', hμ, hs.1.trans h'.1, ha⟩) ⟨hk1, h1⟩

#guard_axioms scan

end

end

end ProverAsm.Runtime.Spawn.ThreadNew
