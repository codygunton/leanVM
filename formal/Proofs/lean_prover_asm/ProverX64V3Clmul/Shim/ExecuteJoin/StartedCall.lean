import ProverX64V3Clmul.Shim.ExecuteJoin.StartedRefused
import ProverAsm.Heavy

/-!
# The entry's code from `start`'s return with a program to the call of `cpu::execute::execute` (x86-64)

**`started_call`**: the code checks the output's buffer, copies the program, the public input and the witness's `Vec` in its own frame and calls `cpu::execute::execute` (`Copied`). For a legal call the buffer passes the check.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff stackOk_mapped)
open ProverAsm.Runtime.Hrk (eq64 walk_run rets_ok wfRo_split load_word load_reg)

set_option Elab.async false

/-- After `start`, with a program in the slot. Region `0`: the frame of 976 bytes and the return address. Region `1`: the output. -/
def okS : SState := init [984, 32] [(.rsp, .ptr 0 8)] [] [alignFactAt 0 40 16] [(.load 0 312 8, 1, 0)]

sym_walk wOk := run ProverX64V3Clmul.Prove.LeanvmProverExecute.code ProverX64V3Clmul.Prove.LeanvmProverExecute.jumpTargets [61, 177] 12 okS

private theorem rl0 (a : BitVec 64) : BitVec.setWidth 8 (a.replaceLow (0#8)) = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
  rw [show i < 64 by omega |> decide_eq_true]
  exact (BitVec.getLsbD_append ..).trans (by simp [hi])

/-- A byte that two cleared bytes make is 0. -/
private theorem or8 (a b : BitVec 64) : CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 a 0#64) (BinOp.apply .merge .W8 b 0#64)) 0#64 = true := by
  simp only [CmpOp.apply, BinOp.apply, low, ext]
  rw [show BitVec.setWidth Width.W8.bits (a.replaceLow (BitVec.setWidth Width.W8.bits 0#64)) = 0#8 from rl0 a, show BitVec.setWidth Width.W8.bits (b.replaceLow (BitVec.setWidth Width.W8.bits 0#64)) = 0#8 from rl0 b]
  decide

/-- The two tests of the buffer in one byte. -/
private theorem test8 (a b : BitVec 64) {p q : Bool} (hp : p = false) (hq : q = false) :
    CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 a (if p then 1#64 else 0#64)) (BinOp.apply .merge .W8 b (if q then 1#64 else 0#64))) 0#64 = true := by
  rw [hp, hq]
  exact or8 a b

/-- The alignment test of an aligned address gives 0. -/
private theorem and8 (a : BitVec 64) (h : a.toNat % 8 = 0) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 a 7#64) 0#64 = true := by
  simp only [CmpOp.apply, BinOp.apply, low, ext]
  have : BitVec.setWidth 8 a &&& BitVec.setWidth 8 7#64 = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (BitVec.setWidth 8 7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (0#8).toNat = 0 from rfl]
    omega
  rw [show BitVec.setWidth Width.W8.bits a &&& BitVec.setWidth Width.W8.bits 7#64 = 0#8 from this]
  decide

/-- A number of 32 bits has no higher part. -/
private theorem shr32 (n : Nat) (h : n < 2 ^ 32) : BinOp.apply .shr .W64 (BitVec.ofNat 64 n) 32#64 = 0#64 := by
  simp only [BinOp.apply, low, ext]
  rw [show shiftCount Width.W64 32#64 = 32 by decide]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.setWidth 64 ((BitVec.setWidth 64 (BitVec.ofNat 64 n)) >>> 32)).toNat = 0
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

section
variable [Kraken.Labels] {env : Env} {buf : BitVec 64} {cap : Nat}

/-- **The code's test of the capacity's high half** is negative. -/
theorem check_width (hwid : cap < 2 ^ 32) (hC : (Sym.load 1 8 8).eval env = BitVec.ofNat 64 cap) : ¬ ((SBool.cmp .eq .W64 (.bin .shr .W64 (.load 1 8 8) (.lit 32)) (.lit 0)).not.eval env = true) := by
  have shr0 : (Sym.bin .shr .W64 (.load 1 8 8) (.lit 32)).eval env = 0#64 := by
    show BinOp.apply .shr .W64 ((Sym.load 1 8 8).eval env) 32#64 = 0#64
    rw [hC]
    exact shr32 _ hwid
  show ¬ ((!(CmpOp.apply .eq .W64 ((Sym.bin .shr .W64 (.load 1 8 8) (.lit 32)).eval env) 0#64)) = true)
  rw [shr0]
  decide

/-- **The code's test of the buffer** is negative for an aligned address other than 0. -/
theorem check_buf (hP : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 buf.toNat) (b1 : buf ≠ 0) (b2 : buf.toNat % 8 = 0) :
    ¬ ((SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.load 1 0 8) (.ite (SBool.cmp .eq .W8 (.bin .and .W8 (.load 1 0 8) (.lit 7)) (.lit 0)).not (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.bin .shr .W64 (.load 1 8 8) (.lit 32)) (.ite (.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)) (.lit 1) (.lit 0)))) (.lit 0)).not.eval env = true) := fun h ↦ by
  have e1 : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 1 0 8) (.lit 7)) (.lit 0)).eval env = true := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 ((Sym.load 1 0 8).eval env) 7#64) 0#64 = true
    rw [hP]
    exact and8 _ (by rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have e2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)).eval env = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 0 8).eval env) ((Sym.load 1 0 8).eval env)) 0#64 = false
    rw [hP, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [CmpOp.apply, BinOp.apply, ext_W64, low_W64, BitVec.and_self]
    exact beq_eq_false_iff_ne.mpr b1
  have h1 := test8 ((Sym.load 1 0 8).eval env) ((Sym.bin .shr .W64 (.load 1 8 8) (.lit 32)).eval env) (p := !(SBool.cmp .eq .W8 (.bin .and .W8 (.load 1 0 8) (.lit 7)) (.lit 0)).eval env) (by rw [e1]; rfl) e2
  have h2 : (!(CmpOp.apply .eq .W8 _ 0#64)) = true := h
  exact absurd (h1.symm.trans (Bool.not_eq_true' _ ▸ h2 : _ = false)) (by decide)

/-- The code sees a capacity other than 0. -/
theorem check_cap (hC : (Sym.load 1 8 8).eval env = BitVec.ofNat 64 cap) (h0 : ¬ cap ≠ 0) : ¬ ((SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 8 8) (.load 1 8 8)) (.lit 0)).eval env = false) := fun h ↦ by
  have h0 : cap = 0 := Decidable.not_not.mp h0
  revert h
  show ¬ (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 8 8).eval env) ((Sym.load 1 8 8).eval env)) 0#64 = false)
  rw [hC, h0]
  decide

end

/-- The state has copied `n` bytes of the frame from `s` to `o`. -/
def copyB (S : SState) (o s n : Nat) : Bool :=
  (List.range n).all fun i ↦ match findWrite 0 (o + i) S.mem with
    | some (.load 0 a w, t) => a + t == s + i && decide (t < w) && decide (w ≤ 8)
    | _ => false

theorem copyB_spec [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {b : BitVec 64} {sz o s n : Nat} (hb : env.regions[0]? = some (b, sz)) (ho : o + n ≤ sz) (hs : Mapped env.mem0 (b + BitVec.ofNat 64 s) n)
    (h : copyB S o s n = true) : ∀ i < n, m.dmem.get? (b + BitVec.ofNat 64 (o + i)) = env.mem0.get? (b + BitVec.ofNat 64 (s + i)) := fun i hi ↦ by
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  revert h1
  split
  · rename_i a w t hw
    intro h1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨h2, h3⟩, h4⟩ := h1
    have h5 := hs i hi
    rw [ProverAsm.Runtime.add_ofNat_add] at h5
    rw [hm.mem 0 b sz hb (o + i) (by omega), memByte, hw]
    show some (NativeRustcX64.Sym.byteOf ((Sym.load 0 a w).eval env) t) = _
    rw [Sym.eval, byteOf_load h3 h4, Env.base_eq hb, h2]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h5
    rw [hv]
    rfl
  · intro h1
    cases h1

section
variable [Host] {c : Call} {k : Nat} {m1 d m2 : MachineData} {σ : RtState} {M : BitVec 64 → Prop} {t : Option GPowHdr}

/-- **The state at the call of `cpu::execute::execute`**, from the state `d` at `start`'s return. -/
structure Copied (c : Call) (k : Nat) (d m2 : MachineData) : Prop where
  rsp : rspOf m2 = rspOf c.m - 976#64
  ret : retOf m2 = Host.addrOf (k + 61)
  df : m2.df = d.df
  rdi : reg m2 .rdi = c.base + 64#64
  rsi : reg m2 .rsi = c.base + 704#64
  r8 : reg m2 .r8 = c.base + 656#64
  rdx : reg m2 .rdx = BitVec.ofNat 64 (fieldOf d.dmem (c.base + 64#64) 28)
  rcx : reg m2 .rcx = BitVec.ofNat 64 (fieldOf d.dmem (c.base + 64#64) 29)
  r15 : reg m2 .r15 = reg c.m .rsi
  kept : NativeRustcX64.Kept d.dmem m2.dmem
  same : ∀ q : BitVec 64, ¬ ((rspOf c.m).toNat - 976 ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat - 912) → ¬ ((rspOf c.m).toNat - 312 ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat - 48) → m2.dmem.get? q = d.dmem.get? q
  program : ∀ i < 216, m2.dmem.get? (c.base + BitVec.ofNat 64 (704 + i)) = d.dmem.get? (c.base + BitVec.ofNat 64 (64 + i))
  input : ∀ i < 48, m2.dmem.get? (c.base + BitVec.ofNat 64 (656 + i)) = d.dmem.get? (c.base + BitVec.ofNat 64 (312 + i))
  vec : ∀ i < 24, m2.dmem.get? (c.base + BitVec.ofNat 64 (32 + i)) = d.dmem.get? (c.base + BitVec.ofNat 64 (280 + i))
  len : ∀ i < 8, m2.dmem.get? (c.base + BitVec.ofNat 64 (8 + i)) = d.dmem.get? (c.base + BitVec.ofNat 64 (296 + i))
  ptr : ∀ i < 8, m2.dmem.get? (c.base + BitVec.ofNat 64 (24 + i)) = d.dmem.get? (c.base + BitVec.ofNat 64 (288 + i))

/-- What the walk's state at the call has. -/
def callB (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 0 72) && S.reg .rsi == some (.ptr 0 712) && S.reg .r8 == some (.ptr 0 664) && S.reg .rdx == some (.load 0 296 8) && S.reg .rcx == some (.load 0 304 8) &&
    S.reg .r15 == some (.load 0 312 8) && copyB S 712 72 216 && copyB S 664 320 48 && copyB S 40 288 24 && copyB S 16 304 8 && copyB S 32 296 8

/-- **The walk's state at the call**, in the machine. -/
theorem copied_of (L : StartLeft c m1 d σ t) (hc : c.Legal) {env : Env} (he : env = Env.ofMachine d [(rspOf c.m - 976#64, 984), (reg c.m .rsi, 32)] (fun _ ↦ 0) (Host.addrOf (k + 61)).toBitVec) {S : SState} (hS : callB S = true)
    (h15 : (Sym.load 0 312 8).eval env = reg c.m .rsi) (hm : Match env S m2) (hret : retOf m2 = Host.addrOf (k + 61)) (hk : NativeRustcX64.Kept d.dmem m2.dmem) (hs : SameOutside d.dmem m2.dmem (InLim env [(0, 0, 64), (0, 664, 928)])) : Copied c k d m2 := by
  simp only [callB, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := hS
  have g1 := hc.run.1.1
  have g2 := hc.run.1.2.1
  have hroom := hc.room.start
  have hS : 976 ≤ c.n := by unfold entryFrame at hroom; omega
  have hb : (rspOf c.m - 976#64).toNat = (rspOf c.m).toNat - 976 := toNat_sub_of_le (S := 976) (by omega)
  have hmap : Mapped d.dmem (rspOf c.m - 976#64) 984 := fun i hi ↦ by
    have hq : scratchRet c.m c.n (rspOf c.m - 976#64 + BitVec.ofNat 64 i) := by
      rw [scratchRet_iff g1 g2, toNat_add_of_lt (by omega)]
      omega
    exact (L.mapped _ (stackOk_mapped hc.run.1 hq) (hc.run.2.2.2.1 _ hq)).1
  have hr0 : env.regions[0]? = some (rspOf c.m - 976#64, 984) := by rw [he]; rfl
  have hm0 : env.mem0 = d.dmem := by rw [he]; rfl
  have eb : ∀ o, rspOf c.m - 976#64 + BitVec.ofNat 64 (8 + o) = c.base + BitVec.ofNat 64 o := fun o ↦ by
    unfold Call.base
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    bv_omega
  have at_ : ∀ {r : Reg64} {o : Nat}, S.reg r = some (.ptr 0 o) → reg m2 r = rspOf c.m - 976#64 + BitVec.ofNat 64 o := fun h ↦ by
    rw [show reg m2 _ = _ from hm.regs _ _ h]
    show env.base 0 + BitVec.ofInt 64 _ = _
    rw [Env.base_eq hr0, BitVec.ofInt_natCast]
  have cp : ∀ {o s n : Nat}, copyB S (8 + o) (8 + s) n = true → 8 + o + n ≤ 984 → 8 + s + n ≤ 984 → ∀ i < n, m2.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) = d.dmem.get? (c.base + BitVec.ofNat 64 (s + i)) := fun {o s n} h h1 h2 i hi ↦ by
    have := copyB_spec hm hr0 h1 (fun j hj ↦ by rw [hm0, ProverAsm.Runtime.add_ofNat_add]; exact hmap _ (by omega)) h i hi
    rwa [hm0, Nat.add_assoc, Nat.add_assoc, eb, eb] at this
  have fld : ∀ {o j : Nat}, o = 72 + 8 * j → o + 8 ≤ 984 → (Sym.load 0 o 8).eval env = BitVec.ofNat 64 (fieldOf d.dmem (c.base + 64#64) j) := fun {o j} ho hle ↦ by
    have e : rspOf c.m - 976#64 + BitVec.ofNat 64 o = c.base + 64#64 + BitVec.ofNat 64 (8 * j) := by
      rw [ho, show 72 + 8 * j = 8 + (64 + 8 * j) by omega, eb, BitVec.ofNat_add, ← BitVec.add_assoc]
    subst he
    refine load_word (env := Env.ofMachine d _ _ _) e (ProverAsm.Runtime.Hrk.wordAt_self fun i hi ↦ ?_)
    rw [← e, ProverAsm.Runtime.add_ofNat_add]
    exact hmap _ (by omega)
  have c64 : c.base + 64#64 = rspOf c.m - 976#64 + BitVec.ofNat 64 72 := (eb 64).symm
  exact {
    rsp := (at_ (o := 0) r1).trans (BitVec.add_zero _)
    ret := hret
    df := hm.df.trans (by rw [he]; rfl)
    rdi := (at_ (o := 72) r2).trans (eb 64)
    rsi := (at_ (o := 712) r3).trans (eb 704)
    r8 := (at_ (o := 664) r4).trans (eb 656)
    rdx := (hm.regs _ _ r5).trans (fld (j := 28) rfl (by decide))
    rcx := (hm.regs _ _ r6).trans (fld (j := 29) rfl (by decide))
    r15 := (hm.regs _ _ r7).trans h15
    kept := hk
    same := fun q h1 h2 ↦ hs q fun ⟨x, hx, b, sz, hb', h3, h4⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
      · rw [hr0] at hb'
        cases hb'
        simp only at h3 h4
        omega
    program := cp (o := 704) (s := 64) c1 (by decide) (by decide)
    input := cp (o := 656) (s := 312) c2 (by decide) (by decide)
    vec := cp (o := 32) (s := 280) c3 (by decide) (by decide)
    len := cp (o := 8) (s := 296) c4 (by decide) (by decide)
    ptr := cp (o := 24) (s := 288) c5 (by decide) (by decide) }

/-- **The code from `start`'s return with a program** to the call of `cpu::execute::execute`. `h30`: the slot has the output's address. -/
theorem started_call (L : StartLeft c m1 d σ t) (hc : c.Legal) (hp : Placed Prove.LeanvmProverExecute.code k) {st : MachineState} (hd : st.data = d) (hpc : st.pc = Host.addrOf (k + 12)) (hsp : rspOf d = c.base) (h0 : fieldOf d.dmem (c.base + 64#64) 0 ≠ 2 ^ 64 - 1)
    (h30 : fieldOf d.dmem (c.base + 64#64) 30 = (reg c.m .rsi).toNat) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! executeCoreLabel ∧ Copied c k d st'.data) st := by
  subst hd
  have g1 := hc.run.1.1
  have g2 := hc.run.1.2.1
  have hroom := hc.room.start
  have hS : 976 ≤ c.n := by unfold entryFrame at hroom; omega
  have hb : (rspOf c.m - 976#64).toNat = (rspOf c.m).toNat - 976 := toNat_sub_of_le (S := 976) (by omega)
  have hst : ∀ i < 984, scratchRet c.m c.n (rspOf c.m - 976#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_iff g1 g2, toNat_add_of_lt (by omega)]
    omega
  have hmap : Mapped st.data.dmem (rspOf c.m - 976#64) 984 := fun i hi ↦ (L.mapped _ (stackOk_mapped hc.run.1 (hst i hi)) (hc.run.2.2.2.1 _ (hst i hi))).1
  have hw : NoWrap (rspOf c.m - 976#64) 984 := by show (rspOf c.m - 976#64).toNat + 984 ≤ 2 ^ 64; omega
  obtain ⟨-, -, o3, o4, o5⟩ := hc.output
  have hom : ∀ i < 32, (c.m.dmem.get? (reg c.m .rsi + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
    by_cases h16 : i < 16
    · have hw := (o3.2 (i / 8) (by simp; omega)).2.1 (i % 8) (by simp [leBytes]; omega)
      rw [at', ProverAsm.Runtime.add_ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at hw
      rw [hw]
      rfl
    · have := o4 (i - 16) (by omega)
      rwa [at', ProverAsm.Runtime.add_ofNat_add, show 16 + (i - 16) = i by omega] at this
  have hoo : ∀ i < 32, ¬ scratchRet c.m c.n (reg c.m .rsi + BitVec.ofNat 64 i) ∧ ¬ c.σ.own (reg c.m .rsi + BitVec.ofNat 64 i) := fun i hi ↦ (hc.out _ (inRange_add hi)).2
  let env : Env := Env.ofMachine st.data [(rspOf c.m - 976#64, 984), (reg c.m .rsi, 32)] (fun _ ↦ 0) (Host.addrOf (k + 61)).toBitVec
  have hap : Apart (rspOf c.m - 976#64) 984 (reg c.m .rsi) 32 := ProverAsm.Runtime.Hrk.apart_of_off (by decide) (by decide) hw hc.outWrap fun i hi hin ↦ (hc.out _ hin).2.1 (hst i hi)
  have hwf : env.WFRo := wfRo_split [(rspOf c.m - 976#64, 984), (reg c.m .rsi, 32)] [] rfl rfl (fun r hr ↦ by
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hmap, hw⟩
    · exact ⟨fun i hi ↦ (L.mapped _ (hom i hi) (hoo i hi).2).1, hc.outWrap⟩) (List.pairwise_pair.mpr hap) nofun
  have h15 : (Sym.load 0 312 8).eval env = reg c.m .rsi := by
    have e : rspOf c.m - 976#64 + BitVec.ofNat 64 312 = c.base + 64#64 + BitVec.ofNat 64 (8 * 30) := by unfold Call.base; bv_omega
    have h := load_word (env := env) (r := 0) (off := 312) e (ProverAsm.Runtime.Hrk.wordAt_self (n := 8) (d := st.data.dmem) (a := c.base + 64#64 + BitVec.ofNat 64 (8 * 30)) fun i hi ↦ by
      rw [← e, ProverAsm.Runtime.add_ofNat_add]
      exact hmap _ (by omega))
    rw [show wordOf st.data.dmem (c.base + 64#64 + BitVec.ofNat 64 (8 * 30)) 8 = (reg c.m .rsi).toNat from h30] at h
    exact h.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hal : ((alignFactAt 0 40 16).1.eval env).toNat < (alignFactAt 0 40 16).2 := by
    have ha := hc.align
    show (BinOp.apply .and .W64 (rspOf c.m - 976#64 + 40#64) (BitVec.ofNat 64 (16 - 1))).toNat < 1
    simp only [BinOp.apply, ext_W64, low_W64, show (16 - 1 : Nat) = 15 from rfl]
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (rspOf c.m - 976#64 + 40#64).toNat = _ from toNat_add_of_lt (a := rspOf c.m - 976#64) (i := 40) (by omega)]
    omega
  have hm0 : Match env okS st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (by show rspOf c.m - 968#64 = rspOf c.m - 976#64 + 8#64; bv_omega), trivial⟩ (labels := []) trivial (bounds := [_]) ⟨hal, trivial⟩ (aliases := [_]) ⟨h15.trans (BitVec.add_zero _).symm, trivial⟩
  -- the output's words
  have word : ∀ (j v : Nat), j < 2 → NatAt (fun _ ↦ True) c.m.dmem (at' (reg c.m .rsi) (8 * j)) 8 v → v < 2 ^ 64 → (Sym.load 1 (8 * j) 8).eval env = BitVec.ofNat 64 v := fun j v hj h hv ↦ by
    refine load_word (env := env) (r := 1) (off := 8 * j) (a := reg c.m .rsi + BitVec.ofNat 64 (8 * j)) rfl ?_
    refine (ProverX64V3Clmul.KeccakGkr.Prove.wordAt_of_natAt h).of_agree fun i hi ↦ ?_
    rw [at', ProverAsm.Runtime.add_ofNat_add]
    have hi' : 8 * j + i < 16 := by omega
    refine L.same _ (hom _ (by omega)) (hoo _ (by omega)).2 (fun hq ↦ ?_) (fun hq ↦ (hoo _ (by omega)).1 (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _))) fun hq ↦ ?_
    · obtain ⟨r, hr, hx⟩ := stat_image (written_stat hq)
      exact hc.apart _ (.inr (.inl (inRange_add (by omega)))) (.inr ⟨r, (List.mem_append.1 hr).elim (fun h ↦ List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _), hx⟩)
    · have hnw := hc.outWrap
      unfold NoWrap at hnw
      rw [at', Sym.inRange_iff (by rw [toNat_add_of_lt (by omega)]; omega), toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)] at hq
      omega
  have hwid := hc.width
  have hP : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 c.buf.toNat := word 0 _ (by decide) (o3.2 0 (by simp)) c.buf.isLt
  have hC : (Sym.load 1 8 8).eval env = BitVec.ofNat 64 c.cap := word 1 _ (by decide) (o3.2 1 (by simp)) (by omega)
  have big := check_width hwid hC
  have ok := fun h0 ↦ check_buf hP (o5 h0).1 (o5 h0).2.1
  have cap0 := check_cap hC
  have slot : (Sym.load 0 72 8).eval env = BitVec.ofNat 64 (fieldOf st.data.dmem (c.base + 64#64) 0) := by
    have e : rspOf c.m - 976#64 + BitVec.ofNat 64 72 = c.base + 64#64 + BitVec.ofNat 64 (8 * 0) := by unfold Call.base; bv_omega
    refine load_word (env := env) (r := 0) (off := 72) e (ProverAsm.Runtime.Hrk.wordAt_self fun i hi ↦ ?_)
    rw [← e, ProverAsm.Runtime.add_ofNat_add]
    exact hmap _ (by omega)
  have no : ¬ ((SBool.cmp .eq .W64 (.load 0 72 8) (.lit 18446744073709551615)).eval env = true) := fun h ↦ by
    have h := of_decide_eq_true (eq64.symm.trans h)
    rw [slot] at h
    have h := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show fieldOf st.data.dmem (c.base + 64#64) 0 < 2 ^ 64 from ProverX64V3Clmul.Shim.Drop.wordOf8_lt _ _)] at h
    exact h0 h
  refine walk_run hp wOk hwf (rets_ok (j := 61) rfl rfl) hpc hm0 [(0, 0, 64), (0, 664, 928)] (fun lf hlf ↦ ?_) fun lf hlf out g hk hs ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl | rfl <;> heavy_decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl | rfl
  · exact absurd g.2.1.1 no
  · exact absurd g.2.1.1 big
  · obtain ⟨hm, -, hpc', hret⟩ := g
    exact .done _ ⟨hpc', copied_of L hc rfl (by heavy_decide) h15 hm hret hk hs⟩
  · exact absurd g.2.1.1 (ok (by_contra fun h ↦ cap0 h g.2.1.2.1))
  · obtain ⟨hm, -, hpc', hret⟩ := g
    exact .done _ ⟨hpc', copied_of L hc rfl (by heavy_decide) h15 hm hret hk hs⟩

end

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.started_call
