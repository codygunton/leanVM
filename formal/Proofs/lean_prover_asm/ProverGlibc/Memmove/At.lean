module

public import ProverGlibc.Memmove.Common
import ProverAsm.Heavy

/-!
# The state in a block, and its steps

`At m k i ρ V C st`: the machine is at the directive `i`; the registers that the block uses have the roles `ρ`, the vector registers hold `V`, and the offsets `C` are copied. `At.ops` runs
vector moves, `At.walk` a stretch without them, `At.branch` one that ends in a two-way branch. `At.done` is the return.

`or_low` and `and_high`: what `or $(2^k-1)` and `and $-2^k` do to an address. `role`: closes an equation between a register's new value and its role.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memmove

@[expose] public section

structure At [Host] (m : MachineData) (k i : Nat) (ρ : Roles) (V : OHeld) (C : Int → Prop) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  tr : Track m st.data
  roles : ρ.Ok (F m) st.data.regs.get64
  inv : OInv (F m) V C st.data

end

public section

section
variable [Kraken.Labels] {env : Env}

theorem ev_add (a b : Sym) : (Sym.bin .add .W64 a b).eval env = (HAdd.hAdd (a.eval env) (b.eval env) : BitVec 64) := by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem ev_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval env = (HSub.hSub (a.eval env) (b.eval env) : BitVec 64) := by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem ev_reg (r : Reg64) : (Sym.reg r).eval env = env.regs r := rfl

theorem ev_lit (x : Nat) : (Sym.lit x).eval env = BitVec.ofNat 64 x := rfl

end

end

/-- `offs [...]`: `offsets`, and then linear arithmetic for each part. -/
macro "offs" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (offsets [$ls,*]; (repeat' apply And.intro) <;> (intros; omega)))

/-- `role` proves that a register's new value is its role: linear arithmetic of 64-bit numbers. -/
macro "role" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [ev_add, ev_sub, ev_reg, ev_lit, Env.ofMachine_regs, Val.val, BitVec.ofInt_add, BitVec.reduceOfInt, BitVec.ofInt_natCast, $ls,*]; bv_omega))

public section

variable [Host] {k i j : Nat} {m : MachineData} {ρ ρ' : Roles} {V V' : OHeld} {C C' : Int → Prop} {st : MachineState} {R : MachineState → Prop} {cuts : List Nat}

theorem Big.at (h : Big m k i st) : At m k i (ρ0 m) V0 (fun _ ↦ False) st := ⟨h.pc, h.tr, h.roles, h.inv⟩

theorem At.conv (h : At m k i ρ V C st) (hρ : ρ'.Ok (F m) st.data.regs.get64) (hV : ∀ r p, V' r = some p → V r = some p) (hC : ∀ j, C' j ↔ C j) : At m k i ρ' V' C' st :=
  ⟨h.pc, h.tr, hρ, h.inv.conv hV hC⟩

/-- **A run of vector moves.** -/
theorem At.ops (h : At m k i ρ V C st) (hp : Placed code k) (he : Entry m) {ops : List VOp} {n : Nat} (hops : ((code.drop i).take n).mapM vop = some ops) (hn : ops.length = n)
    (hg : OGoods (F m) ρ ops V C) (hR : ∀ st', st'.data.regs = st.data.regs → At m k (i + n) ρ (oheldAfter ρ ops V) (ocopiedAfter ρ ops C) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  exact ops_then hp hops hn he.ok h.roles h.inv hg fun m' hs hI ↦ hR _ hs.1 ⟨rfl, h.tr.sameRegs hs, by rw [hs.1]; exact h.roles, hI⟩

/-- A symbolic state that a stretch without moves may leave. -/
@[expose] def okS (S : SState) : Bool := quiet S && keepsT S

/-- **A stretch without vector moves.** -/
theorem At.walk (h : At m k i ρ V C st) (hp : Placed code k) {S : SState} {cs : List (SBool × Bool)} (hw : run code jt cuts i gprInit = some [⟨cs, S, .at j⟩]) (hS : okS S = true)
    (hρ : ∀ g : Reg64 → BitVec 64, (∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine st.data [])) → ρ'.Ok (F m) g)
    (hR : ∀ st', At m k j ρ' V C st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  simp only [okS, Bool.and_eq_true] at hS
  refine walk0 hp hw (by simp [hS.1]) ⟨trivial, trivial⟩ h.pc ⟨fun st' h' hq ↦ hR _ ⟨h'.2.2, h.tr.walk rfl h'.1 hS.2 hq.df, hρ _ h'.1.regs, h.inv.quiet hq⟩, trivial⟩

/-- **A stretch without vector moves that ends in a branch.** -/
theorem At.branch (h : At m k i ρ V C st) (hp : Placed code k) {S : SState} {c : SBool} {j1 j2 : Nat}
    (hw : run code jt cuts i gprInit = some [⟨[(c, true)], S, .at j1⟩, ⟨[(c, false)], S, .at j2⟩]) (hS : okS S = true)
    (hρ : ∀ g : Reg64 → BitVec 64, (∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine st.data [])) → ρ'.Ok (F m) g)
    (h1 : c.eval (Env.ofMachine st.data []) = true → ∀ st', At m k j1 ρ' V C st' → Eventually (step1 Host.exe) R st')
    (h2 : c.eval (Env.ofMachine st.data []) = false → ∀ st', At m k j2 ρ' V C st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  simp only [okS, Bool.and_eq_true] at hS
  refine walk0 hp hw (by simp [hS.1]) ⟨trivial, trivial, trivial⟩ h.pc
    ⟨fun st' h' hq ↦ h1 h'.2.1.1 _ ⟨h'.2.2, h.tr.walk rfl h'.1 hS.2 hq.df, hρ _ h'.1.regs, h.inv.quiet hq⟩,
      fun st' h' hq ↦ h2 h'.2.1.1 _ ⟨h'.2.2, h.tr.walk rfl h'.1 hS.2 hq.df, hρ _ h'.1.regs, h.inv.quiet hq⟩, trivial⟩

/-- **The return**, with all copied. -/
theorem At.done (h : At m k i ρ V C st) (hp : Placed code k) (he : Entry m) (hi : (code.drop i).take 2 = vzRet) (hC : ∀ j : Int, 0 ≤ j → j < (F m).n → C j) :
    Eventually (step1 Host.exe) (Post m) st := finish hp hi he h.pc h.tr h.inv hC

omit [Host] in
/-- `or $(2^k - 1)`. -/
theorem or_low (x : BitVec 64) (b : Nat) (hb : b ≤ 64) : (x ||| BitVec.ofNat 64 (2 ^ b - 1)).toNat = x.toNat - x.toNat % 2 ^ b + (2 ^ b - 1) := by
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  have hl : 2 ^ b ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hb
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e : x.toNat - x.toNat % 2 ^ b = 2 ^ b * (x.toNat / 2 ^ b) := by have := Nat.div_add_mod x.toNat (2 ^ b); omega
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : i < b
  · simp [h]
  · simp [h, show i - b + b = i by omega]

omit [Host] in
/-- `and $-2^k`. -/
theorem and_high (x : BitVec 64) (b : Nat) (hb : b ≤ 64) : (x &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ b)).toNat = x.toNat - x.toNat % 2 ^ b := by
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  have hl : 2 ^ b * 2 ^ (64 - b) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hq : 0 < 2 ^ (64 - b) := Nat.two_pow_pos _
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e : x.toNat - x.toNat % 2 ^ b = 2 ^ b * (x.toNat / 2 ^ b) + 0 := by have := Nat.div_add_mod x.toNat (2 ^ b); omega
  have e' : 2 ^ 64 - 2 ^ b = 2 ^ b * (2 ^ (64 - b) - 1) + 0 := by rw [Nat.mul_sub, hl]; omega
  rw [e, e']
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hp, Nat.testBit_two_pow_mul_add _ hp, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : i < b
  · simp [h]
  · simp only [h, ↓reduceIte, show i - b + b = i by omega]
    by_cases h' : i < 64
    · simp [show i - b < 64 - b by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp

end

end ProverGlibc.Memmove
