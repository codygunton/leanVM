module

public import ProverGlibc.Memmove.Choose
public import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Text.Memmove
import ProverAsm.Heavy

/-!
# The two `rep movsb` blocks

Both keep the first 64 bytes in registers, copy the rest with `rep movsb` from an offset up to 64, and store the first 64 bytes at the end. The first aligns the source to 64, the second the destination.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memmove

public section

vec_ops o167 := code 167 1
sym_walk w168 := run code jt [195, 176] 168 gprInit
vec_ops o177 := code 177 2
vec_ops o194 := code 194 1
sym_walk w195 := run code jt [202] 195 gprInit
vec_ops o203 := code 203 2

/-- The arguments, and the destination in R8. -/
@[expose] def ρ8 (m : MachineData) : Roles := (.r8, .dst 0) :: ρ0 m

/-- The first 64 bytes held. -/
@[expose] def V64 : OHeld
  | .mm0 => some (0, 32)
  | .mm1 => some (32, 32)
  | _ => none

variable [Host] {k : Nat} {m : MachineData}

/-- The destination aligned. -/
theorem movs_dst (hp : Placed code k) (he : Entry m) {st : MachineState} (h : At (F m) m k 195 (ρ8 m) V64 (fun _ ↦ False) st) (hf : FwdOk m) (h256 : 256 < (F m).n) :
    Eventually (step1 Host.exe) (Post m) st := by
  have hD := he.ok.wrapD
  obtain ⟨g8, g1, g2, g3, -⟩ := h.roles
  dsimp only at g8 g1 g2 g3
  have hlt := (F m).D.isLt
  have t : (63#64 + (F m).D).toNat = 63 + (F m).D.toNat := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hand := and_high (63#64 + (F m).D) 6 (by decide)
  obtain ⟨a, ha⟩ : ∃ a : Nat, a = 63 - (63 + (F m).D.toNat) % 64 := ⟨_, rfl⟩
  have hadr : (63#64 + (F m).D) &&& 18446744073709551552#64 = (F m).D + BitVec.ofInt 64 a := by
    apply BitVec.eq_of_toNat_eq
    have := toNat_ofInt_add (A := (F m).D) (o := a) hD (by omega) (by omega)
    rw [show (18446744073709551552#64) = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 6) from rfl, hand]
    omega
  have e : (Sym.bin .and .W64 (.bin .add .W64 (.lit 63) (.reg .rdi)) (.lit 18446744073709551552)).eval (Env.ofMachine st.data []) = (F m).D + BitVec.ofInt 64 a := by
    rw [← hadr]
    have : (Sym.bin .add .W64 (.lit 63) (.reg .rdi)).eval (Env.ofMachine st.data []) = 63#64 + (F m).D := by
      rw [ev_add, ev_lit, ev_reg, Env.ofMachine_regs, g1]
      exact congrArg _ (BitVec.add_zero _)
    show low .W64 _ &&& _ = _
    rw [this]
    simp
    rfl
  refine At.walk (ρ' := [(.r8, .dst 0), (.rdi, .dst a), (.rsi, .src a), (.rcx, .num (((F m).n - a : Nat) : Int))]) h hp w195 (by decide) (fun g hg ↦ ?_) fun st2 h2 ↦ ?_
  · refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
    · exact g8
    · exact e
    · role [e, g1, g2]
    · rw [Int.ofNat_sub (by omega)]
      simp only [Int.sub_eq_add_neg]
      role [e, g8, g3, BitVec.ofInt_neg]
  obtain ⟨-, r1, r2, r3, -⟩ := h2.roles
  refine h2.movsb hp he.ok rfl he.df (by decide +kernel) hf (fun _ h ↦ h) (a := a) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (reg m .rdx).isLt) (by omega) r2 r1 (r3.trans (BitVec.ofInt_natCast ..)) (ρ' := [(.r8, .dst 0)]) rfl fun st3 h3 ↦ ?_
  refine h3.ops hp he.ok (.inl rfl) o203.eq rfl ?_ fun st4 _ h4 ↦ ?_
  · offs [o203, V64]
  · refine h4.done hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
    offs [o203]

/-- The state after the second vector's load. -/
theorem held64 {st : MachineState} {i : Nat} {ops : List VOp} (hops : ops = [.load .W256 .mm1 ⟨.rsi, none, 32#64⟩]) (h : Big m k i st) (hp : Placed code k) (he : Entry m)
    (h64 : 64 < (F m).n) (h8 : st.data.regs.get64 .r8 = (F m).D) (he' : ((code.drop i).take 1).mapM vop = some ops)
    (hR : ∀ st', st'.data.regs = st.data.regs → At (F m) m k (i + 1) (ρ8 m) V64 (fun _ ↦ False) st' → Eventually (step1 Host.exe) (Post m) st') : Eventually (step1 Host.exe) (Post m) st := by
  have hρ : (ρ8 m).Ok (F m) st.data.regs.get64 := ⟨h8.trans (BitVec.add_zero _).symm, h.roles⟩
  subst hops
  refine At.ops (n := 1) (h.at.conv hρ (fun _ _ h ↦ h) fun _ ↦ Iff.rfl) hp he.ok (.inl rfl) he' rfl ?_ fun st1 hr h1 ↦ hR st1 hr (h1.conv h1.roles (fun r x hr ↦ ?_) fun j ↦ Iff.rfl)
  · offs [ρ8, ρ0]
  · cases r <;> first | exact hr | cases hr

/-- **The second `rep movsb` block.** -/
theorem movs2 (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Big m k 194 st) (hf : FwdOk m) (h256 : 256 < (F m).n) (h8 : st.data.regs.get64 .r8 = (F m).D) :
    Eventually (step1 Host.exe) (Post m) st :=
  held64 rfl h hp he (by omega) h8 o194.eq fun _ _ h1 ↦ movs_dst hp he h1 hf h256

/-- **The first `rep movsb` block.** -/
theorem movs1 (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Big m k 167 st) (hf : FwdOk m) (h256 : 256 < (F m).n) (hc : st.data.regs.get64 .rcx = (F m).D - (F m).S)
    (h8 : st.data.regs.get64 .r8 = (F m).D) : Eventually (step1 Host.exe) (Post m) st := by
  refine held64 rfl h hp he (by omega) h8 o167.eq fun st1 hr1 h1 ↦ ?_
  have hS := he.ok.wrapS
  obtain ⟨g8, g1, g2, g3, -⟩ := h1.roles
  dsimp only at g8 g1 g2 g3
  rw [← hr1] at hc
  refine walk0 hp w168 (by decide) ⟨trivial, trivial, trivial⟩ h1.pc ⟨fun st2 h2 hq ↦ ?_, fun st2 h2 hq ↦ ?_, trivial⟩
  · refine movs_dst hp he ⟨h2.2.2, h1.tr.walk rfl h2.1 (by decide) hq.df, ⟨?_, ?_, ?_, ?_, trivial⟩, h1.inv.quiet hq⟩ hf h256
    · exact (h2.1.regs .r8 _ rfl).trans g8
    · exact (h2.1.regs .rdi _ rfl).trans g1
    · exact (h2.1.regs .rsi _ rfl).trans g2
    · exact (h2.1.regs .rdx _ rfl).trans g3
  · have hor := or_low (F m).S 6 (by decide)
    obtain ⟨b, hb⟩ : ∃ b : Nat, b = 64 - (F m).S.toNat % 64 := ⟨_, rfl⟩
    have hadr : (F m).S ||| 63#64 = (F m).S + BitVec.ofInt 64 ((b : Int) + -1) := by
      apply BitVec.eq_of_toNat_eq
      have := toNat_ofInt_add (o := (b : Int) + -1) hS (by omega) (by omega)
      rw [show (63#64) = BitVec.ofNat 64 (2 ^ 6 - 1) from rfl, hor]
      omega
    have e : (Sym.bin .or .W64 (.reg .rsi) (.lit 63)).eval (Env.ofMachine st1.data []) = (F m).S + BitVec.ofInt 64 ((b : Int) + -1) := by
      rw [← hadr]
      show st1.data.regs.get64 .rsi ||| _ = _
      rw [g2]
      exact congrArg (· ||| 63#64) (BitVec.add_zero _)
    have hI := h1.inv.quiet hq
    have r2 : st2.data.regs.get64 .rsi = (F m).S + BitVec.ofInt 64 b := by rw [h2.1.regs _ _ rfl]; role [e]
    have r1 : st2.data.regs.get64 .rdi = (F m).D + BitVec.ofInt 64 b := by rw [h2.1.regs _ _ rfl]; role [e, hc]
    have r3 : st2.data.regs.get64 .rcx = BitVec.ofNat 64 ((F m).n - b) := by
      rw [h2.1.regs _ _ rfl, ← BitVec.ofInt_natCast, Int.ofNat_sub (by omega)]
      simp only [Int.sub_eq_add_neg]
      role [e, g2, g3, BitVec.ofInt_neg]
    have hA : At (F m) m k 176 [(.r8, .dst 0)] V64 (fun _ ↦ False) st2 := ⟨h2.2.2, h1.tr.walk rfl h2.1 (by decide) hq.df, ⟨(h2.1.regs .r8 _ rfl).trans g8, trivial⟩, hI⟩
    refine hA.movsb hp he.ok rfl he.df (by decide +kernel) hf (fun _ h ↦ h) (a := b) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (reg m .rdx).isLt) (by omega) r2 r1 r3 (ρ' := [(.r8, .dst 0)]) rfl fun st3 h3 ↦ ?_
    refine h3.ops hp he.ok (.inl rfl) o177.eq rfl ?_ fun st4 _ h4 ↦ ?_
    · offs [o177, V64]
    · refine h4.done hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
      offs [o177]

end

end ProverGlibc.Memmove
