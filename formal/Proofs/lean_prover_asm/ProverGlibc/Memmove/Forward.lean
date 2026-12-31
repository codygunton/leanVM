module

public import ProverGlibc.Memmove.Choose
public import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Text.Memmove
import ProverAsm.Heavy

/-!
# The forward loop

The first 32 bytes and the last 128 are loaded; the loop copies 128 bytes at a time from the first address above the destination that is a multiple of 32, until at most 128 bytes are left;
then the ends are stored. At the loop's head the offsets from `a` to `p` are copied, and no copied byte is a source byte from `p` on, since the destination begins below the source or the strings are apart.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memmove

public section

vec_ops o99 := code 99 2
sym_walk w101 := run code jt [103] 101 gprInit
vec_ops o103 := code 103 2
sym_walk w105 := run code jt [111] 105 gprInit
vec_ops o111 := code 111 4
sym_walk w115 := run code jt [116] 115 gprInit
vec_ops o116 := code 116 4
sym_walk w120 := run code jt [111, 123] 120 gprInit
vec_ops o123 := code 123 6

variable [Host] {k : Nat} {m : MachineData}

/-- What the vector registers hold through the loop: the first 32 bytes and the last 128. -/
@[expose] def Vf (m : MachineData) : OHeld
  | .mm0 => some (0, 32)
  | .mm5 => some ((F m).n + -32, 32)
  | .mm6 => some ((F m).n + -64, 32)
  | .mm7 => some ((F m).n + -96, 32)
  | .mm8 => some ((F m).n + -128, 32)
  | _ => none

/-- The registers at the loop's head, the next offset `p`. -/
@[expose] def ρf (m : MachineData) (p : Int) : Roles := [(.rdi, .dst p), (.rsi, .src p), (.rdx, .dst ((F m).n + -128)), (.rcx, .dst 0)]

/-- From the loop's head to the return. -/
theorem fwd_loop (hp : Placed code k) (he : Entry m) (hf : FwdOk m) (h256 : 256 < (F m).n) {a : Int} (h0 : 0 ≤ a) (ha : a ≤ 32) : ∀ (N : Nat) {p : Int} {st : MachineState},
    (F m).n - p ≤ N → a ≤ p → p + 128 < (F m).n → ((F m).D.toNat + p) % 32 = 0 → At (F m) m k 111 (ρf m p) (Vf m) (fun j ↦ a ≤ j ∧ j < p) st → Eventually (step1 Host.exe) (Post m) st
  | 0, p, st, hN, h1, h2, h3, h => by omega
  | N + 1, p, st, hN, h1, h2, h3, h => by
    have hD := he.ok.wrapD
    have hS := he.ok.wrapS
    unfold FwdOk at hf
    refine h.ops hp he.ok (.inl rfl) o111.eq rfl ?_ fun st1 hr1 h' ↦ ?_
    · offs [o111, ρf, Vf]
    refine At.walk (ρ' := [(.rdi, .dst p), (.rsi, .src (p + 128)), (.rdx, .dst ((F m).n + -128)), (.rcx, .dst 0)]) h' hp w115 (by decide) (fun g hg ↦ ?_) fun st2 h2' ↦ ?_
    · obtain ⟨g1, g2, g3, g4, -⟩ := h'.roles
      dsimp only at g1 g2 g3 g4
      refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
      · exact g1
      · role [g2]
      · exact g3
      · exact g4
    refine h2'.ops hp he.ok (.inl rfl) o116.eq rfl ?_ fun st3 hr3 h3' ↦ ?_
    · offs [o111, o116, ρf, Vf]
    refine At.branch (ρ' := ρf m (p + 128)) h3' hp w120 (by decide) (fun g hg ↦ ?_) (fun hc st4 h4 ↦ ?_) fun hc st4 h4 ↦ ?_
    · obtain ⟨g1, g2, g3, g4, -⟩ := h3'.roles
      dsimp only at g1 g2 g3 g4
      refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
      · role [g1]
      · exact g2
      · exact g3
      · exact g4
    all_goals
      obtain ⟨g1, -, g3, -, -⟩ := h3'.roles
      dsimp only at g1 g3
      have e1 : (Sym.bin .sub .W64 (.reg .rdi) (.lit 18446744073709551488)).eval (Env.ofMachine st3.data []) = (F m).D + BitVec.ofInt 64 (p + 128) := by role [g1]
      have e2 : (Sym.reg .rdx).eval (Env.ofMachine st3.data []) = (F m).D + BitVec.ofInt 64 ((F m).n + -128) := g3
      have t1 := toNat_ofInt_add (o := p + 128) hD (by omega) h2
      have t2 := toNat_ofInt_add (o := (F m).n + -128) hD (by omega) (by omega)
      change (((F m).D + BitVec.ofInt 64 (p + 128)).toNat : Int) = _ at t1
      change (((F m).D + BitVec.ofInt 64 ((F m).n + -128)).toNat : Int) = _ at t2
      rw [ja_eval, e1, e2] at hc
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · refine fwd_loop hp he hf h256 h0 ha N (p := p + 128) (by omega) (by omega) (by omega) (by omega) (h4.conv h4.roles (fun r x hr ↦ ?_) fun j ↦ ?_)
      · cases r <;> first | exact hr | cases hr
      · offs [o111, o116, ρf]
    · refine h4.ops hp he.ok (.inl rfl) o123.eq rfl ?_ fun st5 _ h5 ↦ ?_
      · offs [o111, o116, o123, ρf, Vf]
      · refine h5.done hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
        offs [o111, o116, o123, ρf]

/-- **The forward block.** -/
theorem fwd (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Big m k 99 st) (hf : FwdOk m) (h256 : 256 < (F m).n) : Eventually (step1 Host.exe) (Post m) st := by
  have hD := he.ok.wrapD
  have hS := he.ok.wrapS
  refine h.at.ops hp he.ok (.inl rfl) o99.eq rfl ?_ fun st1 hr1 h1 ↦ ?_
  · offs [o99, ρ0, V0]
  have hrdi : st1.data.regs.get64 .rdi = (F m).D := by rw [hr1]; exact h.rdi
  -- the first multiple of 32 above the destination
  have hor := or_low (F m).D 5 (by decide)
  obtain ⟨a, ha⟩ : ∃ a : Nat, a = 32 - (F m).D.toNat % 32 := ⟨_, rfl⟩
  have hadr : (F m).D ||| 31#64 = (F m).D + BitVec.ofInt 64 ((a : Int) + -1) := by
    apply BitVec.eq_of_toNat_eq
    have := toNat_ofInt_add (o := (a : Int) + -1) hD (by omega) (by omega)
    rw [show (31#64) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl, hor]
    omega
  refine At.walk (ρ' := [(.rdi, .dst ((a : Int) + -1)), (.rsi, .src 0), (.rdx, .num (F m).n), (.rcx, .dst 0)]) h1 hp w101 (by decide) (fun g hg ↦ ?_) fun st2 h2 ↦ ?_
  · obtain ⟨g1, g2, g3, -⟩ := h1.roles
    refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
    · show st1.data.regs.get64 .rdi ||| 31#64 = _
      rw [hrdi]; exact hadr
    · exact g2
    · exact g3
    · exact g1
  refine h2.ops hp he.ok (.inl rfl) o103.eq rfl ?_ fun st3 hr3 h3 ↦ ?_
  · offs [o99, o103, ρ0]
  refine At.walk (ρ' := ρf m a) h3 hp w105 (by decide) (fun g hg ↦ ?_) fun st4 h4 ↦ ?_
  · obtain ⟨g1, g2, g3, g4, -⟩ := h3.roles
    dsimp only at g1 g2 g3 g4
    refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
    · role [g1]
    · role [g1, g2, g4]
    · role [g3, g4]
    · exact g4
  refine fwd_loop hp he hf h256 (a := a) (by omega) (by omega) (F m).n (p := a) (by omega) (by omega) (by omega) (by omega) (h4.conv h4.roles (fun r x hr ↦ ?_) fun j ↦ ?_)
  · cases r <;> first | (cases hr; done) | (cases hr; offsets [o99, o103, ρ0, V0])
  · refine ⟨fun h ↦ absurd h (by omega), ?_⟩
    offsets [o99, o103, ρ0]

end

end ProverGlibc.Memmove
