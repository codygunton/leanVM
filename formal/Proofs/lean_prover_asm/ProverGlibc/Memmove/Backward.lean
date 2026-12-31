module

public import ProverGlibc.Memmove.Choose
public import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Text.Memmove
import ProverAsm.Heavy

/-!
# The backward loop

The first 128 bytes and the last 32 are loaded; the loop copies 128 bytes at a time from the end down, at addresses that are multiples of 32, until its next address is not above the
destination; then the ends are stored. At the loop's head the offsets from `p + 128` to `b` are copied, and no copied byte is a source byte below `p + 128`, since the destination begins above
the source or the strings are apart. The next address may be up to 127 below the destination: `Entry.low` keeps the subtraction from passing zero, where the comparison would go wrong.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memmove

public section

vec_ops o136 := code 136 2
sym_walk w138 := run code jt [139] 138 gprInit
vec_ops o139 := code 139 2
sym_walk w141 := run code jt [146] 141 gprInit
vec_ops o146 := code 146 4
sym_walk w150 := run code jt [151] 150 gprInit
vec_ops o151 := code 151 4
sym_walk w155 := run code jt [146, 158] 155 gprInit
vec_ops o158 := code 158 5

variable [Host] {k : Nat} {m : MachineData}

/-- What the vector registers hold through the loop: the first 128 bytes and the last 32. -/
@[expose] def Vb (m : MachineData) : OHeld
  | .mm0 => some (0, 32)
  | .mm5 => some (32, 32)
  | .mm6 => some (64, 32)
  | .mm7 => some (96, 32)
  | .mm8 => some ((F m).n + -32, 32)
  | _ => none

/-- The registers at the loop's head, the next offset `p`. -/
@[expose] def ρb (m : MachineData) (p : Int) : Roles := [(.rcx, .dst p), (.rsi, .src p), (.rdi, .dst 0), (.rdx, .num (F m).n)]

/-- An address at most 128 bytes below the destination. -/
theorem toNat_low (he : Entry m) (h256 : 256 < (F m).n) {o : Int} (h0 : -128 ≤ o) (h1 : o < (F m).n) : (((F m).D + BitVec.ofInt 64 o).toNat : Int) = (F m).D.toNat + o := by
  have hl : 128 ≤ (F m).D.toNat := he.low (by change (F m).n ≠ 0; omega)
  have hD := he.ok.wrapD
  have hlt := (F m).D.isLt
  by_cases h : 0 ≤ o
  · exact toNat_ofInt_add hD h h1
  · obtain ⟨c, rfl⟩ : ∃ c : Nat, o = -(c : Int) := ⟨(-o).toNat, by omega⟩
    rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- From the loop's head to the return. -/
theorem bwd_loop (hp : Placed code k) (he : Entry m) (hf : BwdOk m) (h256 : 256 < (F m).n) {b : Int} (h0 : (F m).n - 32 ≤ b) (hb : b ≤ (F m).n) : ∀ (N : Nat) {p : Int} {st : MachineState},
    p ≤ N → 0 ≤ p → p + 128 ≤ b → ((F m).D.toNat + p) % 32 = 0 → At (F m) m k 146 (ρb m p) (Vb m) (fun j ↦ p + 128 ≤ j ∧ j < b) st → 0 < N → Eventually (step1 Host.exe) (Post m) st
  | 0, p, st, hN, h1, h2, h3, h, hN0 => by omega
  | N + 1, p, st, hN, h1, h2, h3, h, _ => by
    have hD := he.ok.wrapD
    have hS := he.ok.wrapS
    unfold BwdOk at hf
    refine h.ops hp he.ok (.inl rfl) o146.eq rfl ?_ fun st1 hr1 h' ↦ ?_
    · offs [o146, ρb, Vb]
    refine At.walk (ρ' := [(.rcx, .dst p), (.rsi, .src (p + -128)), (.rdi, .dst 0), (.rdx, .num (F m).n)]) h' hp w150 (by decide) (fun g hg ↦ ?_) fun st2 h2' ↦ ?_
    · obtain ⟨g1, g2, g3, g4, -⟩ := h'.roles
      dsimp only at g1 g2 g3 g4
      refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
      · exact g1
      · role [g2]
      · exact g3
      · exact g4
    refine h2'.ops hp he.ok (.inl rfl) o151.eq rfl ?_ fun st3 hr3 h3' ↦ ?_
    · offs [o146, o151, ρb, Vb]
    refine At.branch (ρ' := ρb m (p + -128)) h3' hp w155 (by decide) (fun g hg ↦ ?_) (fun hc st4 h4 ↦ ?_) fun hc st4 h4 ↦ ?_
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
      have e1 : (Sym.bin .add .W64 (.lit 18446744073709551488) (.reg .rcx)).eval (Env.ofMachine st3.data []) = (F m).D + BitVec.ofInt 64 (p + -128) := by role [g1]
      have e2 : (Sym.reg .rdi).eval (Env.ofMachine st3.data []) = (F m).D := g3.trans (BitVec.add_zero _)
      have t1 := toNat_low he h256 (o := p + -128) (by omega) (by omega)
      rw [jb_eval, e1, e2] at hc
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · refine bwd_loop hp he hf h256 h0 hb N (p := p + -128) (by omega) (by omega) (by omega) (by omega) (h4.conv h4.roles (fun r x hr ↦ ?_) fun j ↦ ?_) (by omega)
      · cases r <;> first | exact hr | cases hr
      · offs [o146, o151, ρb]
    · refine h4.ops hp he.ok (.inl rfl) o158.eq rfl ?_ fun st5 _ h5 ↦ ?_
      · offs [o146, o151, o158, ρb, Vb]
      · refine h5.done hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
        offs [o146, o151, o158, ρb]

/-- **The backward block.** -/
theorem bwd (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Big m k 136 st) (hf : BwdOk m) (h256 : 256 < (F m).n) : Eventually (step1 Host.exe) (Post m) st := by
  have hD := he.ok.wrapD
  have hS := he.ok.wrapS
  refine h.at.ops hp he.ok (.inl rfl) o136.eq rfl ?_ fun st1 hr1 h1 ↦ ?_
  · offs [o136, ρ0, V0]
  refine At.walk (ρ' := (.rcx, .dst ((F m).n + -129)) :: ρ0 m) h1 hp w138 (by decide) (fun g hg ↦ ?_) fun st2 h2 ↦ ?_
  · obtain ⟨g1, g2, g3, -⟩ := h1.roles
    dsimp only at g1 g2 g3
    refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
    · role [g1, g3]
    · exact g1
    · exact g2
    · exact g3
  refine h2.ops hp he.ok (.inl rfl) o139.eq rfl ?_ fun st3 hr3 h3 ↦ ?_
  · offs [o136, o139, ρ0]
  -- the multiple of 32 at or below the last byte less 128
  have t := toNat_ofInt_add (o := (F m).n + -129) hD (by omega) (by omega)
  have hand := and_high ((F m).D + BitVec.ofInt 64 ((F m).n + -129)) 5 (by decide)
  obtain ⟨p, hp0⟩ : ∃ p : Int, p = (F m).n + -129 - (((F m).D.toNat + (F m).n - 129) % 32 : Nat) := ⟨_, rfl⟩
  have hadr : ((F m).D + BitVec.ofInt 64 ((F m).n + -129)) &&& 18446744073709551584#64 = (F m).D + BitVec.ofInt 64 p := by
    apply BitVec.eq_of_toNat_eq
    have := toNat_ofInt_add (o := p) hD (by omega) (by omega)
    change (((F m).D + BitVec.ofInt 64 p).toNat : Int) = _ at this
    change (((F m).D + BitVec.ofInt 64 ((F m).n + -129)).toNat : Int) = _ at t
    rw [show (18446744073709551584#64) = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 5) from rfl, hand]
    omega
  refine At.walk (ρ' := ρb m p) h3 hp w141 (by decide) (fun g hg ↦ ?_) fun st4 h4 ↦ ?_
  · obtain ⟨g1, g2, g3, g4, -⟩ := h3.roles
    dsimp only at g1 g2 g3 g4
    have e : (Sym.bin .and .W64 (.reg .rcx) (.lit 18446744073709551584)).eval (Env.ofMachine st3.data []) = (F m).D + BitVec.ofInt 64 p := by
      rw [← hadr]
      show st3.data.regs.get64 .rcx &&& _ = _
      rw [g1]; rfl
    refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
    · exact e
    · role [e, g2, g3]
    · exact g2
    · exact g4
  refine bwd_loop hp he hf h256 (b := p + 128) (by omega) (by omega) (F m).n (p := p) (by omega) (by omega) (by omega) (by omega) (h4.conv h4.roles (fun r x hr ↦ ?_) fun j ↦ ?_) (by omega)
  · cases r <;> first | (cases hr; done) | (cases hr; offsets [o136, o139, ρ0, V0])
  · refine ⟨fun h ↦ absurd h (by omega), ?_⟩
    offsets [o136, o139, ρ0]

end

end ProverGlibc.Memmove
