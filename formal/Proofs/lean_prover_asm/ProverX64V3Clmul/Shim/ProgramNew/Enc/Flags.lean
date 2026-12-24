module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Eval
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Model
public import ProverAsm.Model.Shim.Ops

/-!
# A `KECCAK`'s flag bytes

The arm of a `KECCAK` reads its flag bytes `1` to `7` (`OpAt`: the five bits, the place's tag and
byte `2c`) and computes the flag word, its checks jumping to `.LBB188_87` (`err87`) on flags no word
encodes. The flags are one of the `33` valid combinations (`validFlags`); under each, the bytes are
`vOf f` and the walk's symbolic conditions and flag word evaluate (`cev`, `cevB`): `flags_refute`
shows a path not taken, `flags_value` the word the path computes. Each is a `decide +kernel` over
the valid combinations in the walk's module.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open NativeRustcX64 NativeRustcX64.Sym
open LeanVM.Semantics LeanVM.Arithmetization
open ProverAsm.Model.Shim (flagNat allFlagBits mem_allFlagBits keccakFlagWord_lane encode
  decodeFlags_word gPowWord)
open ProverAsm.Model.Execute (Op)
open ProverAsm.Model.End.Repr (byteAt)
open ProverX64V3Clmul.Shim.DecodeOp (byteAt)

@[expose] public section

/-- The valid flag combinations. -/
def validFlags : List KeccakFlagBits := allFlagBits.filter (·.valid)

theorem mem_validFlags (f : KeccakFlags) : f.toKeccakFlagBits ∈ validFlags :=
  List.mem_filter.mpr ⟨mem_allFlagBits _, f.valid⟩

/-- The flag bytes `1` to `7` of a `KECCAK` with flags `f` (byte `7` only for a placed write). -/
def vOf (f : KeccakFlagBits) : Nat → Option Nat
  | 1 => some f.odd.toNat
  | 2 => some f.outOdd.toNat
  | 3 => some f.val.toNat
  | 4 => some f.state.toNat
  | 5 => some f.two.toNat
  | 6 => some f.place.isSome.toNat
  | 7 => f.place.map fun c ↦ 2 * c.val
  | _ => none

/-- **The flag bytes** of a `KECCAK` at `a` are `vOf`'s. -/
theorem vOf_byte {d : DataMem} {a : BitVec 64} {m : Vector Nat 4} {tail b8 cap out : Nat}
    {x : Vector Nat 2} {f : KeccakFlags} (h : ProverX64V3Clmul.Shim.DecodeOp.OpAt d a (.keccak m tail b8 cap out x f))
    {o v : Nat} (hv : vOf f.toKeccakFlagBits o = some v) : byteAt d a o = v := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  match o, hv with
  | 1, hv => cases hv; exact h1
  | 2, hv => cases hv; exact h2
  | 3, hv => cases hv; exact h3
  | 4, hv => cases hv; exact h4
  | 5, hv => cases hv; exact h5
  | 6, hv => cases hv; exact h6
  | 7, hv =>
    simp only [vOf] at hv
    cases hp : f.place with
    | none => rw [hp] at hv; cases hv
    | some c =>
      rw [hp, Option.map_some, Option.some.injEq] at hv
      rw [← hv]
      exact h7 c hp

section
variable [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} {f : KeccakFlags}

/-- **A path whose conditions every valid combination refutes** is not taken. -/
theorem flags_refute
    (hchk : validFlags.all (fun f ↦ cs.any fun c ↦ cevB (vOf f) c.1 == some !c.2) = true)
    (hv : ∀ o v, vOf f.toKeccakFlagBits o = some v → env.load 11 o 1 = BitVec.ofNat 64 v)
    (hc : CondsOk env cs) : False :=
  conds_refuted hv (List.all_eq_true.mp hchk _ (mem_validFlags f)) hc

/-- **The flag word a path computes**: under each valid combination, the path refuted or the
value `s` its flag word. -/
theorem flags_value {s : Sym}
    (hchk : validFlags.all (fun f ↦ (cs.any fun c ↦ cevB (vOf f) c.1 == some !c.2) ||
      cev (vOf f) s == some (BitVec.ofNat 64 (flagNat f))) = true)
    (hv : ∀ o v, vOf f.toKeccakFlagBits o = some v → env.load 11 o 1 = BitVec.ofNat 64 v)
    (hc : CondsOk env cs) : s.eval env = BitVec.ofNat 64 (flagNat f.toKeccakFlagBits) := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hchk _ (mem_validFlags f)) with h | h
  · exact (conds_refuted hv h hc).elim
  · exact cev_eval hv s (beq_iff_eq.mp h)

end

/-- A `KECCAK`'s tuple word `11` is its flag word. -/
theorem tupOf_keccak (m : Vector Nat 4) (tail b8 cap out : Nat) (x : Vector Nat 2)
    (f : KeccakFlags) :
    (tupOf (.keccak m tail b8 cap out x f)).getD 11 0 = flagNat f.toKeccakFlagBits := by
  have hv := (decodeFlags_word f).2
  simp only [tupOf, encode, hv, ↓reduceIte, Option.getD_some]
  rw [keccakFlagWord_lane]
  rfl

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
