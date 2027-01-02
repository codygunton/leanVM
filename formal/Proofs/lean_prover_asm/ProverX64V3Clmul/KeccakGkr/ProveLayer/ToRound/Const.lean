module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ObjWalk
import ProverAsm.Heavy

/-!
# Constants of the file in a walk (x86-64)

`Ct`: a constant of the linked file, its label and its bytes. `ctFx`, `ctW`: the regions of a walk for such constants, and the literal words in them; `ctW_ok`, `ctA_ok`: they hold at each state of the run.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open LeanVM.Parameters LeanVM.Protocol.Compile
open Round

@[expose] public section

/-- `32`-byte moves at the frame's places `os` are aligned. -/
def alF (os : List Nat) : List (Sym × Nat) := os.map fun o ↦ alignFactAt 0 o 32

/-- **A constant of the file**: its label and its bytes. -/
abbrev Ct := Label × List UInt8

/-- The number that bytes make, the lowest first. -/
def leN : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leN bs

abbrev ctFx (cs : List Ct) : List Fx := cs.map fun c ↦ .tbl c.1 c.2.length

/-- The words that one constant has in region `r`, each of `n` bytes, from the byte `o` on. -/
def ctW1 (r n : Nat) (bs : List UInt8) : Nat → Nat → List Write
  | _, 0 => []
  | o, m + 1 => ⟨r, o, n, .lit (leN ((bs.drop o).take n))⟩ :: ctW1 r n bs (o + n) m

/-- … of eight bytes where that divides its length, else all its bytes. -/
def ctWs (r : Nat) (bs : List UInt8) : List Write := if bs.length % 8 = 0 then ctW1 r 8 bs 0 (bs.length / 8) else ctW1 r bs.length bs 0 1

/-- The words of the constants `cs`, the first in region `r`. -/
def ctW : Nat → List Ct → List Write
  | _, [] => []
  | r, c :: cs => ctWs r c.2 ++ ctW (r + 1) cs

/-- The constants are the file's, of at most eight bytes or of whole words. -/
def ctOk (cs : List Ct) : Bool := cs.all fun c ↦ decide (c ∈ proveImageAll.tables) && (decide (c.2.length % 8 = 0) || decide (c.2.length ≤ 8))

end

public section

theorem leN_byte : ∀ (bs : List UInt8) {i : Nat}, i < bs.length → bs.length ≤ 8 → bs[i]? = some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 (leN bs)) i) := by
  have hlt : ∀ bs : List UInt8, leN bs < 256 ^ bs.length := fun bs ↦ by
    induction bs with
    | nil => decide
    | cons b bs ih => have := b.toNat_lt; rw [leN, List.length_cons, Nat.pow_succ]; omega
  have key : ∀ (bs : List UInt8) (i : Nat), i < bs.length → bs[i]? = some (UInt8.ofNat (leN bs / 256 ^ i % 256)) := fun bs ↦ by
    induction bs with
    | nil => exact fun i h ↦ absurd h (Nat.not_lt_zero _)
    | cons b bs ih =>
      have hb := b.toNat_lt
      intro i hi
      cases i with
      | zero =>
        rw [leN, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp
      | succ i =>
        have e : (b.toNat + 256 * leN bs) / 256 = leN bs := by omega
        rw [List.getElem?_cons_succ, ih i (by simpa using hi), leN, Nat.pow_succ, Nat.mul_comm (256 ^ i), ← Nat.div_div_eq_div_mul, e]
  intro bs i hi h8
  have h1 : leN bs < 2 ^ 64 := Nat.lt_of_lt_of_le (hlt bs) (by calc 256 ^ bs.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) h8
                                                                  _ = 2 ^ 64 := by decide)
  rw [key bs i hi, NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.pow_mul]
  congr 1
  apply UInt8.toNat.inj
  simp

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} {env : Env}

theorem ctW1_ok {r n : Nat} {bs : List UInt8} {b : BitVec 64} (hn : n ≤ 8) (hr : env.base r = b) (hb : BytesAt m.dmem b bs) : ∀ (k o : Nat), o + n * k ≤ bs.length →
    AllOf (fun w' : Write ↦ ∀ i < w'.n, m.dmem.get? (env.base w'.r + BitVec.ofNat 64 (w'.off + i)) = some (NativeRustcX64.Sym.byteOf (w'.v.eval env) i)) (ctW1 r n bs o k)
  | 0, _, _ => trivial
  | k + 1, o, h => ⟨fun i hi ↦ by
      have hi : i < n := hi
      have h1 : o + n ≤ bs.length := by rw [Nat.mul_succ] at h; omega
      have hl : ((bs.drop o).take n).length = n := by rw [List.length_take, List.length_drop]; omega
      have := leN_byte ((bs.drop o).take n) (i := i) (by omega) (by omega)
      rw [List.getElem?_take_of_lt hi, List.getElem?_drop] at this
      show m.dmem.get? (env.base r + BitVec.ofNat 64 (o + i)) = _
      rw [hr, hb (o + i) (by omega)]
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact this, ctW1_ok hn hr hb k (o + n) (by rw [Nat.mul_succ] at h; omega)⟩

/-- **The constants' words** at a state of the run. -/
theorem ctW_ok (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) : ∀ {cs : List Ct} {r : Nat}, ctOk cs = true → (∀ i (hi : i < cs.length), env.base (r + i) = addrOf cs[i].1) →
    AllOf (fun w' : Write ↦ ∀ i < w'.n, m.dmem.get? (env.base w'.r + BitVec.ofNat 64 (w'.off + i)) = some (NativeRustcX64.Sym.byteOf (w'.v.eval env) i)) (ctW r cs)
  | [], _, _, _ => trivial
  | c :: cs, r, h1, h2 => by
    rw [ctOk, List.all_cons, Bool.and_eq_true] at h1
    obtain ⟨h1, h3⟩ := h1
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
    obtain ⟨h1, h4⟩ := h1
    have hb := (h.tableAt he (l := c.1) (bs := c.2) h1).1
    have hr : env.base r = addrOf c.1 := h2 0 (Nat.zero_lt_succ _)
    refine allOf_append ?_ (ctW_ok he h (r := r + 1) h3 fun i hi ↦ by rw [show r + 1 + i = r + (i + 1) by omega]; exact h2 (i + 1) (Nat.succ_lt_succ hi))
    unfold ctWs
    split
    · exact ctW1_ok (by decide) hr hb _ _ (by omega)
    · exact ctW1_ok (h4.resolve_left ‹_›) hr hb _ _ (by omega)

/-- The constants' regions in the environment of a walk. -/
theorem ct_base {cs : List Ct} {fx : List Fx} {w r : List Region} {ret : BitVec 64} (i : Nat) (hi : i < cs.length) : (sE m c (ctFx cs ++ fx) w r ret).base (1 + i) = addrOf cs[i].1 :=
  Env.base_eq (b := addrOf cs[i].1) (n := cs[i].2.length) (sE_fx (x := .tbl cs[i].1 cs[i].2.length) (by rw [List.getElem?_append_left (by rw [List.length_map]; exact hi), List.getElem?_map, List.getElem?_eq_getElem hi]; rfl))

/-- The alignment of constant `i`. -/
theorem ctA_ok (he : LEntry c) {cs : List Ct} {fx : List Fx} {w r : List Region} {ret : BitVec 64} (i : Nat) {n k : Nat} {l : Label} {bs : List UInt8} (hi : cs[i]? = some (l, bs)) (ha : (l, n) ∈ proveImageAll.aligns) (hn : n = 2 ^ k)
    (hk : k < 64) : ((alignFact (1 + i) n).1.eval (sE m c (ctFx cs ++ fx) w r ret)).toNat < (alignFact (1 + i) n).2 := by
  obtain ⟨hi', e⟩ := List.getElem?_eq_some_iff.mp hi
  refine align_eval (o := 0) (b := addrOf l) (sz := bs.length) (sE_fx (x := .tbl l bs.length) ?_) hn hk (by rw [BitVec.add_zero]; exact he.link.align _ ha)
  rw [List.getElem?_append_left (by rw [List.length_map]; exact hi'), List.getElem?_map, hi]
  rfl

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ctW_ok
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ctA_ok
