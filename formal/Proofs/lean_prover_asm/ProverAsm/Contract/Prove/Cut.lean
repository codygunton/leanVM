module

public import ProverAsm.Runtime.X64.CommitStage
public import ProverX64V3Clmul.Runtime.AllocAbort
public import Bridge.ProverAsm.Statement.Bus.Layout
public import ProverAsm.Contract.Layout.ArgsUnique
import ProverAsm.Heavy

/-!
# What the rows on a stage of the prover share: the refused allocations of a code, the blocks that a frame holds

**The ends of a run are refused allocations, computed from the code.** `allocsOf` lists the calls of an allocation by its name, `regAllocsOf` those through a register that the code loaded with an
allocation's address. `NamesAllocs F` says that `F` has none of the second kind, so that `allocsOf F` has all.

**The heap blocks that a frame holds** are a list `own` of pairs (address, bytes): live, pairwise apart, off the call's stack (`OwnOk`). `Held` and `VecHeld` say that an object's bytes are in one of them.
-/

namespace ProverAsm.Contract.Prove.Cut

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus LeanVM.Parameters

@[expose] public section

/-! ## The ends -/

/-- The exit of a refused allocation: `raw_vec::handle_error` with a layout, or `handle_alloc_error`. -/
def RefusedExit [Kraken.Labels] (st : MachineState) : Prop := VecExit st ∨ BoxExit st

/-- The allocation that a direct or a GOT call names, with the answers that are a refusal: `posix_memalign` a code in EAX that is not `0`, each other one the pointer `0`. -/
def allocOf : List (Label × Label × (BitVec 64 → Prop)) :=
  [("malloc@GOTPCREL", "malloc", (· = 0)), ("calloc@GOTPCREL", "calloc", (· = 0)), ("realloc@GOTPCREL", "realloc", (· = 0)),
    ("posix_memalign@GOTPCREL", "posix_memalign", fun v ↦ v.setWidth 32 ≠ 0)] ++
    ["_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc", "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed", "_RNvCs5fGHjzWXRav_7___rustc14___rust_realloc"].map fun l ↦ (l, l, (· = 0))

/-- The library calls `calls`, each a directive and a name, of a code placed at `k`, as calls that may be refused. -/
def sitesOf [Host] (k : Nat) (calls : List (Nat × Label)) : List LibSite :=
  calls.filterMap fun (i, l) ↦ (allocOf.lookup l).map fun (f, fails) ↦ ⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩

/-- **The calls of an allocation by its name in the code `F`, placed at `k`, from directive `lo` to `hi`**: each with its return address, its refusal and its exit. -/
def allocsOf [Host] (F : List Directive) (k lo hi : Nat) : List LibSite := sitesOf k ((callsIn F lo hi).map fun c ↦ (c.1, c.2.getD ""))

/-- **The stage of the code `F` at `k`, from directive `lo` to `hi`**: its own allocations, and each of the prover's functions that it calls and that is no stop entry, with a refused
allocation as its only end (`AllocAbort`: the place, without the call that was refused). -/
def stageOf [Host] (F : List Directive) (k lo hi : Nat) : Stage where
  libs := allocsOf F k lo hi
  subs := (((callsIn F lo hi).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup.map fun l ↦ SubSite.place l ProverX64V3Clmul.Runtime.AllocAbort

/-- Whether a directive takes an allocation's address as data, in any register or place. -/
def takesAlloc : Directive → Bool
  | .instr (.regular _ _ (.mov _ (.regOrMem (.mem ⟨_, _, .sub (.label l) _⟩)))) => (allocOf.lookup l).isSome
  | _ => false

/-- The register and the name of a directive that loads a named word into a register, as `movq calloc@GOTPCREL(%rip), %r15`. -/
def loads : Directive → Option (Reg64 × Label)
  | .instr (.regular _ _ (.mov (.reg (.low r _)) (.regOrMem (.mem ⟨_, _, .sub (.label l) _⟩)))) => some (r, l)
  | _ => none

/-- **The calls of an allocation through a register**, each with its directive and the allocation: the register's nearest load before the call, in the order of the text, is the allocation's address.
This reads the text and not the jumps. That no other call is refused is part of what a row proves. -/
def regCalls (F : List Directive) : List (Nat × Label) :=
  (F.zipIdx.foldl (fun (s : List (Reg64 × Label) × List (Nat × Label)) (d, i) ↦ match loads d, d with
    | some x, _ => (x :: s.1, s.2)
    | none, .instr (.regular _ _ (.call (.reg (.low r _)))) => match s.1.lookup r with
      | some l => if (allocOf.lookup l).isSome then (s.1, (i, l) :: s.2) else s
      | none => s
    | none, _ => s) ([], [])).2.reverse

/-- The allocations that the code `F` at `k` calls through a register. -/
def regAllocsOf [Host] (F : List Directive) (k : Nat) : List LibSite := sitesOf k (regCalls F)

/-- **`F` calls each allocation by its name**, so `allocsOf` has all of them. -/
def NamesAllocs (F : List Directive) : Prop := F.any takesAlloc = false

instance (F : List Directive) : Decidable (NamesAllocs F) := inferInstanceAs (Decidable (_ = false))

/-! ## The blocks that a frame holds -/

/-- The `n` bytes from `p` are in a heap block that the frame holds. -/
def Held (own : List (BitVec 64 × Nat)) (p : BitVec 64) (n : Nat) : Prop := n = 0 ∨ ∃ b ∈ own, b.1 = p ∧ n ≤ b.2

/-- A `Vec<F192>` of `xs` at `a`, its buffer held. -/
def VecHeld (own : List (BitVec 64 × Nat)) (d : DataMem) (a : BitVec 64) (xs : List E) : Prop := ∃ ptr, Statement.Bus.VecEAt d a ptr xs ∧ Held own ptr (24 * xs.length)

/-- **The held blocks are live, pairwise apart and off the call's stack.** -/
structure OwnOk (S : Nat) (m0 : MachineData) (σ' : RtState) (own : List (BitVec 64 × Nat)) : Prop where
  live : ∀ b ∈ own, b ∈ σ'.live
  apart : own.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2
  stack : ∀ b ∈ own, OffStack m0 S b.1 b.2

/-- **The registers to restore are in the frame**: `slots` gives for each its address, and the word there is the register's value at the call entered at `m0`. -/
def Saved (slots : List (Reg64 × BitVec 64)) (m0 : MachineData) (d : DataMem) : Prop := ∀ r ∈ slots, WordAt d r.2 8 (reg m0 r.1).toNat

end

public section

variable {d : DataMem} {a p : BitVec 64}

theorem flat_unique : ∀ {xs ys : List E} {p : BitVec 64}, BytesAt d p (xs.flatMap E.toBytes) → BytesAt d p (ys.flatMap E.toBytes) → xs.length = ys.length → xs = ys
  | [], ys, _, _, _, hl => (List.eq_nil_of_length_eq_zero hl.symm).symm
  | _ :: _, [], _, _, _, hl => by cases hl
  | x :: xs, y :: ys, p, h, h', hl => by
    rw [List.flatMap_cons] at h h'
    have hx := ProverAsm.Contract.Layout.eBytes_unique (ProverAsm.Contract.Layout.bytes_mid (l1 := []) (l2 := xs.flatMap E.toBytes) h)
      (ProverAsm.Contract.Layout.bytes_mid (l1 := []) (l2 := ys.flatMap E.toBytes) h')
    have hr := flat_unique (ProverAsm.Contract.Layout.bytes_mid (l1 := x.toBytes) (l2 := []) (by rw [List.append_nil]; exact h))
      (ProverAsm.Contract.Layout.bytes_mid (l1 := y.toBytes) (l2 := []) (by rw [List.append_nil]; exact h')) (Nat.succ.inj hl)
    rw [hx, hr]

/-- The scalars at an address are one list for each length. -/
theorem esAt_unique {xs ys : List E} (h : EsAt d p xs) (h' : EsAt d p ys) (hl : xs.length = ys.length) : xs = ys := flat_unique h.2 h'.2 hl

/-- **A held `Vec<F192>` has one value.** -/
theorem vecHeld_unique {own own' : List (BitVec 64 × Nat)} {xs ys : List E} (h : VecHeld own d a xs) (h' : VecHeld own' d a ys) : xs = ys := by
  obtain ⟨_, h, -⟩ := h
  obtain ⟨_, h', -⟩ := h'
  obtain ⟨rfl, hl⟩ := ProverAsm.Contract.Layout.vec_unique h.1 h'.1
  exact esAt_unique h.2 h'.2 hl

end

end ProverAsm.Contract.Prove.Cut
