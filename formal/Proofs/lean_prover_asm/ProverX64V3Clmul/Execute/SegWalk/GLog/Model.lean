module

public import ProverAsm.Model.Execute.Machine
public import ProverAsm.Model.Segments.GPowTable

/-!
# `g_log_below` on a segment's machine, in the monad

`Machine.gLogBelowS` and `Machine.gLogOrS` on `SegMem GPow` (`gLogBelowS_seg`, `gLogOrS_seg`,
`bind_gLogOrS`): `g_log_below`'s logarithm and machine, or the fault (`gLogE`). `Deref`'s `a2`,
`Jump`'s taken branch and the allocating hints run them.

The proofs never let a definitional check reach `SegMem.gLogBelow`: `gLogBelow_seg` goes through
the instance's equation, and `gLogOrS_apply` is stated for any machine. A bare `rfl` there
unfolds `SegMem.gLogBelow` (deep recursion, and out of memory at 9 GB); so does a `simp` through
`Machine.gLogOrS` and the monad's bind, or the same lemma with a literal bound (`maxCells`). Use
`gLogOrS_seg` and `gLogOrS_bind`, stated for a variable bound through the named matchers `gLogRes`
and `gLogThen`, and instantiate them; never write a `match` on a `g_log_below` result in a
statement.

- `gLogThen`, `gLogRes_bind`, `gLogOrS_bind`: a bind after `gLogOrS`, through the one matcher on
  a result;
- `get_seg`, `written_seg`: a hint's reads on a segment's machine, through the instance's equation;
- `read_seg`, `put_seg`, `bump_seg`, `row_seg`, `gNote_seg`, `gPow_seg`, `derefCell_seg`: the
  machine's other fields on a segment's machine, through the instance's equation. To prove a step
  of the model on `SegMem GPow`, prove it over any `[Machine M]`, then instantiate it and rewrite
  only the instance's fields by these lemmas (`Deref.deref_apply`, `Deref.deref_step`);
- `gLogBelow_lookup`, `gLogBelow_cache`, `gLogBelow_find_none`, `gLogBelow_find_some`: the model's
  `g_log_below` by the code's paths: the shared index, the segment's cache, `GPow::find`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Machine MachineM Fault)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `g_log_below`'s result as the logarithm and the machine, or the fault. -/
def gLogRes {M : Type} (p : Option Nat × M) (f : Fault) : Except Fault (Nat × M) :=
  match p with
  | (some k, s') => .ok (k, s')
  | (none, _) => .error f

/-- `g_log_below`'s logarithm and machine, or the fault. -/
def gLogE (s : SegMem GPow) (x : K) (b : Nat) (f : Fault) : Except Fault (Nat × SegMem GPow) :=
  gLogRes (s.gLogBelow x b) f

/-- **`gLogOrS` on any machine**: `gLogBelow`'s logarithm and machine, or the fault. -/
theorem gLogOrS_apply {M : Type} [Machine M] (x : K) (b : Nat) (f : Fault) (s : M) :
    Machine.gLogOrS x b f s = gLogRes (Machine.gLogBelow s x b) f := by
  unfold Machine.gLogOrS Machine.gLogBelowS gLogRes
  rcases h : Machine.gLogBelow s x b with ⟨_ | k, s'⟩ <;> simp [h]

/-- **`g_log_below` on a segment's machine** is `SegMem.gLogBelow`, through the instance's
equation. -/
theorem gLogBelow_seg (s : SegMem GPow) (x : K) (b : Nat) :
    Machine.gLogBelow s x b = s.gLogBelow x b :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.gLogBelow _ i s x b)
    (ProverAsm.Model.Segments.instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))

/-! The machine's other fields on a segment's machine, through the instance's equation, so that no
check unfolds a `SegMem` operation. -/

theorem read_seg (s : SegMem GPow) (c : Nat) : Machine.read s c = s.read c :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.read _ i s c)
    (ProverAsm.Model.Segments.instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem derefCell_seg (s : SegMem GPow) (a b : Nat) :
    Machine.derefCell s a b = .ok (s.derefCell a b) :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.derefCell _ i s a b)
    (ProverAsm.Model.Segments.instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem put_seg (s : SegMem GPow) (c : Nat) (v : E) : Machine.put s c v = .ok (s.put c v) :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.put _ i s c v)
    (ProverAsm.Model.Segments.instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem bump_seg (s : SegMem GPow) (c : Nat) : Machine.bump s c = s.bump c :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.bump _ i s c)
    (ProverAsm.Model.Segments.instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem row_seg (s : SegMem GPow) (k : Nat) : Machine.row s k = s.row k :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.row _ i s k)
    (ProverAsm.Model.Segments.instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem gNote_seg (s : SegMem GPow) (k : Nat) : Machine.gNote s k = s.gNote k :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.gNote _ i s k)
    (ProverAsm.Model.Segments.instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem gPow_seg (s : SegMem GPow) (k : Nat) : Machine.gPow s k = s.gPow k :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.gPow _ i s k)
    (ProverAsm.Model.Segments.instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))

/-- **`gLogBelowS` on any machine.** -/
theorem gLogBelowS_apply {M : Type} [Machine M] (x : K) (b : Nat) (s : M) :
    Machine.gLogBelowS x b s = .ok (Machine.gLogBelow s x b) := rfl

/-- **`gLogBelowS` on a segment's machine.** -/
theorem gLogBelowS_seg (s : SegMem GPow) (x : K) (b : Nat) :
    Machine.gLogBelowS x b s = .ok (s.gLogBelow x b) := by
  rw [gLogBelowS_apply, gLogBelow_seg]

/-- **`gLogOrS` on a segment's machine** is `gLogE`. -/
theorem gLogOrS_seg (x : K) (b : Nat) (f : Fault) (s : SegMem GPow) :
    Machine.gLogOrS x b f s = gLogE s x b f := by
  rw [gLogOrS_apply, gLogBelow_seg, gLogE]

/-- **A bind after `gLogOrS`** on a segment's machine: after `gLogE`. -/
theorem bind_gLogOrS {β : Type} (x : K) (b : Nat) (f : Fault) (g : Nat → MachineM (SegMem GPow) β)
    (s : SegMem GPow) :
    (Machine.gLogOrS x b f >>= g) s = (gLogE s x b f).bind fun p ↦ g p.1 p.2 := by
  rw [MachineM.bind_apply, gLogOrS_seg]

/-- **What follows a `g_log_below` result `p`**: `g` of the logarithm and the machine, or the fault.
The one matcher on a result that statements use: the kernel unfolds `SegMem.gLogBelow` when it has
to equate two different matchers on `s.gLogBelow x b` (out of memory at 4 GB), so a statement never
writes its own `match` on it. -/
def gLogThen {M β : Type} (p : Option Nat × M) (f : Fault) (g : Nat → M → Except Fault β) :
    Except Fault β :=
  match p with
  | (some k, s') => g k s'
  | (none, _) => .error f

/-- **A bind after `gLogRes`** is `gLogThen`, for any result. -/
theorem gLogRes_bind {M β : Type} (p : Option Nat × M) (f : Fault) (g : Nat → M → Except Fault β) :
    (gLogRes p f).bind (fun q ↦ g q.1 q.2) = gLogThen p f g := by
  rcases p with ⟨_ | k, s'⟩ <;> rfl

/-- **`gLogThen` of a result with a logarithm** `e`: `g` of it and the machine. Generic in the
result, so that a proof never reduces `gLogThen` on a concrete `s.gLogBelow x b`. -/
theorem gLogThen_some {M β : Type} {p : Option Nat × M} {e : Nat} {s' : M} (h : p = (some e, s'))
    (f : Fault) (g : Nat → M → Except Fault β) : gLogThen p f g = g e s' := by
  subst h
  rfl

/-- **`gLogThen` of a result without a logarithm**: the fault. -/
theorem gLogThen_none {M β : Type} {p : Option Nat × M} (h : p.1 = none) (f : Fault)
    (g : Nat → M → Except Fault β) : gLogThen p f g = .error f := by
  obtain ⟨o, s'⟩ := p
  cases o with
  | none => rfl
  | some _ => cases h

/-- **What follows `gLogOrS`** on a segment's machine: `gLogThen` of `g_log_below`'s result. -/
theorem gLogOrS_bind {β : Type} (x : K) (b : Nat) (f : Fault) (s : SegMem GPow)
    (g : Nat → SegMem GPow → Except Fault β) :
    (Machine.gLogOrS x b f s).bind (fun p ↦ g p.1 p.2) = gLogThen (s.gLogBelow x b) f g := by
  rw [gLogOrS_seg, gLogE, gLogRes_bind]

/-- **A hint's read on a segment's machine** is `observe`'s word, through the instance's
equation. -/
theorem get_seg (s : SegMem GPow) (c : Nat) :
    Machine.get s c = ((s.observe c).1.word, (s.observe c).2) :=
  (congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.get _ i s c)
    (ProverAsm.Model.Segments.instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))).trans
    rfl

/-- **Whether a cell is written**, on a segment's machine: `observe`'s state. -/
theorem written_seg (s : SegMem GPow) (c : Nat) :
    Machine.written s c = ((s.observe c).1.state == .written, (s.observe c).2) :=
  (congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.written _ i s c)
    (ProverAsm.Model.Segments.instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))).trans
    rfl

/-! ## `g_log_below` by the code's paths

Stated for any table, so that no check unfolds `GPow`'s reads. -/

section
variable {T : Type} [ProverAsm.Model.Segments.SharedGPowTable T]
  {s : SegMem T} {x : K} {b : Nat}

/-- **The shared index has `x`** with exponent `e`: the logarithm if below `b`, the machine
unchanged. -/
theorem gLogBelow_lookup {e : Nat}
    (h : ProverAsm.Model.Segments.SharedGPowTable.lookup s.mem.g x = some e) :
    s.gLogBelow x b = (if e < b then some e else none, s) := by
  unfold SegMem.gLogBelow
  simp only [h, Option.some_or]

/-- **The index misses `x`, the segment's cache has it** with exponent `e`: the logarithm if
below `b`, the machine unchanged. -/
theorem gLogBelow_cache {e : Nat}
    (h : ProverAsm.Model.Segments.SharedGPowTable.lookup s.mem.g x = none)
    (hc : s.seg.cache x = some e) :
    s.gLogBelow x b = (if e < b then some e else none, s) := by
  unfold SegMem.gLogBelow
  simp only [h, Option.none_or, hc]

/-- **Both miss and `GPow::find` finds nothing**: no logarithm, the machine unchanged. -/
theorem gLogBelow_find_none
    (h : ProverAsm.Model.Segments.SharedGPowTable.lookup s.mem.g x = none)
    (hc : s.seg.cache x = none)
    (hf : ProverAsm.Model.Segments.SharedGPowTable.find s.mem.g x b = none) :
    s.gLogBelow x b = (none, s) := by
  unfold SegMem.gLogBelow
  simp only [h, Option.none_or, hc, hf]

/-- **Both miss and `GPow::find` finds `e`**: the logarithm if below `b`, the cache noting it. -/
theorem gLogBelow_find_some {e : Nat}
    (h : ProverAsm.Model.Segments.SharedGPowTable.lookup s.mem.g x = none)
    (hc : s.seg.cache x = none)
    (hf : ProverAsm.Model.Segments.SharedGPowTable.find s.mem.g x b = some e) :
    s.gLogBelow x b = (if e < b then some e else none,
      { s with seg.cache := fun y ↦ if y = x then some e else s.seg.cache y }) := by
  unfold SegMem.gLogBelow
  simp only [h, Option.none_or, hc, hf]

end

end

/-! ## What `g_log_below` changes: the segment's cache alone -/

public section
variable {T : Type} [ProverAsm.Model.Segments.SharedGPowTable T] (s : SegMem T) (x : K) (b : Nat)

/-- **`g_log_below`'s machine** is the machine, or the machine with `x`'s logarithm cached. -/
theorem gLogBelow_snd :
    (s.gLogBelow x b).2 = s ∨
      ∃ k, (s.gLogBelow x b).2 =
        { s with seg.cache := fun y ↦ if y = x then some k else s.seg.cache y } := by
  unfold SegMem.gLogBelow
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩

/-- **`g_log_below`'s logarithm is below the bound.** -/
theorem gLogBelow_some_lt {e : Nat} {s' : SegMem T} (h : s.gLogBelow x b = (some e, s')) :
    e < b := by
  unfold SegMem.gLogBelow at h
  split at h
  · split at h
    · exact (Option.some.inj (Prod.mk.inj h).1) ▸ ‹_›
    · cases (Prod.mk.inj h).1
  · split at h
    · cases (Prod.mk.inj h).1
    · split at h
      · exact (Option.some.inj (Prod.mk.inj h).1) ▸ ‹_›
      · cases (Prod.mk.inj h).1

theorem gLogBelow_mem : (s.gLogBelow x b).2.mem = s.mem := by
  rcases gLogBelow_snd s x b with h | ⟨k, h⟩ <;> rw [h]

theorem gLogBelow_rows : (s.gLogBelow x b).2.seg.rows = s.seg.rows := by
  rcases gLogBelow_snd s x b with h | ⟨k, h⟩ <;> rw [h]

theorem gLogBelow_own : (s.gLogBelow x b).2.seg.own = s.seg.own := by
  rcases gLogBelow_snd s x b with h | ⟨k, h⟩ <;> rw [h]

theorem gLogBelow_nbump : (s.gLogBelow x b).2.seg.nbump = s.seg.nbump := by
  rcases gLogBelow_snd s x b with h | ⟨k, h⟩ <;> rw [h]

theorem gLogBelow_pending : (s.gLogBelow x b).2.seg.pending = s.seg.pending := by
  rcases gLogBelow_snd s x b with h | ⟨k, h⟩ <;> rw [h]

end

end ProverX64V3Clmul.Execute.SegWalk
