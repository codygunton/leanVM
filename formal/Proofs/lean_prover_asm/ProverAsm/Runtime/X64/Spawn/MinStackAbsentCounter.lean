module

public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# C12.05 `rustMinStackAbsent` is an external supplier's contract, not a theorem

`rustMinStackAbsent S` says what the C library's `getenv` does at `"RUST_MIN_STACK"`. The prover's program has no
`getenv`: its body belongs to the C library, and a `Host` is any program. So no theorem proves the text for every
`Host`. `emptyHost` has an empty program; there every state steps to itself, so no call returns.
-/

namespace Deployment.Runtime.Target

open NativeRustcX64 ProverAsm.Runtime Kraken.X64

@[expose] public section

/-- What `getenv` does at `"RUST_MIN_STACK"` where the variable is not set, as a statement with no condition on the library. -/
def RustMinStackAbsent [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "getenv")
    (fun m ↦ StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
      BytesAt m.dmem (reg m .rdi) ("RUST_MIN_STACK".toUTF8.toList ++ [0]))
    (fun m m' ↦ reg m' .rax = 0#64 ∧ NoEffectPost S m m' ∧ m'.df = false)

/-- A host with no code. -/
@[reducible] def emptyHost : Host where
  prog := []
  tp := 0
  layout := { start := 0, instrSize := fun _ ↦ 1, instrSize_pos := fun _ ↦ by decide, alignSize := fun _ ↦ 0 }
  library := .none _ _
  refuses := True
  secs := []
  secs_law := by simp
  addr_determines_offset := by
    intro j k _
    simp [Kraken.Executable.sizeBefore, Kraken.Layout.apply]

theorem step_empty (s : MachineState) (p : MachineState → Prop)
    (hb : s.data.fsBase = (@Host.tp emptyHost)) (h : @NativeRustcX64.step1 emptyHost (@Host.exe emptyHost) s p) : p s := by
  replace h := (h hb).elim (fun h ↦ h.1.elim) (·.2)
  have hw : ∀ a, Kraken.Executable.withAddresses (⟨a, []⟩ : Executable) = [] := by
    intro a; simp [Kraken.Executable.withAddresses]
  have hd : (@Host.exe emptyHost).directivesAtAddress s.pc = [] := by
    have he : (@Host.exe emptyHost) = ⟨emptyHost.layout.start, []⟩ := rfl
    rw [he, Kraken.Executable.directivesAtAddress, hw]
    rfl
  simp only [_root_.step1, Executable.step, hd, Directives.interp] at h
  exact h

theorem ev_empty {Q : MachineState → Prop} (st : MachineState) (hb : st.data.fsBase = (@Host.tp emptyHost))
    (h : Eventually (@NativeRustcX64.step1 emptyHost (@Host.exe emptyHost)) Q st) : Q st := by
  induction h with
  | done _ hq => exact hq
  | step s mid hs _ ih => exact ih s (step_empty _ _ hb hs) hb

def key : List UInt8 := "RUST_MIN_STACK".toUTF8.toList ++ [0]

/-- The bytes of `m0`: eight of stack at 8 and the key at 64. -/
def cells : List (BitVec 64 × UInt8) :=
  ((List.range 8).map fun i ↦ (BitVec.ofNat 64 (8 + i), (0 : UInt8))) ++
    key.mapIdx fun i b ↦ (BitVec.ofNat 64 (64 + i), b)

/-- A state with the stack and the key mapped. -/
def m0 : MachineData :=
  { fsBase := 0, regs := { rsp := 8, rdi := 64 }, dmem := Std.ExtHashMap.ofList cells }

theorem m0_get {k : BitVec 64} {v : UInt8} (h : (k, v) ∈ cells) : m0.dmem.get? k = some v := by
  have hp : List.Pairwise (fun a b ↦ (a.fst == b.fst) = false) cells := by decide +kernel
  rw [Std.ExtHashMap.get?_eq_getElem?]
  exact Std.ExtHashMap.getElem?_ofList_of_mem (by simp) hp h

theorem m0_pre : StackOk m0 0 ∧ (rspOf m0).toNat % 16 = 8 ∧ m0.df = false ∧
    BytesAt m0.dmem (reg m0 .rdi) key := by
  have hs : rspOf m0 = 8 := by decide +kernel
  have hd : reg m0 .rdi = 64 := by decide +kernel
  refine ⟨⟨?_, ?_, ?_⟩, ?_, rfl, ?_⟩
  · rw [hs]; decide
  · rw [hs]; decide
  · intro i hi
    have : (rspOf m0 - BitVec.ofNat 64 0 + BitVec.ofNat 64 i) = BitVec.ofNat 64 (8 + i) := by
      rw [hs, BitVec.ofNat_add]; simp
    rw [this, m0_get (v := 0)]
    · rfl
    · exact List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 (by simpa using hi), rfl⟩)
  · rw [hs]; decide
  · intro i hi
    have : reg m0 .rdi + BitVec.ofNat 64 i = BitVec.ofNat 64 (64 + i) := by
      rw [hd, BitVec.ofNat_add]; simp
    rw [this, m0_get (v := key[i])]
    exact List.mem_append_right _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩)

/-- No theorem proves `RustMinStackAbsent` for every host. -/
theorem rustMinStackAbsent_not_provable : ¬ ∀ (h : Host) (S : Nat), @RustMinStackAbsent h S := by
  intro H
  have h := H emptyHost 0 m0 m0_pre
  have := ev_empty _ rfl h
  exact absurd this.2.1 (by decide +kernel)

end

#guard_axioms rustMinStackAbsent_not_provable

end Deployment.Runtime.Target
