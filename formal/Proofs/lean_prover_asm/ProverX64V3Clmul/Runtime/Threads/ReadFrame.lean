module

public import Elf.X64.Frame
import all Kraken.Mem

/-!
# The read frame of a confined step

`step1Acc_agree`: a step whose memory accesses are within `Rd` and `Wr` (`Sym.step1Acc`, the runtime contracts'
`step1In`) does the same from every memory that agrees with its own on the bytes of `Rd` and `Wr`. So another thread
that writes only outside a step's footprint cannot change what the step does. It is `Elf.X64.Frame`'s two-memory
simulation (`step1Acc_sim`) for agreement on `Rd` and `Wr` (`Ag`): each load and store asks for its span, which the
check puts within `Rd` or `Wr`, where the two memories agree.
-/

namespace NativeRustcX64

open NativeRustc

public section

/-- The memories `d₁` and `d₂` agree on the bytes of `Rd` and `Wr`. -/
def Ag (Rd Wr : BitVec 64 → Prop) (d₁ d₂ : DataMem) : Prop :=
  ∀ q, Rd q ∨ Wr q → d₁.get? q = d₂.get? q

section
variable {Rd Wr : BitVec 64 → Prop}

theorem loadInt_ag {d₁ d₂ : DataMem} (hf : Ag Rd Wr d₁ d₂) {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, Rd (a + BitVec.ofNat 64 i) ∨ Wr (a + BitVec.ofNat 64 i)) :
    Mem.loadInt d₂ a n = Mem.loadInt d₁ a n := by
  unfold Mem.loadInt Mem.loadBytes
  congr 2
  refine List.map_congr_left fun i hi => ?_
  exact (hf _ (h i (List.mem_range.mp hi))).symm

theorem storeInt_ag {d₁ d₂ : DataMem} (hf : Ag Rd Wr d₁ d₂) (a : BitVec 64) (n : Nat) (v : Int) :
    Ag Rd Wr (Mem.storeInt d₁ a n v) (Mem.storeInt d₂ a n v) := by
  intro q hq
  unfold Mem.storeInt
  rw [get?_storeBytes, get?_storeBytes, hf q hq]

/-- Agreement on `Rd` and `Wr` is a simulation for the accesses `Rd` and `Wr`. -/
instance ag_sim : MemSim Rd Wr (Ag Rd Wr) where
  load hf h hl := by rw [loadInt_ag hf h, hl]
  store hf _ _ v := storeInt_ag hf _ _ v

/-- **The read frame**: a step whose accesses are within `Rd` and `Wr` (`step1Acc`) does the same from any memory
that agrees on the bytes of `Rd` and `Wr`: from `{ m with dmem := d₂ }` it is a step of the same kind, whose every
end is an end of the step from `m` with a memory that again agrees on them. -/
theorem step1Acc_agree [Host] {m : MachineData} {pc : Int64} {d₂ : DataMem} {P : MachineState → Prop}
    (hf : Ag Rd Wr m.dmem d₂) (hstep : Sym.step1Acc Rd Wr Host.exe ⟨m, pc⟩ P) :
    Sym.step1Acc Rd Wr Host.exe ⟨{ m with dmem := d₂ }, pc⟩ fun st ↦
      ∃ m₁, P ⟨m₁, st.pc⟩ ∧ Ag Rd Wr m₁.dmem st.data.dmem ∧ st.data = { m₁ with dmem := st.data.dmem } :=
  step1Acc_sim hf hstep fun m₁ _ _ hf' h' => ⟨m₁, h', hf', rfl⟩

/-- `AllAcc` for a weaker post. -/
theorem _root_.Kraken.Effects.AllAcc.post {e : Effects} {P P' : MachineState → Prop} (hP : ∀ s, P s → P' s)
    (h : e.AllAcc Rd Wr P) : e.AllAcc Rd Wr P' := by
  induction e with
  | done a => exact hP a h
  | @undefined _ _ cont ih => exact fun v => ih v (h v)
  | require_read_access sp cont ih => exact ⟨h.1, ih () h.2⟩
  | require_write_access sp cont ih => exact ⟨h.1, ih () h.2⟩
  | require_exec_access p cont ih => exact ih () h
  | _ => exact h.elim

end

end

end NativeRustcX64
