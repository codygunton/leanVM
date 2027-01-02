module

public import ProverAsm.Runtime.X64.Hrk.Calls
public import Bridge.ProverX64V3Clmul.Code.Isa.ResultUnwrapFailed
public import Elf.X64.Sym.Cfg.Step1
import all Kraken.X64.Semantics
import ProverAsm.Heavy

/-!
# States from which no run comes to a set of states (x86-64)

- **`never`**: a set `J` of states such that each step from it can stay in it, and that has no state of `Q`: no run from `J` surely comes to `Q`;
- `out_stays`: at an address with no directive, the model's step leaves the state as it is;
- **`unwrap_never`**: where the pinned `core::result::unwrap_failed` is placed and `core::panicking::panic_fmt` is `ud2`, no run from `unwrap_failed` surely comes to an address `a` that is none of
  the two functions' own. Any registers and any memory: a store that finds no memory has no next state.

It is about a model host's `panic_fmt`. A real `panic_fmt` unwinds or ends the process.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.Hrk
open Kraken.X64 (Operation)

public section

section
variable [Host]

/-- **No run from `J` surely comes to `Q`**, in the host's thread (`hb`). -/
theorem never {J Q : MachineState → Prop} (hJ : ∀ s, J s → ∀ P, Host.step s P → ∃ s', J s' ∧ P s') (hQ : ∀ s, J s → ¬ Q s) {s : MachineState} (hb : s.data.fsBase = Host.tp) (hs : J s) :
    ¬ Eventually (step1 Host.exe) Q s := fun h ↦ by
  replace h := h.atBase hb
  clear hb
  induction h with
  | done s h => exact hQ s hs h.1
  | step s mid h1 _ ih =>
    obtain ⟨s', h2, h3⟩ := hJ s hs mid h1
    exact ih s' h3 h2

/-- **At an address with no directive the step changes nothing.** -/
theorem out_stays {s : MachineState} (h : Host.exe.directivesAtAddress s.pc = []) {P : MachineState → Prop} (hs : _root_.step1 Host.exe s P) : P s := by
  unfold _root_.step1 Executable.step at hs
  rw [h] at hs
  exact hs

end

/-- **An effect can lead to the address `a` only**: each set that it surely reaches has a state there. -/
@[expose] def Goes (a : Int64) (e : Effects) : Prop := ∀ P : MachineState → Prop, e.All P → ∃ m, P ⟨m, a⟩

section
variable [Host] [AddressSize] {a : Int64} {w : Width}

omit [Host] [AddressSize] in
theorem store_goes (m : MachineData) (addr : BitVec 64) (v : w.type) {ret : MachineData → Effects} (h : ∀ m, Goes a (ret m)) : Goes a (m.store addr v ret) := fun P hP ↦ by
  unfold MachineData.store at hP
  unfold Kraken.require_access at hP
  dsimp only at hP
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none => rw [hl] at hP; split at hP <;> exact False.elim hP
  | some _ => rw [hl] at hP; split at hP <;> exact h _ P hP

theorem set_goes (m : MachineData) (d : Dst w) (v : w.type) (p : Std.Rco Int64) {ret : MachineData → Effects} (h : ∀ m, Goes a (ret m)) : Goes a (m.set d v p ret) := by
  cases d with
  | reg r => exact h _
  | mem _ => exact store_goes _ _ _ h

/-- The instructions of `unwrap_failed` before its call. -/
@[expose] def plain : Operation w → Bool
  | .mov _ (.regOrMem (.reg _)) | .push (.regOrMem (.reg _)) | .lea _ _ | .sub (.reg _) (.imm _) => true
  | _ => false

theorem op_goes {op : Operation w} (h : plain op = true) (m : MachineData) (p : Std.Rco Int64) (jmp : Int64 → MachineData → Effects) :
    Goes a (op.interp p m (fun m' ↦ .done ⟨m', a⟩) jmp) := by
  have d : ∀ m' : MachineData, Goes a (.done ⟨m', a⟩) := fun m' P h ↦ ⟨m', h⟩
  unfold plain at h
  split at h
  · unfold Operation.interp
    exact set_goes _ _ _ _ d
  · unfold Operation.interp
    exact store_goes _ _ _ d
  · unfold Operation.interp
    exact d _
  · unfold Operation.interp
    exact d _
  · cases h

end

section
variable [Host] {k : Nat}

/-- **A directive of positive size, run from its address, is one step**: what the step surely reaches, its semantics does. -/
theorem interp_of_step1 {d : Directive} (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k) {post : MachineState → Prop} {s : MachineData}
    (h : _root_.step1 Host.exe ⟨s, Host.addrOf k⟩ post) :
    (Directive.interp d s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ (fun s' ↦ .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' ↦ .done ⟨s', a⟩)).All post := by
  have hsucc := Host.addrOf_succ hd
  obtain ⟨n, hsize⟩ : ∃ n, Host.layout.size k = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hz).symm⟩
  unfold _root_.step1 Executable.step at h
  dsimp only at h
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (Host.directivesAtAddress_addrOf hd (by omega))] at h
  simp only [Directives.interp, hsize] at h
  rw [hsucc, hsize]
  exact h

/-- The code. -/
abbrev uCode : List Directive := ProverX64V3Clmul.Isa.ResultUnwrapFailed.code

/-- `core::panicking::panic_fmt` on a model host: `ud2`. -/
@[expose] def panicCode : List Directive := [.label panicFmtLabel, .byteArray ⟨#[0x0f, 0x0b]⟩]

@[expose] def plainDir : Directive → Bool
  | .instr (.regular .W64 _ op) => plain op
  | _ => false

omit [Host] in
theorem u_plain : ∀ i < 18, (uCode[i + 1]?.map plainDir) = some true := by decide +kernel

omit [Host] in
theorem u_call : uCode[19]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label panicFmtLabel) .after_current_instruction))))) := by decide +kernel

theorem zero_label {l : Label} (h : Host.prog[k]? = some (.label l)) : Host.addrOf (k + 1) = Host.addrOf k := by
  rw [Host.addrOf_succ h, show Host.layout.size k = 0 by simp only [Kraken.Layout.size, h]]
  exact Int64.add_zero _

/-- **`unwrap_failed` never comes back** where `panic_fmt` is `ud2`, and no entry of the library (`hl`): no run from it in the host's thread surely comes to an address `a` that is none of the two functions'. -/
theorem unwrap_never {kp : Nat} {a : Int64} (hp : NativeRustcX64.Placed uCode k) (hq : NativeRustcX64.Placed panicCode kp) (ha : ∀ i ≤ 19, a ≠ Host.addrOf (k + i)) (ha' : a ≠ Host.addrOf kp)
    (hl : ¬ Host.library.entry (Host.addrOf kp)) {s : MachineState} (hb : s.data.fsBase = Host.tp) (hs : s.pc = Kraken.label! unwrapFailedLabel) : ¬ Eventually (step1 Host.exe) (fun st ↦ st.pc = a) s := by
  have h0 : Host.addrOf (k + 0 + 1) = Host.addrOf (k + 0) := zero_label (hp.1.getElem?_of (show uCode[0]? = some (.label unwrapFailedLabel) by decide +kernel) rfl)
  have hq0 : Host.addrOf (kp + 0 + 1) = Host.addrOf (kp + 0) := zero_label (hq.1.getElem?_of (show panicCode[0]? = some (.label panicFmtLabel) from rfl) rfl)
  have hlp : Kraken.label! panicFmtLabel = Host.addrOf kp := hq.label (j := 0) rfl
  refine never (J := fun s ↦ (∃ i, 1 ≤ i ∧ i ≤ 19 ∧ s.pc = Host.addrOf (k + i)) ∨ s.pc = Host.addrOf kp) ?_ ?_ hb (.inl ⟨1, Nat.le_refl _, by decide, ?_⟩)
  · rintro ⟨m, _⟩ (⟨i, h1, h2, rfl⟩ | rfl) P h
    · by_cases hi : i = 19
      · subst hi
        have hd := hp.1.getElem?_of u_call rfl
        have h := interp_of_step1 hd (instr_size_pos hd) (h.resolve_left fun h ↦ instr_off hd h.1).2
        obtain ⟨m', h⟩ : ∃ m', P ⟨m', Kraken.label! panicFmtLabel⟩ := by
          simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!, Kraken.Effects.All] at h
          obtain ⟨m', h⟩ := store_goes (a := Kraken.label! panicFmtLabel) _ _ _ (fun m' P h ↦ ⟨m', by
            simp only [Kraken.Effects.All] at h
            rw [Int64.ofBitVec_toBitVec] at h
            have e : ∀ x y : Int64, x + (y - x) = y := fun x y ↦ by rw [← Int64.toBitVec_inj]; simp only [Int64.toBitVec_add, Int64.toBitVec_sub]; bv_omega
            rwa [e] at h⟩) P h
          exact ⟨m', h⟩
        exact ⟨_, .inr hlp, h⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hc := u_plain j (by omega)
        cases hg : uCode[j + 1]? with
        | none => rw [hg] at hc; cases hc
        | some d =>
          rw [hg] at hc
          have hc : plainDir d = true := Option.some.inj hc
          unfold plainDir at hc
          split at hc
          swap
          · cases hc
          have hd := hp.1.getElem?_of hg rfl
          have h := interp_of_step1 hd (instr_size_pos hd) (h.resolve_left fun h ↦ instr_off hd h.1).2
          simp only [Directive.interp, Instr.interp, Kraken.Effects.All] at h
          obtain ⟨m', h⟩ := @op_goes _ ⟨.W64⟩ _ _ _ hc _ _ _ P h
          exact ⟨_, .inl ⟨j + 2, by omega, by omega, rfl⟩, h⟩
    · have h := (h.resolve_left fun h ↦ hl h.1).2
      rw [show kp = kp + 0 from rfl, ← hq0] at h
      have hd := hq.1.getElem?_of (show panicCode[1]? = some (.byteArray ⟨#[0x0f, 0x0b]⟩) from rfl) rfl
      exact (interp_of_step1 hd (by simp only [Kraken.Layout.size, hd]; decide) h).elim
  · rintro s (⟨i, h1, h2, h3⟩ | h3) h
    · exact ha i h2 (h.symm.trans h3)
    · exact ha' (h.symm.trans h3)
  · rw [hs, hp.label (j := 0) (l := unwrapFailedLabel) (by decide +kernel)]
    exact h0.symm

end

end

#guard_axioms unwrap_never

end ProverAsm.Runtime.LibcWitness
