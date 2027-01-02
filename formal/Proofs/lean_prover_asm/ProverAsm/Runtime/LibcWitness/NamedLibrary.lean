module

public import ProverAsm.Witness.SeqHost
public import Bridge.ProverAsm.Statement.Runtime.Setup
import ProverAsm.Heavy

/-!
# A library that has an entry for each name

`TextOk` asks that each function of the C library that the statements name is an entry of `Host.library`, and that `abort` does not come back. `nameHost` is a host with this: for each name its label and one byte of
data, an entry there, and the state at the entry as the one answer, so that no call comes back.

- `name_text`: `TextOk` holds there. `name_live`: each call has an answer (`HostLib.Live`).

This is no model of glibc, and no run on this host is meant. It shows that the two premises do not exclude each other, and that `HostLib.off` allows an entry for each name.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Witness.SeqHost

@[expose] public section

/-- For each name its label and one byte of data. -/
def nameProg (ls : List Label) : Program := ls.flatMap fun l ↦ [.label l, .byteArray ⟨#[0]⟩]

end

public section

theorem nameProg_bytes : ∀ ls : List Label, bytes (nameProg ls) = ls.length
  | [] => rfl
  | l :: ls => by
    have ih := nameProg_bytes ls
    have e : bytes (nameProg (l :: ls)) = 1 + bytes (nameProg ls) := by simp [nameProg, bytes, unit, ByteArray.size]; omega
    rw [e, ih, List.length_cons, Nat.add_comm]

theorem nameProg_mem {ls : List Label} {d : Directive} (h : d ∈ nameProg ls) : (∃ l, d = .label l) ∨ IsData d := by
  obtain ⟨l, -, h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl | h
  · exact .inl ⟨l, rfl⟩
  · obtain rfl := List.mem_singleton.mp h
    exact .inr trivial

end

@[expose] public section

/-- **The library with an entry at each label of the program**, whose calls do not come back. -/
def nameLib (ls : List Label) : HostLib (nameProg ls) (seqSizes.toLayout (nameProg ls)) where
  entry a := ∃ k l, (nameProg ls)[k]? = some (.label l) ∧ a = ((seqSizes.toLayout (nameProg ls)).apply (nameProg ls)).addrOf k
  ans s t := t = s
  off k d hd hz _ := (nameProg_mem (List.mem_of_getElem? hd)).resolve_left fun ⟨l, e⟩ ↦ by
    subst e
    simp [Kraken.Layout.size, hd] at hz
  fs := by
    rintro s _ rfl
    rfl

/-- The host with this library. Nothing is refused there. -/
@[instance_reducible]
def nameHost (ls : List Label) (h : ls.length < 2 ^ 64) : Host :=
  { seqHost (nameProg ls) (by rw [nameProg_bytes]; exact h) with library := nameLib ls, refuses := False }

end

public section

variable {ls : List Label} {h : ls.length < 2 ^ 64}

theorem name_entry {l : Label} (hl : l ∈ ls) :
    letI : Host := nameHost ls h
    Host.library.entry (Kraken.label! l) := by
  letI : Host := nameHost ls h
  have hm : Kraken.Directive.label l ∈ nameProg ls := List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_self⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (show ((nameProg ls).findIdx? (·.isLabel l)).isSome by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨_, hm, by simp [Kraken.Directive.isLabel_iff]⟩)
  refine ⟨k, l, ?_, Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := Host.prog) hk)⟩
  obtain ⟨h1, h2, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  rw [List.getElem?_eq_getElem h1, Kraken.Directive.isLabel_iff.mp h2]

/-- **`TextOk` holds at this host.** -/
theorem name_text : @TextOk (nameHost ("abort" :: (runtimeSyms ++ threadSyms ++ poolLibcSyms ++ topoRequests)) (by decide)) :=
  letI : Host := nameHost ("abort" :: (runtimeSyms ++ threadSyms ++ poolLibcSyms ++ topoRequests)) (by decide)
  ⟨fun _ hl ↦ name_entry hl, fun _ _ _ h ↦ h⟩

/-- **Each call has an answer there.** -/
theorem name_live :
    letI : Host := nameHost ls h
    Host.library.Live := fun s _ _ ↦ ⟨s, rfl⟩

end

#guard_axioms name_text
#guard_axioms name_live

end ProverAsm.Runtime.LibcWitness
