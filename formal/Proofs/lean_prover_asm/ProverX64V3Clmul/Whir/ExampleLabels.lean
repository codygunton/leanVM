module

public import Bridge.ProverAsm.Statement.Runtime.Machine
public import ProverAsm.Runtime.Bytes

/-!
# An example's labels, for a host

An example state names addresses for the labels that the proofs read. `LabelsAt f ls`: the host gives the labels `ls` the addresses `f`. The example's theorems hold at each such host.
-/

namespace ProverX64V3Clmul.Whir

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **The host's labels `ls` are at the addresses `f`.** -/
@[expose] def LabelsAt [Host] (f : Label → Int64) (ls : List Label) : Prop := ∀ l ∈ ls, Kraken.Labels.label! l = f l

variable [Host] {f : Label → Int64} {ls : List Label}

theorem LabelsAt.addrOf (h : LabelsAt f ls) {l : Label} (hl : l ∈ ls) : addrOf l = (f l).toBitVec := by
  exact congrArg Int64.toBitVec (h l hl)

theorem LabelsAt.gotAddr (h : LabelsAt f ls) {l : Label} (hl : gotLabel l ∈ ls) : gotAddr l = (f (gotLabel l)).toBitVec := by
  exact congrArg Int64.toBitVec (h _ hl)

theorem LabelsAt.mono {ls' : List Label} (h : LabelsAt f ls) (hs : ∀ l ∈ ls', l ∈ ls) : LabelsAt f ls' := fun l hl ↦ h l (hs l hl)

end

end ProverX64V3Clmul.Whir
