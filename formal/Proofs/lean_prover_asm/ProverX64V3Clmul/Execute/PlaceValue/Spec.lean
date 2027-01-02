module

public import ProverX64V3Clmul.Execute.PlaceValue.Entry
public import ProverX64V3Clmul.Execute.PlaceValue.Steps
public import ProverX64V3Clmul.Execute.PlaceValue.Tail
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C0
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C1
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C2
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C3
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C4
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C5
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C6
public import ProverX64V3Clmul.Execute.PlaceValue.Walks.C7
public import ProverAsm.Contract.Prove.ImageLists
public import ProverAsm.Heavy

/-!
# `isa::keccak::place_value` on x86-64 meets its contract

`placeValue_spec`: placed anywhere, with the runtime's contracts (`(seqCfg rt).Ok`) and the linked image's alignments
(`LinkOk`), `place_value` meets `PlaceValueSpec` with `S + 192` bytes of stack: it returns the cells `placeValue`
gives in a new `Vec`, and the fills, or the process ends at a failed allocation. `run` is the same for any run (`RunCfg.Ok`). The
proof runs the steps from the entry (`entry_step`) to the tail call of `free` (`tail_step`) over
the cell's walks (`walksOf`).
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.KeccakPlaceValue (code)
open ProverAsm.Contract.Prove.EntryImage (Image LinkOk executeImage runAligns)

public section

/-- The walks of the cell `c`. -/
def walksOf : (c : Fin 8) → WalkSet c.val
  | ⟨0, _⟩ => walks0
  | ⟨1, _⟩ => walks1
  | ⟨2, _⟩ => walks2
  | ⟨3, _⟩ => walks3
  | ⟨4, _⟩ => walks4
  | ⟨5, _⟩ => walks5
  | ⟨6, _⟩ => walks6
  | ⟨7, _⟩ => walks7

variable [Host] {k : Nat}

/-- **The run from the entry**: the return `PlaceValueSpec` asks for, or an allocation failure. -/
theorem run (hp : Placed code k) {c : Call} (hE : c.E.Ok) (hb : c.E.rt.budget ≤ c.S) (he : Entry c) : Goal c ⟨c.m0, Host.addrOf k⟩ :=
  entry_step hE hb hp he (walksOf c.cc)
    (fun _ _ hA => allocA_step hE he (walksOf c.cc) hp
      (fun _ _ hA => cpy_step hE hb he (walksOf c.cc) hp
        (fun _ _ hA => bytes_step hE hb he (walksOf c.cc) hp
          (fun _ _ hA => allocB_step hE he (walksOf c.cc) hp
            (fun _ _ hA => copy_step hE he (walksOf c.cc) hp
              (fun _ _ hA => tail_step hE hb he (walksOf c.cc) hp hA) hA) hA) hA) hA) hA)
    (entry_at he)

/-- **`isa::keccak::place_value` meets `PlaceValueSpec`**, with `S + 192` bytes of stack. `vmovdqa` reads `.LCPI195_0`, so its address must be a multiple of
32 (`hal`). The contract's `TablesAt` does not say it (`tableAlign ".LCPI195_0"` is `1`); the linked image does (`pool_align`). -/
theorem placeValue_of_align (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (hp : Placed code k) {rt : Runtime} (hC : (seqCfg rt).Ok) {S : Nat}
    (hb : rt.budget ≤ S) : SegWalk.PlaceValueSpec rt (S + fsz) := by
  intro σ prior lanes cc m0 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  exact (run hp (c := ⟨seqCfg rt, S, σ, prior, lanes, cc, m0⟩) hC hb ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hal,
    fun _ _ => trivial, fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ h => h⟩).mono fun _ h => h.imp_right fun h => ProverX64V3Clmul.Runtime.AllocAbort.of_raw h.2.1 h.2.2.1 h.2.2.2

omit [Host] in
/-- **The linked image aligns `.LCPI195_0` to 32 bytes**: it is one of the alignments of what `leanvm_prover_execute` reads. -/
theorem pool_align [Host] {I : Image} (hI : executeImage.Sub I) (h : LinkOk I) : (addrOf ".LCPI195_0").toNat % 32 = 0 :=
  h.align (".LCPI195_0", 32) (hI.aligns (List.mem_append_right _ (by decide +kernel : (".LCPI195_0", 32) ∈ runAligns)))

/-- **`isa::keccak::place_value` meets `PlaceValueSpec`** in the linked image. -/
theorem placeValue_spec {I : Image} (hI : executeImage.Sub I) (hl : LinkOk I) (hp : Placed code k) {rt : Runtime} (hC : (seqCfg rt).Ok) {S : Nat}
    (hb : rt.budget ≤ S) : SegWalk.PlaceValueSpec rt (S + fsz) :=
  placeValue_of_align (pool_align hI hl) hp hC hb

end

#guard_axioms placeValue_spec

end ProverX64V3Clmul.Execute.PlaceValue
