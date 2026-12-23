module

public import ProverX64V3Clmul.Shim.Start.PhaseB
public import ProverX64V3Clmul.Shim.Start.KitB
public import ProverX64V3Clmul.Shim.Start.Calls
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.EntryCuts

/-!
# `start`'s phase B: the names' walks and their proofs

The walks of phase B (`Shim/Start/EntryCuts.lean`'s cuts `a39`, `fgR`, `x43`, `l44`, `u8R`) and
their steps:

- `stepB39`: no name, to `c56` (the bytes' count `0` with no name, its other side dead); else
  `finish_grow` (`FgSpecL`) to `fgR`;
- `stepFgR`: the error to `retS` (`ALLOC_FAILED`), the block to `x43`;
- `stepX43`: the buffer's pointer, stored in two halves, a word, to `l44`;
- `stepL44`: name `j`'s byte count, within the bytes left (its other side dead), `from_utf8` to
  `u8R`;
- `stepU8R`: `from_utf8`'s `Ok` (its error dead), room for the name (`grow_one` dead), the `&str`
  stored, to `l44`, or past the last name, every byte used (its other side dead), to `c56`.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

sym_walk wB39 := run code jt cutsB a39.i a39.S
sym_walk wFgR := run code jt cutsB fgR.i fgR.S
sym_walk wX43 := run code jt cutsB x43.i (x43.S.withKnownBytes 0 (slot 104) 8 (.var 31))
sym_walk wL44 := run code jt cutsB l44.i l44.S
sym_walk wU8R := run code jt cutsB u8R.i u8R.S

/-- The names' `Vec` with no name: capacity `0`, the dangling `8`, length `0`. -/
def σZ : List (Nat × Sym) := [(30, .lit 0), (31, .lit 8), (32, .lit 0)]

section
variable [Host] {c : SC}

/-- The names' count's ghost. -/
theorem g108 {g : Nat → BitVec 64} (hg : GA c 8 8 g) :
    g 108 = BitVec.ofNat 64 c.A.names.length := hg.1 4 (by decide)

/-- The names' bytes' count's ghost. -/
theorem g106 {g : Nat → BitVec 64} (hg : GA c 8 8 g) : g 106 = BitVec.ofNat 64 c.tot :=
  hg.1 3 (by decide)

theorem names_nil_iff (h : SHyp c) {g : Nat → BitVec 64} (hg : GA c 8 8 g) :
    g 108 = 0#64 ↔ c.A.names = [] := by
  rw [g108 hg, ofNat_eq0_iff (cnt_lt h (j := 4) (by decide)), List.length_eq_zero_iff]

theorem tot_nil {c : SC} (hn : c.A.names = []) : c.tot = 0 := by
  unfold SC.tot
  rw [hn]
  rfl

/-- `GA` at a leaf's ghosts, its substitution leaving ghosts `100` to `115` alone. -/
theorem ga_keep {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g)
    (hσ : ∀ j, 100 ≤ j → j < 116 → σ.lookup j = none) (hg : GA c 8 8 g) : GA c 8 8 (gOf σ env) :=
  ⟨fun j hj ↦ by rw [gOfN (hσ _ (by omega) (by omega)), henv]; exact hg.1 j hj,
    fun j hj ↦ by rw [gOfN (hσ _ (by omega) (by omega)), henv]; exact hg.2 j hj⟩

/-! ## From `a39` -/

/-- **`a39`'s walk**: no name, to `c56`; else `finish_grow`, to `fgR`. -/
theorem stepB39 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kC : ∀ g s, AtS c c56 (PC56 c) g s → Eventually (step1 Host.exe) Q s)
    (kF : ∀ g s, AtS c fgR (PFgR c) g s → Eventually (step1 Host.exe) Q s)
    (hfg : FgSpecL ProverAsm.Runtime.X64.GrowOneCopies.pinFgSym c.rt c.S 16) :
    ∀ g s, AtS c a39 (PA c 8 8) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : a39.rs.take 6 = baseRs := rfl
  have henv : (a39.envAt c.k g s.data).vars = g := rfl
  obtain ⟨hb, hg⟩ := hA.p
  refine At2.walk hp hA wB39 ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · sorry
  · -- No name, no byte: to `c56`.
    have hn : c.A.names = [] :=
      (names_nil_iff h hg).mp ((cnd0n hc.2.1).mpr rfl)
    refine kC _ s1 (edge_step h hrs hA hb hm hpc (B := c56) (σs := σZ) (p := 6) (lim := dirty0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hb1 _ ↦ ?_)
    have h30 : gOf σZ (a39.envAt c.k g s.data) 30 = 0#64 := rfl
    have h31 : gOf σZ (a39.envAt c.k g s.data) 31 = 8#64 := rfl
    have h32 : gOf σZ (a39.envAt c.k g s.data) 32 = 0#64 := rfl
    refine ⟨by rw [h30]; exact hb1, ?_, ga_keep henv (fun j h1 h2 ↦ by
      interval_cases j <;> rfl) hg⟩
    rw [hn, h30, h31, h32]
    exact ⟨rfl, rfl, Nat.le_refl _, by decide, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  · -- No name and a byte: dead.
    exfalso
    have hn : c.A.names = [] := (names_nil_iff h hg).mp ((cnd0n hc.2.1).mpr rfl)
    have h0 : g 106 = 0#64 := by rw [g106 hg, tot_nil hn]; rfl
    exact absurd ((cnd0 hc.1).mp h0) (by decide)

end

end

end ProverX64V3Clmul.Shim.Start
