module

public import ProverX64V3Clmul.Execute.ExecOnce.StreamNames
public import ProverX64V3Clmul.Execute.ExecOnce.Steps4
public import ProverX64V3Clmul.Execute.ExecOnce.Walks5
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a stream's name, from the part's entry to the `Stream`

`Plan::new`'s loop over a part's names loads the entry's `&str` at `nm82` (595: the pointer to ghost
96, the length to ghost 94), hashes and looks it up, and on a miss writes the two words into the new
`Stream`'s first 16 bytes at `c697` (697). `NameG R p n` is what the ghosts carry between: `n` bytes
at `p`, not wrapping, among `R`.

- `nm82_name`: from the part (`PartAt`, `PartNamesIn`; the entry is itself a `StreamNameIn`, by
  `streamNameIn_of_part`) to `NameG` of the two loads;
- `c697_name`: from `NameG` of ghosts 96 and 94 to the new `Stream`'s `StreamNameIn`, on either way
  out (`c697_mem`);
- `strA_eval`, `streamNames_push`: the slot is stream `n`'s, so all `n + 1` streams have their names.

No edge from `nm82` to `c697` changes ghosts 94 and 96 but the ones into `h670`, `h647` and `h662` from
`nm82` (`Walks5`'s `ok_*`), so the steps between carry `NameG` as it is.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun (inRange_addr)

@[expose] public section

/-- **A name in the registers**: `n` bytes at `p`, fewer than `2 ^ 63`, not wrapping, among `R`. -/
def NameG (R : BitVec 64 → Prop) (p n : BitVec 64) : Prop :=
  n.toNat < 2 ^ 63 ∧ NoWrap p n.toNat ∧ ∀ j < n.toNat, R (p + BitVec.ofNat 64 j)

end

public section

section
variable [Kraken.Labels] {R : BitVec 64 → Prop}

/-- **A name loaded** from the first 16 bytes of a region that holds one. -/
theorem nameG_of_in {E : Env} {r : Nat} (h : SegWalk.StreamNameIn R E.mem0 (E.base r)) :
    NameG R (E.load r 0 8) (E.load r 8 8) := by
  obtain ⟨q, sl, hq, hsl, hlt, hnw, hrd⟩ := h
  have e1 : E.load r 0 8 = BitVec.ofNat 64 q := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, BitVec.add_zero, hq.2]
  have e2 : E.load r 8 8 = BitVec.ofNat 64 sl := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hsl.2]
  have hs : (BitVec.ofNat 64 sl).toNat = sl := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold NameG
  rw [e1, e2, hs]
  exact ⟨hlt, hnw, hrd⟩

/-- The new `Stream`'s address: `40` bytes a stream. -/
theorem strA_eval {E : Env} :
    strA.eval E = E.vars 57 + BitVec.ofNat 64 (40 * (E.vars 58).toNat) := by
  simp only [strA, Sym.eval, BinOp.apply, low_W64, ext_W64]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [show ∀ x : Nat, (x + x * 4) * 8 = 40 * x from fun x => by omega]

end

/-- **One more stream**: the first `n` keep their 40 bytes, stream `n` has its name. -/
theorem streamNames_push {R : BitVec 64 → Prop} {d d' : DataMem} {buf : BitVec 64} {n : Nat}
    (h : ∀ i < n, SegWalk.StreamNameIn R d (buf + BitVec.ofNat 64 (40 * i)))
    (hag : ∀ p, InRange buf (40 * n) p → d'.get? p = d.get? p)
    (hn : SegWalk.StreamNameIn R d' (buf + BitVec.ofNat 64 (40 * n))) :
    ∀ i < n + 1, SegWalk.StreamNameIn R d' (buf + BitVec.ofNat 64 (40 * i)) := fun i hi ↦ by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · refine (h i hi).agree fun p hp ↦ hag p ?_
    obtain ⟨j, hj, e⟩ := inRange_addr hp
    rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
  · exact hn

section
variable [Host] {R : BitVec 64 → Prop} {k : Nat} {g : Nat → BitVec 64} {d d' : MachineData}

/-- **The name `nm82` loads** (ghosts 96 and 94 past it): the entry `i` of the part's names, of fewer
than `2 ^ 63` bytes, among `R`. -/
theorem nm82_name {slot : BitVec 64} {h : PartHdr} {part : List (String × Nat) × List Nat × Bool}
    (hp : PartAt d.dmem slot h part) (hn : PartNamesIn R d.dmem h part.1) {i : Nat}
    (hi : i < part.1.length) (hlt : part.1[i].1.utf8ByteSize < 2 ^ 63)
    (h73 : g 73 = h.names.ptr + BitVec.ofNat 64 (24 * i)) :
    NameG R ((nm82.envAt k g d).load 12 0 8) ((nm82.envAt k g d).load 12 8 8) := by
  refine nameG_of_in ?_
  rw [Env.base_eq (show (nm82.envAt k g d).regions[12]? = some (g 73, 24) from rfl), h73]
  exact streamNameIn_of_part hp hn hi hlt (fun _ h ↦ h) fun _ _ _ h ↦ h

/-- **The name `c697` writes**: the new `Stream` (region 12, ghost 140) holds the name of ghosts 96 and
94, in a leaf `S` that writes them (`c697_mem`). -/
theorem c697_name {S : SState} (hm : Match (c697.envAt k g d) S d')
    (h0 : ∀ i < 8, findWrite 12 (0 + i) S.mem = some (.var 96, i))
    (h8 : ∀ i < 8, findWrite 12 (8 + i) S.mem = some (.var 94, i)) (hG : NameG R (g 96) (g 94)) :
    SegWalk.StreamNameIn R d'.dmem (g 140) := by
  have hb : (c697.envAt k g d).regions[12]? = some (g 140, 40) := rfl
  have hx : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ by
    have := x.isLt
    simpa using this
  have w0 : WordAt d'.dmem (g 140) 8 (g 96).toNat := wordAt_bytes (hx _) fun j hj ↦ by
    have h := write_var_byte hm hb (by decide) h0 hj
    rw [Nat.zero_add] at h
    exact h
  have w8 : WordAt d'.dmem (g 140 + 8#64) 8 (g 94).toNat := wordAt_bytes (hx _) fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact write_var_byte hm hb (by decide) h8 hj
  have e : BitVec.ofNat 64 (g 96).toNat = g 96 := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨_, _, w0, w8, hG.1, ?_⟩
  rw [e]
  exact hG.2

#guard_axioms nm82_name
#guard_axioms c697_name

end

end

end ProverX64V3Clmul.Execute.ExecOnce
