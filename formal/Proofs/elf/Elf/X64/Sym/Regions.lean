module

public import Elf.X64.Sym.Access

/-!
# A walk's footprint from its regions

A walk's access lemmas (`run_reachesAcc`, `walk_thenAcc`, `walk_casesRoB`, ...) ask `hRd`: every byte of every region of
the environment is in `Rd`, and `hWr`: every byte of every writable region, but its read-only bytes, is in `Wr`. A local
environment lists its regions (`Env.ofMachine m [(b₀, n₀), (b₁, n₁), …]`, some of them read-only). These turn a
statement about each listed region as a range (`InRange b n`) into those hypotheses, so a site's discharge is one line
per region:

- `Env.rd_of_ranges`: each region's range is in `Rd`;
- `Env.wr_of_ranges`: each writable region's range is in `Wr` (for the `RoB` form, whatever the read-only bytes);
- `Env.wr_of_ranges'`: the plain form, for `walk_thenAcc` and the like.
A walk that splits a region by read-only bytes (`walk_thenRoB`) states `hWr` of the bytes outside them directly.
-/

namespace NativeRustcX64.Sym

@[expose] public section

variable {env : Env} {Rd Wr : BitVec 64 → Prop}

/-- The byte `i` of a range from `b` is in it. -/
theorem inRange_ofNat {b : BitVec 64} {n i : Nat} (h : i < n) : InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- **`hRd` from the regions as ranges**: each region of `env`, as a range, is in `Rd`. -/
theorem Env.rd_of_ranges (h : ∀ x ∈ env.regions, ∀ q, InRange x.1 x.2 q → Rd q) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n, Rd (b + BitVec.ofNat 64 i) :=
  fun _ _ _ hb _ hi ↦ h _ (List.mem_of_getElem? hb) _ (inRange_ofNat hi)

/-- **`hWr` from the regions as ranges**: each writable region of `env`, as a range, is in `Wr`. -/
theorem Env.wr_of_ranges' (h : ∀ r x, env.regions[r]? = some x → r ∉ env.roRegions → ∀ q, InRange x.1 x.2 q → Wr q) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n,
      Wr (b + BitVec.ofNat 64 i) :=
  fun r _ _ hb hro _ hi ↦ h r _ hb hro _ (inRange_ofNat hi)

/-- **`hWr` of the `RoB` form from the regions as ranges**: `Env.wr_of_ranges'`, whatever the read-only bytes. -/
theorem Env.wr_of_ranges (h : ∀ r x, env.regions[r]? = some x → r ∉ env.roRegions → ∀ q, InRange x.1 x.2 q → Wr q) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n,
      ¬ env.RoB r i → Wr (b + BitVec.ofNat 64 i) :=
  fun r b n hb hro i hi _ ↦ Env.wr_of_ranges' h r b n hb hro i hi

end

end NativeRustcX64.Sym
