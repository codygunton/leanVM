module

public import ProverAsm.Commit.X64.Mem
public import Elf.X64.Sym.Run

/-!
# A word in memory, by its bytes

`Wd d a v`: the word `v` at `a` in `d`, as a cut's words state it. It stays where the bytes do (`Wd.mono`), and a
walk's load of it is `v` (`load_of_wd`).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **The word `v` at `a`.** -/
def Wd (d : DataMem) (a v : BitVec 64) : Prop := ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i)

end

public section

theorem Wd.mapped {d : DataMem} {a v : BitVec 64} (h : Wd d a v) : Mapped d a 8 := fun i hi ↦ by
  rw [h i hi]; rfl

/-- A word off the bytes that change. -/
theorem Wd.mono {d d' : DataMem} {a v : BitVec 64} (h : Wd d a v) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hw : ∀ i < 8, ¬ W (a + BitVec.ofNat 64 i)) : Wd d' a v := fun i hi ↦ by rw [hs _ (hw i hi)]; exact h i hi

/-- A walk's load of a word. -/
theorem load_of_wd [Kraken.Labels] {env : Env} {r o : Nat} {v : BitVec 64}
    (h : Wd env.mem0 (env.base r + BitVec.ofNat 64 o) v) : env.load r o 8 = v := by
  unfold Env.load
  rw [show (List.range 8).map (fun i ↦ (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0) =
      (List.range 8).map (byteOf v) from List.map_congr_left fun i hi ↦ by
    rw [← NativeRustcX64.Sym.addr_add, h i (List.mem_range.mp hi)]; rfl]
  have := ofBytes_byteOf v 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt v.isLt]

end

end ProverX64V3Clmul.Ntt.Gathered
