module

public import ProverAsm.Runtime.X64.Topology.PathBack.Contract
public import ProverAsm.Runtime.X64.Topology.PathBack.Val

/-!
# What the proofs of the path functions share

On `PathBack.Frame` (a function's frame and its walks) and `PathBack.Val` (the values of conditions):

- `lo_merge`, `lo_and`, `lo_or`: the low byte of an operation on bytes; `put`, `leaf_word`: a word that a walk writes,
  or does not.
- `PathOrd` under the steps of a path iterator: the bytes `/` and `.` (`Junk`) taken off a path lose nothing.
-/

namespace ProverAsm.Runtime.Topo.PathFwd

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverAsm.Runtime.Topo.PathBack

@[expose] public section

/-- The first `k` bytes from `p` are `/` or `.`. -/
def Junk (d : DataMem) (p : BitVec 64) (k : Nat) : Prop := ∀ j < k, bts d p j = 47 ∨ bts d p j = 46

end

public section

/-! ## Numbers -/

theorem ofNat_num (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem word_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 :=
  h.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow d a 8) (by decide)

/-- A word's number, by one memory. -/
theorem word_uniq {d : DataMem} {a : BitVec 64} {n v w : Nat} (h : WordAt d a n v) (h' : WordAt d a n w) : v = w :=
  h.2.symm.trans h'.2

theorem bts_word {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 1 v) : bt d a = v := by
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have h1 := h.1 0 (by omega)
  rw [h0] at h1
  exact word_uniq (wordAt_byte h1) h

theorem bts_add {d : DataMem} {p : BitVec 64} {i j : Nat} : bts d (p + BitVec.ofNat 64 i) j = bts d p (i + j) := by
  unfold bts
  rw [addr_add]

/-- An alias at offset `0`. -/
theorem add_zero_int (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  rw [show BitVec.ofInt 64 0 = 0#64 from by decide, BitVec.add_zero]

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env} {a b : Sym} {c x y : Nat}

theorem nott {q : SBool} (h : (SBool.not q).eval env = true) : q.eval env = false := by
  have h' : (!q.eval env) = true := h
  simpa using h'

theorem notf {q : SBool} (h : (SBool.not q).eval env = false) : q.eval env = true := by
  have h' : (!q.eval env) = false := h
  simpa using h'

/-- A byte merged in is the low byte. -/
theorem lo_merge : ((Sym.bin .merge .W8 a b).eval env).toNat % 2 ^ 8 = (b.eval env).toNat % 2 ^ 8 := by
  have h := congrArg BitVec.toNat (low_merge (a.eval env) (b.eval env))
  rw [toNat_low, toNat_low] at h
  exact h

theorem lo_and : ((Sym.bin .and .W8 a a).eval env).toNat % 2 ^ 8 = (a.eval env).toNat % 2 ^ 8 := by
  have h := congrArg BitVec.toNat (low_and (a.eval env) (a.eval env))
  rw [BitVec.and_self, toNat_low, toNat_low] at h
  exact h

theorem lo_or : ((Sym.bin .or .W8 a b).eval env).toNat % 2 ^ 8 =
    (a.eval env).toNat % 2 ^ 8 ||| (b.eval env).toNat % 2 ^ 8 := by
  have h := congrArg BitVec.toNat (low_or (a.eval env) (b.eval env))
  rw [BitVec.toNat_or, toNat_low, toNat_low, toNat_low] at h
  exact h

/-- The byte a truncated register stores. -/
theorem trunc_lo : ((Sym.un .trunc .W8 a).eval env).toNat = (a.eval env).toNat % 2 ^ 8 := by
  show (ext .W8 (low .W8 (a.eval env))).toNat = _
  rw [toNat_ext, toNat_low]

/-- A 32-bit move keeps the low byte. -/
theorem lo_trunc32 : ((Sym.un .trunc .W32 a).eval env).toNat % 2 ^ 8 = (a.eval env).toNat % 2 ^ 8 := by
  show (ext .W32 (low .W32 (a.eval env))).toNat % 2 ^ 8 = _
  rw [toNat_ext, toNat_low]
  exact Nat.mod_mod_of_dvd _ (by decide)

theorem lit_lo (h : c < 2 ^ 8) : ((Sym.lit c).eval env).toNat % 2 ^ 8 = c := by
  rw [lit_toNat (Nat.lt_trans h (by decide)), Nat.mod_eq_of_lt h]

/-- A byte compared with a constant. -/
theorem byte_eq (h : (a.eval env).toNat % 2 ^ 8 = x) (hc : c < 2 ^ 8) :
    (SBool.cmp .eq .W8 a (.lit c)).eval env = decide (x = c) := eq_val (w := .W8) h (lit_lo hc)

/-- A register tested for zero. -/
theorem zero64 (h : (a.eval env).toNat = x) :
    (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval env = decide (x = 0) :=
  eq_val (w64 (and_self_toNat h)) (w64 (lit_toNat (by decide)))

/-- A pointer advanced. -/
theorem ptr_add {p : BitVec 64} {s : Nat} (h : a.eval env = p + BitVec.ofNat 64 s) (h' : (b.eval env).toNat = x) :
    (Sym.bin .add .W64 a b).eval env = p + BitVec.ofNat 64 (s + x) := by
  rw [add64, h, eq_ofNat h', addr_add]

/-- A pointer advanced, the number first. -/
theorem ptr_add' {p : BitVec 64} {s : Nat} (h : a.eval env = p + BitVec.ofNat 64 s) (h' : (b.eval env).toNat = x) :
    (Sym.bin .add .W64 b a).eval env = p + BitVec.ofNat 64 (s + x) := by
  rw [add64, h, eq_ofNat h', BitVec.add_comm, addr_add]

end

/-- An alias of a region's start. -/
theorem alias_at [Kraken.Labels] {E : Env} {m : MachineData} {regs : List (BitVec 64 × Nat)} (hE : EnvOf E m regs)
    {r sz : Nat} {b : BitVec 64} (hr : regs[r]? = some (b, sz)) {x : Sym} (h : x.eval E = b) :
    x.eval E = E.base r + BitVec.ofInt 64 0 := by
  rw [hE.base hr, add_zero_int]
  exact h

/-! ## Words at a leaf -/

section
variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} {r o n sz v : Nat} {b : BitVec 64}

/-- **A word that a walk does not write.** -/
theorem leaf_word (hm : Match env S m) (hb : env.regions[r]? = some (b, sz)) (ho : o + n ≤ sz)
    (h : firstOverlap r o n S.mem = none) (hw : WordAt env.mem0 (b + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    rw [addr_add, hm.mem r b sz hb (o + i) (by omega)]
    unfold memByte
    rw [findWrite_none h (by omega) (by omega)]

/-- `leaf_word` at a region's start. -/
theorem leaf_word0 (hm : Match env S m) (hb : env.regions[r]? = some (b, sz)) (ho : n ≤ sz)
    (h : firstOverlap r 0 n S.mem = none) (hw : WordAt env.mem0 b n v) : WordAt m.dmem b n v := by
  have h0 : b + BitVec.ofNat 64 0 = b := BitVec.add_zero b
  have := leaf_word hm hb (o := 0) (by omega) h (by rw [h0]; exact hw)
  rwa [h0] at this

/-- **A word that a walk writes**, by its number. -/
theorem put (hm : Match env S m) (hb : env.regions[r]? = some (b, sz)) (ho : o + n ≤ sz) {x : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (x, i)) (hx : (x.eval env).toNat = v) (hv : v < 256 ^ n) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n v := by
  subst hx
  exact word_written hm hb ho hw hv

/-- `put` at a region's start. -/
theorem put0 (hm : Match env S m) (hb : env.regions[r]? = some (b, sz)) (ho : n ≤ sz) {x : Sym}
    (hw : ∀ i < n, findWrite r (0 + i) S.mem = some (x, i)) (hx : (x.eval env).toNat = v) (hv : v < 256 ^ n) :
    WordAt m.dmem b n v := by
  have h0 : b + BitVec.ofNat 64 0 = b := BitVec.add_zero b
  have := put hm hb (o := 0) (by omega) hw hx hv
  rwa [h0] at this

end

/-! ## Paths -/

section
variable {d d' : DataMem} {p : BitVec 64} {n k i : Nat}

theorem not_ord_zero : ¬ PathOrd d p 0 := fun ⟨_, hj, _⟩ ↦ absurd hj (Nat.not_lt_zero _)

/-- Without its first bytes, all `/` or `.`. -/
theorem ord_drop (h : PathOrd d p n) (hj : Junk d p k) : PathOrd d (p + BitVec.ofNat 64 k) (n - k) := by
  obtain ⟨j, hj', h1, h2⟩ := h
  have hk : k ≤ j := Classical.byContradiction fun hc ↦ (hj j (by omega)).elim h1 h2
  refine ⟨j - k, by omega, ?_⟩
  rw [addr_add, show k + (j - k) = j by omega]
  exact ⟨h1, h2⟩

/-- **Cut at a component**: the first `i` bytes, or what follows them and the `/` after them if there is one. -/
theorem ord_cut (h : PathOrd d p n) {e : Nat} (he : e ≤ 1) (hs : e = 1 → bts d p i = 47) :
    PathOrd d p i ∨ PathOrd d (p + BitVec.ofNat 64 (i + e)) (n - (i + e)) := by
  obtain ⟨j, hj, h1, h2⟩ := h
  by_cases hji : j < i
  · exact .inl ⟨j, hji, h1, h2⟩
  · have : i + e ≤ j := by
      by_cases h0 : e = 1 ∧ j = i
      · exact absurd (hs h0.1) (h0.2 ▸ h1)
      · omega
    refine .inr ⟨j - (i + e), by omega, ?_⟩
    rw [addr_add, show i + e + (j - (i + e)) = j by omega]
    exact ⟨h1, h2⟩

/-- A part of a path. -/
theorem ord_part {o : Nat} (h : PathOrd d (p + BitVec.ofNat 64 o) k) (hk : o + k ≤ n) : PathOrd d p n := by
  obtain ⟨j, hj, h1⟩ := h
  rw [addr_add] at h1
  exact ⟨o + j, by omega, h1⟩

/-- The same bytes elsewhere, or in another memory. -/
theorem ord_congr {q : BitVec 64} (h : PathOrd d p n)
    (he : ∀ j < n, bts d' q j = bts d p j) : PathOrd d' q n := by
  obtain ⟨j, hj, h1, h2⟩ := h
  exact ⟨j, hj, fun h ↦ h1 ((he j hj).symm.trans h), fun h ↦ h2 ((he j hj).symm.trans h)⟩

end

/-! ## Walks -/

theorem allOf_append {α : Type} {P : α → Prop} : ∀ {l l' : List α}, AllOf P l → AllOf P l' → AllOf P (l ++ l')
  | [], _, _, h => h
  | _ :: _, _, h, h' => ⟨h.1, allOf_append h.2 h'⟩

end

end ProverAsm.Runtime.Topo.PathFwd
