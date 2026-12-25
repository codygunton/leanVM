module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Step
public import ProverX64V3Clmul.Pool.Basic
public import ProverAsm.Runtime.Bytes

/-!
# `next` (x86-64): what the steps share

- `wordAt_of_bytes`, `At2.word`, `load_wordAt`: a cut's known words in memory, a load of a word;
- `leaf_get`, `hole_leaf`: memory after a leaf outside its writes, the hole kept;
- `cap_alias`: the captures' aliases at a cut;
- `PhA.leaf`: a leaf that writes only the frame and the iterator keeps `PhA`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit (RtNow Heapish Clean Within)

public section

/-! ## Words -/

/-- Eight bytes, the bytes of `x`, are the word `x`. -/
theorem wordAt_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i)) : WordAt d a 8 x.toNat :=
  ProverAsm.Runtime.wordAt_of_digits x.isLt fun i hi => by
    rw [h i hi]
    unfold Sym.byteOf
    rw [Nat.pow_mul]

/-- The bytes of a word. -/
theorem bytes_of_wordAt {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := fun i hi => by
  rw [ProverAsm.Runtime.WordAt.byte h hi]
  unfold Sym.byteOf
  rw [Nat.pow_mul]

/-- A word of `n` bytes at `a` is a word at `a`'s offset `0`. -/
theorem wordAt_zero {d : DataMem} {a : BitVec 64} {n v : Nat} :
    WordAt d (a + BitVec.ofNat 64 0) n v ↔ WordAt d a n v := by
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]

section
variable [Kraken.Labels]

/-- **A load of a word** memory holds. -/
theorem load_wordAt {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2]

/-- A load of a word `x`. -/
theorem load_wordAt' {env : Env} {r off : Nat} {x : BitVec 64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 x.toNat) : env.load r off 8 = x := by
  rw [load_wordAt h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Kraken.Labels] in
/-- A region's base. -/
theorem base_of {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (h : env.regions[r]? = some (b, n)) :
    env.base r = b := Env.base_eq h

end

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A known word of a cut** at its state. -/
theorem At2.word (hA : At2 k m0 fsz Out H B P g st) {w : Write} (hw : w ∈ B.words) (h8 : w.n = 8) :
    WordAt st.data.dmem ((B.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8
      (w.v.eval (B.envAt k g st.data)).toNat :=
  wordAt_of_bytes fun i hi => by
    rw [addr_add]
    exact hA.m.known w hw i (by rw [h8]; exact hi)

/-- **A known byte of a cut** at its state. -/
theorem At2.byte (hA : At2 k m0 fsz Out H B P g st) {w : Write} (hw : w ∈ B.words) {i : Nat}
    (hi : i < w.n) :
    st.data.dmem.get? ((B.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (B.envAt k g st.data)) i) :=
  hA.m.known w hw i hi

end

/-! ## Leaves -/

section
variable [Kraken.Labels]

/-- **Memory after a leaf** outside its writes' ranges. -/
theorem leaf_get {env : Env} {S : SState} {d' : MachineData} (hm : Match env S d') (hwf : env.WFRo)
    {lim : List (Nat × Nat × Nat)} (hW : writesWithin S lim = true) {a : BitVec 64}
    (ha : ¬ InLim env lim a) : d'.dmem.get? a = env.mem0.get? a :=
  hm.sameOutside_within hwf hW a ha

/-- **The hole kept by a leaf** whose ranges lie in their regions. -/
theorem hole_leaf {m0 : MachineData} {env : Env} (h : HoleKept m0 { m0 with dmem := env.mem0 })
    {S : SState} {d' : MachineData} (hm : Match env S d') (hwf : env.WFRo)
    {lim : List (Nat × Nat × Nat)} (hW : writesWithin S lim = true)
    (hsz : ∀ q ∈ lim, ∀ b n, env.regions[q.1]? = some (b, n) → q.2.2 ≤ n) : HoleKept m0 d' := by
  intro p hp hn
  have h0 : (env.mem0.get? p).isNone := h p hp hn
  by_cases hin : InLim env lim p
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
    have hle := hsz q hq b sz hb
    have hnw := hwf.noWrap q.1 b sz hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := p) (n := sz) (by omega) (by omega)
    have := hwf.mapped q.1 b sz hb i hi
    rw [Option.isNone_iff_eq_none.mp h0] at this
    cases this
  · rw [leaf_get hm hwf hW hin]
    exact h0

end

/-! ## The captures' aliases -/

section
variable [Kraken.Labels] {c : NC}

/-- **The captures' aliases** at a cut whose regions are the base ones first. -/
theorem cap_alias {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (hb : BaseG c g) {env : Env} (henv : env.regions = B.regions g)
    (hvars : env.vars = g) :
    ∀ q ∈ capAliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hr : env.regions = baseList c ++ more.map fun p => (g p.1, p.2) := by
    rw [henv, cut_regions hrs hb]
  intro q hq
  simp only [capAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show env.vars 22 = env.base 4 + BitVec.ofInt 64 0
    rw [hvars, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, Env.base, hr, hb.g22]
    rfl
  · show env.vars 23 = env.base 5 + BitVec.ofInt 64 0
    rw [hvars, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, Env.base, hr, hb.g23]
    rfl
  · show env.vars 24 = env.base 6 + BitVec.ofInt 64 0
    rw [hvars, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, Env.base, hr, hb.g24]
    rfl

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
