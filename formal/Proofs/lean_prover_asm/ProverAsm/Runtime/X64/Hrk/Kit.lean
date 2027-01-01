module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Word
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.At

/-!
# Calls of the C library: the caller's state, its bytes, and walks between two calls

`CallPre`: the state at a call. `CallerBytes`: bytes that are the caller's. `scratchRet_down`: the stack of a call lies
in its caller's.

`wfRo_split`: the environment of a walk whose regions are the written ones, pairwise apart, then the read-only
ones, apart from those. `walk_run`: a walk's leaves with what each keeps of memory.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome isNone_of_kept)

@[expose] public section

/-- The state at a call of the C library: the runtime's precondition, RSP `8` modulo `16` and the direction flag
clear (System V). -/
def CallPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8

/-- The `n` bytes from `a` are the caller's data memory: not wrapping around, none of them the runtime's or on the
call's stack. -/
def CallerBytes (σ : RtState) (S : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧
    ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (a + BitVec.ofNat 64 i)

end

public section

/-! ## Bytes -/

/-- A byte of a range is an offset in it. -/
theorem inRange_off {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ i < n, p = a + BitVec.ofNat 64 i :=
  ⟨(p - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- The `i`th byte of a range that does not wrap around is in it. -/
theorem inRange_at {a : BitVec 64} {n i : Nat} (hn : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at hn
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- Two ranges with no byte in common are apart. -/
theorem apart_of_off {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h : ∀ i < n, ¬ InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  by_cases hle : a.toNat ≤ b.toNat
  · refine h (b.toNat - a.toNat) (by omega) ?_
    rw [Sym.inRange_iff hb, toNat_add_of_lt (by omega)]
    omega
  · refine h 0 hn ?_
    rw [Sym.inRange_iff hb, toNat_add_of_lt (by omega)]
    omega

/-- A byte of a range is not in a range apart from it. -/
theorem not_inRange_of_apart {a b p : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (h : Apart a n b k) (hp : InRange a n p) : ¬ InRange b k p := fun hq ↦ by
  rw [Sym.inRange_iff ha] at hp
  rw [Sym.inRange_iff hb] at hq
  unfold Apart at h
  omega

/-- The `n` bytes from `a`, read as `wordOf` reads them, are their little-endian number. -/
private theorem wordOf_eq_ofBytes (d : DataMem) (a : BitVec 64) (n : Nat) :
    wordOf d a n = Nat.ofBytes ((List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : wordOf d a n = ((List.range n).map fun i ↦
        ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum := rfl
    rw [wordOf, List.range_succ, List.map_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [natOfBytes_append_single, List.length_map, List.length_range, ← hw, ih, Nat.mul_comm]

/-- A load of a word of the environment's memory. -/
theorem load_word {env : Env} {r off n v : Nat} {a : BitVec 64} (ha : env.base r + BitVec.ofNat 64 off = a)
    (h : WordAt env.mem0 a n v) : env.load r off n = BitVec.ofNat 64 v := by
  rw [← h.2, ← ha, Env.load, ofBytes_natCast, BitVec.ofInt_natCast, wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- A symbolic load's value. -/
theorem load_eval [Kraken.Labels] {env : Env} {r off n v : Nat} {a : BitVec 64}
    (ha : env.base r + BitVec.ofNat 64 off = a) (h : WordAt env.mem0 a n v) :
    (Sym.load r off n).eval env = BitVec.ofNat 64 v := by
  simp only [Sym.eval]
  exact load_word ha h

/-- A symbolic load of a saved register. -/
theorem load_reg [Kraken.Labels] {env : Env} {r off : Nat} {a x : BitVec 64}
    (ha : env.base r + BitVec.ofNat 64 off = a) (h : WordAt env.mem0 a 8 x.toNat) :
    (Sym.load r off 8).eval env = x := by
  rw [load_eval ha h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A register the return pops: its load's value. -/
theorem popped [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {l : List (Reg64 × Nat)} (hl : AllOf (fun q ↦ S.reg q.1 = some (.load 0 q.2 8)) l) {f : Reg64 → BitVec 64}
    (h : ∀ q ∈ l, (Sym.load 0 q.2 8).eval env = f q.1) : ∀ q ∈ l, m.regs.get64 q.1 = f q.1 := fun q hq ↦ by
  have h1 : S.reg q.1 = some (.load 0 q.2 8) :=
    mem_of_allOf (P := fun q : Reg64 × Nat ↦ S.reg q.1 = some (.load 0 q.2 8)) hl hq
  rw [hm.regs q.1 _ h1]
  exact h q hq

/-- A word holds its number. -/
theorem wordAt_self {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) : WordAt d a n (wordOf d a n) :=
  ⟨h, rfl⟩

/-- A word of a changed memory, from a write's bytes. -/
theorem wordAt_of_bytes {d : DataMem} {a x : BitVec 64} {n : Nat} (hn : x.toNat < 256 ^ n)
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : WordAt d a n x.toNat :=
  wordAt_of_digits hn fun i hi ↦ by rw [h i hi, byteOf, Nat.pow_mul]

/-- The bytes of a word, as a walk's state names them. -/
theorem _root_.ProverAsm.Runtime.WordAt.bytes {d : DataMem} {b x : BitVec 64} {o n : Nat}
    (h : WordAt d (b + BitVec.ofNat 64 o) n x.toNat) :
    ∀ i < n, d.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf x i) := fun i hi ↦ by
  rw [← addr_add, h.byte hi, byteOf, Nat.pow_mul]

/-- The word a walk leaves where it wrote `v`. -/
theorem word_written [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o n : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i)) (hv : (v.eval env).toNat < 256 ^ n) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n (v.eval env).toNat :=
  wordAt_of_bytes hv fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simpa only [List.getElem_map, List.getElem_range] using this

/-- A word that a write misses. -/
theorem _root_.ProverAsm.Runtime.WordAt.of_off {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {n v : Nat}
    (h : WordAt d a n v)
    (hs : SameOutside d d' R) (hR : ∀ i < n, ¬ R (a + BitVec.ofNat 64 i)) : WordAt d' a n v :=
  h.of_agree fun i hi ↦ hs _ (hR i hi)

/-- The stack of a state whose RSP is `j` bytes lower lies in the entry's. -/
theorem scratchRet_down {m0 m : MachineData} {S j S' : Nat} (h0 : StackOk m0 S) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j)
    (hj : j + S' ≤ S) {p : BitVec 64} (hp : scratchRet m S' p) : scratchRet m0 S p := by
  have h1 := h0.1
  have h2 := h0.2.1
  have hn : (rspOf m).toNat = (rspOf m0).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  rw [scratchRet_iff (by omega) (by omega), hn] at hp
  rw [scratchRet_iff h1 h2]
  omega

/-! ## Walks -/

/-- **The environment of a walk**: its regions are the written ones `Ws`, pairwise apart, then the read-only ones
`Rs`, each apart from those. -/
theorem wfRo_split {env : Env} (Ws Rs : List (BitVec 64 × Nat)) (hr : env.regions = Ws ++ Rs)
    (hro : env.roRegions = List.range' Ws.length Rs.length)
    (hm : ∀ r ∈ Ws ++ Rs, Mapped env.mem0 r.1 r.2 ∧ NoWrap r.1 r.2)
    (hw : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hwr : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2) :
    env.WFRo where
  noWrap r b n hb := (hm (b, n) (hr ▸ List.mem_of_getElem? hb)).2
  mapped r b n hb := (hm (b, n) (hr ▸ List.mem_of_getElem? hb)).1
  disjointOf r r' b b' n n' hr1 hne hb hb' := by
    rw [hr] at hb hb'
    have hlt : r < Ws.length := by
      refine Classical.byContradiction fun hc ↦ hr1 ?_
      obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hb
      rw [List.length_append] at h
      rw [hro, List.mem_range'_1]
      omega
    rw [List.getElem?_append_left hlt] at hb
    obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hb
    by_cases hlt' : r' < Ws.length
    · rw [List.getElem?_append_left hlt'] at hb'
      obtain ⟨_, he'⟩ := List.getElem?_eq_some_iff.mp hb'
      rw [List.pairwise_iff_getElem] at hw
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hw r r' hlt hlt' h
        rw [he, he'] at this
        exact this
      · have := hw r' r hlt' hlt h
        rw [he, he'] at this
        exact this.symm
    · rw [List.getElem?_append_right (by omega)] at hb'
      exact hwr _ (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hb')

/-- **A walk's leaves**, with what each keeps of memory: the mapped bytes, and every byte outside the ranges `lim`
of the walk's regions. -/
theorem walk_run [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat}
    {S : SState} {lv : List Leaf} (hp : NativeRustcX64.Placed code k) (hw : run code jt cuts i S = some lv) {env : Env}
    (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) (lim : List (Nat × Nat × Nat))
    (hlim : ∀ lf ∈ lv, writesWithin lf.S lim = true) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Kept env.mem0 st'.data.dmem →
      SameOutside env.mem0 st'.data.dmem (InLim env lim) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  walk_cases hp hw hwf hret hpc hm fun lf hlf st' h ↦
    cont lf hlf st' h (h.1.kept_ro hwf) (h.1.sameOutside_within hwf (hlim lf hlf))

end

end ProverAsm.Runtime.Hrk
