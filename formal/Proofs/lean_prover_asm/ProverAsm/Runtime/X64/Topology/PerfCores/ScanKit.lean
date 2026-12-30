module

public import Elf.X64.Sym
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Run

/-!
# Loops that only read (x86-64)

`perf_cores` looks for a byte in a slice in a dozen inlined loops. They write no memory and call nothing. A walk of
one runs in an environment whose regions are all read-only (`roE`), one region for each access, placed by an alias at
the address the code computes. So a walk needs of memory only that the bytes it reads are mapped (`Rd`), and leaves it
as it is (`ro_walk`). What the bytes are does not matter to where the walk goes.

`Kp cl m0 m`: from `m0` to `m` memory, the direction flag and the registers outside `cl` are the same.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The `n` bytes from `a` are data memory that does not wrap around. -/
def Rd (d : DataMem) (a : BitVec 64) (n : Nat) : Prop := Mapped d a n ∧ NoWrap a n

/-- The state of a walk that only reads: the regions `sizes`, all read-only; the vector registers `vs` as they are. -/
def roS (sizes : List Nat) (labels : List (Label × Nat)) (bounds : List (Sym × Nat))
    (aliases : List (Sym × Nat × Int)) (vs : List RegMm) : SState :=
  { init sizes [] labels bounds aliases with
    roRegions := List.range sizes.length, vregs := vs.map fun r ↦ (r, mkLanes 8 (Sym.vreg r)) }

/-- Its environment from `m`, the regions at `rg`. -/
def roE (m : MachineData) (rg : List (BitVec 64 × Nat)) : Env :=
  { Env.ofMachine m rg (fun _ ↦ 0) 0 with roRegions := List.range rg.length }

/-- Every leaf only read: no write, and it stops at a cut. -/
def roOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.S.mem.isEmpty && match lf.stop with | .at _ => true | _ => false

/-- The registers of `S` outside `cl` are as they were. -/
def keepsR (cl : List Reg64) (S : SState) : Bool := allRegs.all fun r ↦ cl.contains r || S.reg r == some (.reg r)

/-- **What a stretch that only reads keeps**, the registers it changes in `cl`. -/
structure Kp (cl : List Reg64) (m0 m : MachineData) : Prop where
  mem : m.dmem = m0.dmem
  df : m.df = m0.df
  regs : ∀ r, cl.contains r = false → reg m r = reg m0 r

end

public section

theorem Kp.refl {cl : List Reg64} (m : MachineData) : Kp cl m m := ⟨rfl, rfl, fun _ _ ↦ rfl⟩

theorem Kp.trans {cl : List Reg64} {m0 m1 m2 : MachineData} (h : Kp cl m0 m1) (h' : Kp cl m1 m2) : Kp cl m0 m2 :=
  ⟨h'.mem.trans h.mem, h'.df.trans h.df, fun r hr ↦ (h'.regs r hr).trans (h.regs r hr)⟩

theorem Rd.sub {d : DataMem} {a : BitVec 64} {n o k : Nat} (h : Rd d a n) (hk : o + k ≤ n) (ho : o < 2 ^ 64) :
    Rd d (a + BitVec.ofNat 64 o) k := by
  obtain ⟨h1, h2⟩ := h
  unfold NoWrap at h2
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have := h1 (o + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · unfold NoWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
    have := Nat.mod_le (a.toNat + o) (2 ^ 64)
    omega

/-- A piece of a readable range, at an address given by its number. -/
theorem Rd.at {d : DataMem} {a p : BitVec 64} {n o k : Nat} (h : Rd d a n) (hp : p.toNat = a.toNat + o)
    (hk : o + k ≤ n) : Rd d p k := by
  have ho : o < 2 ^ 64 := by have := p.isLt; omega
  have e : p = a + BitVec.ofNat 64 o := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho, ← hp, Nat.mod_eq_of_lt p.isLt]
  rw [e]
  exact h.sub hk ho

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem roE_regs {m : MachineData} {rg : List (BitVec 64 × Nat)} (r : Reg64) : (roE m rg).regs r = reg m r := rfl

omit [Kraken.Labels] in
theorem roE_wf {m : MachineData} {rg : List (BitVec 64 × Nat)} (h : AllOf (fun r ↦ Rd m.dmem r.1 r.2) rg) :
    (roE m rg).WFRo where
  noWrap _ _ _ hb := (mem_of_allOf h (List.mem_of_getElem? hb)).2
  mapped _ _ _ hb := (mem_of_allOf h (List.mem_of_getElem? hb)).1
  disjointOf r _ _ _ _ _ hn _ hb _ := by
    refine absurd ?_ hn
    show r ∈ List.range rg.length
    rw [List.mem_range]
    exact (List.getElem?_eq_some_iff.mp hb).1

omit [Kraken.Labels] in
theorem vlookup_vs {vs : List RegMm} {r : RegMm} {ls : List Sym}
    (h : vlookup r (vs.map fun r ↦ (r, mkLanes 8 (Sym.vreg r))) = some ls) : ls = mkLanes 8 (Sym.vreg r) := by
  induction vs with
  | nil => cases h
  | cons v vs ih =>
    rw [List.map_cons, vlookup] at h
    split at h
    · rename_i hv
      cases h
      rw [hv]
    · exact ih h

theorem roE_match {m : MachineData} {rg : List (BitVec 64 × Nat)} {sizes : List Nat} {labels : List (Label × Nat)}
    {bounds : List (Sym × Nat)} {aliases : List (Sym × Nat × Int)} {vs : List RegMm}
    (hz : RegionsOk sizes rg) (hlen : sizes.length = rg.length)
    (hl : AllOf (fun p ↦ (roE m rg).base p.2 = (Kraken.Labels.label! p.1).toBitVec) labels)
    (hb : AllOf (fun p ↦ (p.1.eval (roE m rg)).toNat < p.2) bounds)
    (ha : AllOf (fun p ↦ p.1.eval (roE m rg) = (roE m rg).base p.2.1 + BitVec.ofInt 64 p.2.2) aliases) :
    Match (roE m rg) (roS sizes labels bounds aliases vs) m := by
  have h := match_ofMachine_ro (m := m) (vars := fun _ ↦ 0) (ret := 0) (ro := List.range rg.length) (known := []) hz
    trivial hl hb ha
  exact { h with
    roRegions := by show List.range sizes.length = List.range rg.length; rw [hlen]
    vregs := fun r ls hv ↦ by
      obtain rfl := vlookup_vs hv
      intro j hj
      have hj : j < 8 := by have : 64 * j < 512 := hj; omega
      rw [vlaneAt_mkLanes]
      simp only [hj, ↓reduceIte]
      rfl }

end

section
variable [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **A walk that only reads**: from each leaf, the values its state says and what it keeps. -/
theorem ro_walk (hp : NativeRustcX64.Placed code k) {i : Nat} {sizes : List Nat} {labels : List (Label × Nat)}
    {bounds : List (Sym × Nat)} {aliases : List (Sym × Nat × Int)} {vs : List RegMm} {lv : List Leaf}
    (hw : run code jt cuts i (roS sizes labels bounds aliases vs) = some lv) (hok : roOk lv = true)
    (cl : List Reg64) (hcl : lv.all (fun lf ↦ keepsR cl lf.S) = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (rg : List (BitVec 64 × Nat))
    (hz : RegionsOk sizes rg) (hlen : sizes.length = rg.length)
    (hrd : AllOf (fun r ↦ Rd st.data.dmem r.1 r.2) rg)
    (hl : AllOf (fun p ↦ (roE st.data rg).base p.2 = (Kraken.Labels.label! p.1).toBitVec) labels)
    (hb : AllOf (fun p ↦ (p.1.eval (roE st.data rg)).toNat < p.2) bounds)
    (ha : AllOf (fun p ↦ p.1.eval (roE st.data rg) = (roE st.data rg).base p.2.1 + BitVec.ofInt 64 p.2.2) aliases)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', (∀ r v, lf.S.reg r = some v → reg st'.data r = v.eval (roE st.data rg)) →
      CondsOk (roE st.data rg) lf.conds → lf.stop.Ok (roE st.data rg) k st' → Kp cl st.data st'.data →
      Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have hwf := roE_wf hrd
  have ho := List.all_eq_true.mp hok
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc (roE_match hz hlen hl hb ha) fun lf hlf st' h ↦ ?_
  · have := ho lf hlf
    obtain ⟨c, s, stop⟩ := lf
    cases stop <;> first | trivial | simp at this
  · obtain ⟨hm, hc, hs⟩ := h
    have he : lf.S.mem = [] := by
      have := ho lf hlf
      simp only [Bool.and_eq_true, List.isEmpty_iff] at this
      exact this.1
    refine mem_of_allOf cont hlf st' (fun r v h ↦ hm.regs r v h) hc hs ⟨hm.dmem_eq_ro hwf he, hm.df, fun r hr ↦ ?_⟩
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcl lf hlf) r (mem_allRegs r)
    rw [hr, Bool.false_or, beq_iff_eq] at h1
    exact hm.regs r _ h1

end

/-! ## Values as numbers -/

/-- Equality and order of 64-bit values, as the conditions of a walk give them, in numbers. -/
theorem beq_t {a b : BitVec 64} : ((a == b) = true) = (a.toNat = b.toNat) := by
  rw [beq_iff_eq, BitVec.toNat_inj]

theorem beq_f {a b : BitVec 64} : ((a == b) = false) = ¬ (a.toNat = b.toNat) := by
  rw [beq_eq_false_iff_ne, ne_eq, BitVec.toNat_inj]

theorem ult_t {a b : BitVec 64} : (BitVec.ult a b = true) = (a.toNat < b.toNat) := by
  rw [BitVec.ult, decide_eq_true_eq]

theorem ult_f {a b : BitVec 64} : (BitVec.ult a b = false) = (b.toNat ≤ a.toNat) := by
  rw [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]

theorem nadd {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem nsub {a b : BitVec 64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

theorem nlit {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Plus the word of `-j`, its literal taken as `N`. -/
theorem nneg {a : BitVec 64} {N j : Nat} (hN : N + j = 2 ^ 64) (hj : 0 < j) (h : j ≤ a.toNat) :
    (a + BitVec.ofNat 64 N).toNat = a.toNat - j := by
  have := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show N < 2 ^ 64 by omega),
    show a.toNat + N = a.toNat - j + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem ninc {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) : (a + BitVec.ofNat 64 1).toNat = a.toNat + 1 := by
  rw [nadd (by rw [nlit (by omega)]; exact h), nlit (by omega)]

theorem nneg16 {a : BitVec 64} (h : 16 ≤ a.toNat) :
    (a + BitVec.ofNat 64 18446744073709551600).toNat = a.toNat - 16 := nneg (by decide) (by decide) h

theorem sub_pos {a b : BitVec 64} (h : ¬ a.toNat = b.toNat) : 0 < (a - b).toNat := by
  refine Nat.pos_of_ne_zero fun h0 ↦ h ?_
  have h1 : a - b = 0#64 := BitVec.eq_of_toNat_eq h0
  have h2 := BitVec.sub_add_cancel a b
  rw [h1, BitVec.zero_add] at h2
  rw [h2]

/-- An address with no offset. -/
theorem alias0 {x y : BitVec 64} (h : x = y) : x = y + BitVec.ofInt 64 0 := by
  rw [h, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]

/-- **A byte a walk found**: the byte at the start of region `r`. -/
theorem byte_found [Kraken.Labels] {env : Env} {r c : Nat}
    (hm : (env.mem0.get? (env.base r + BitVec.ofNat 64 0)).isSome)
    (h : (SBool.not (.cmp .eq .W8 (.load r 0 1) (.lit c))).eval env = false) :
    env.mem0.get? (env.base r + BitVec.ofNat 64 0) = some (UInt8.ofNat c) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hm
  have h1 : low .W8 (env.load r 0 1) = low .W8 (BitVec.ofNat 64 c) := by
    simpa only [SBool.eval, Sym.eval, CmpOp.apply, Bool.not_eq_false', beq_iff_eq] using h
  have h2 := congrArg BitVec.toNat h1
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  have h3 : byteOf (env.load r 0 1) 0 = x := by
    rw [byteOf_load (by decide) (by decide), Nat.add_zero, hx]
    rfl
  rw [hx, ← h3, byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem and_split (z k : BitVec 64) : (z &&& ~~~k) + (z &&& k) = z := by
  have h0 : (z &&& ~~~k) &&& (z &&& k) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    cases z.getLsbD i <;> cases k.getLsbD i <;> rfl
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h0]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases z.getLsbD i <;> cases k.getLsbD i <;> rfl

/-- **The bytes up to the next multiple of `8`**, as `leaq 7(%x); andq $-8; subq %x` computes them: at most `7`. -/
theorem up8 {x : BitVec 64} (h : x.toNat + 7 < 2 ^ 64) {N : Nat} (hN : N + 8 = 2 ^ 64) :
    (((x + BitVec.ofNat 64 7) &&& BitVec.ofNat 64 N) - x).toNat ≤ 7 := by
  have hc : BitVec.ofNat 64 N = ~~~(BitVec.ofNat 64 7) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_not, nlit (by omega), nlit (by omega)]
    omega
  have h7 : (x + BitVec.ofNat 64 7).toNat = x.toNat + 7 := by
    rw [nadd (by rw [nlit (by omega)]; exact h), nlit (by omega)]
  rw [hc]
  generalize hz : x + BitVec.ofNat 64 7 = z at h7 ⊢
  have hs := congrArg BitVec.toNat (and_split z (BitVec.ofNat 64 7))
  have h1 : (z &&& ~~~(BitVec.ofNat 64 7)).toNat ≤ z.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_left
  have h2 : (z &&& BitVec.ofNat 64 7).toNat ≤ 7 := by
    rw [BitVec.toNat_and, nlit (by omega)]
    exact Nat.and_le_right
  generalize z &&& ~~~(BitVec.ofNat 64 7) = u at hs h1 ⊢
  generalize z &&& BitVec.ofNat 64 7 = v at hs h2
  have hu := u.isLt
  have hz' := z.isLt
  have hsum : u.toNat + v.toNat = z.toNat := by
    rw [BitVec.toNat_add] at hs
    by_cases hlt : u.toNat + v.toNat < 2 ^ 64
    · rwa [Nat.mod_eq_of_lt hlt] at hs
    · rw [show u.toNat + v.toNat = (u.toNat + v.toNat - 2 ^ 64) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hs
      omega
  rw [nsub (by omega)]
  omega

/-- The values of a walk's registers and conditions as 64-bit terms. -/
macro "evals" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, SBool.eval, BinOp.apply, UnOp.apply, CmpOp.apply, low_W64, ext_W64, roE_regs,
    CondsOk, AllOf, and_true, Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.not_eq_true', Bool.not_eq_false',
    beq_t, beq_f, ult_t, ult_f] $[$loc]?)

/-- The numbers of sums and differences that do not wrap around. -/
macro "nums" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := (first
      | omega
      | ((try simp (disch := omega) only [ninc, nadd, nsub, nlit]); omega))) only
    [nneg16, ninc, nadd, nsub, nlit] $[$loc]?)

end

end ProverAsm.Runtime.Topo.PerfCores
