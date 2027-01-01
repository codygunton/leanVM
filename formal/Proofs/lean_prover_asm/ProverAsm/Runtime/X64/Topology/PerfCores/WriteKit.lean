module

public import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public import Elf.X64.Sym.Cfg.Frame

/-!
# Loops that write one block (x86-64)

`perf_cores` fills a `Vec<usize>` in three inlined loops. As in `ScanKit`, a walk of one knows nothing of the frame: its
only region is the piece it writes, placed by an alias at the address the code computes (`wr_walk`).

`Wr cl V m0 m`: from `m0` to `m` memory is the same outside the bytes `V` and no byte of it is lost, and the direction
flag and the registers outside `cl` are the same.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The state of a walk that writes one region, of `n` bytes; the vector registers `vs` as they are. -/
def wrS (n : Nat) (aliases : List (Sym × Nat × Int)) (vs : List RegMm) : SState :=
  { init [n] [] [] [] aliases with roRegions := [], vregs := vs.map fun r ↦ (r, mkLanes 8 (Sym.vreg r)) }

/-- Its environment from `m`, the region at `a`. -/
def wrE (m : MachineData) (a : BitVec 64) (n : Nat) : Env :=
  { Env.ofMachine m [(a, n)] (fun _ ↦ 0) 0 with roRegions := [] }

/-- Every leaf wrote the region only, and it stops at a cut. -/
def wrOk (n : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ writesWithin lf.S [(0, 0, n)] && match lf.stop with | .at _ => true | _ => false

/-- **What a stretch that writes the bytes `V` keeps**, the registers it changes in `cl`. -/
structure Wr (cl : List Reg64) (V : BitVec 64 → Prop) (m0 m : MachineData) : Prop where
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem V
  df : m.df = m0.df
  regs : ∀ r, cl.contains r = false → reg m r = reg m0 r

end

public section

theorem Wr.refl {cl : List Reg64} {V : BitVec 64 → Prop} (m : MachineData) : Wr cl V m m :=
  ⟨fun _ h ↦ h, fun _ _ ↦ rfl, rfl, fun _ _ ↦ rfl⟩

theorem Wr.trans {cl : List Reg64} {V : BitVec 64 → Prop} {m0 m1 m2 : MachineData} (h : Wr cl V m0 m1)
    (h' : Wr cl V m1 m2) : Wr cl V m0 m2 :=
  ⟨fun p hp ↦ h'.kept p (h.kept p hp), fun p hp ↦ (h'.same p hp).trans (h.same p hp), h'.df.trans h.df,
    fun r hr ↦ (h'.regs r hr).trans (h.regs r hr)⟩

theorem Wr.mono {cl cl' : List Reg64} {V V' : BitVec 64 → Prop} {m0 m : MachineData} (h : Wr cl V m0 m)
    (hV : ∀ p, V p → V' p) (hcl : ∀ r, cl'.contains r = false → cl.contains r = false) : Wr cl' V' m0 m :=
  ⟨h.kept, fun p hp ↦ h.same p fun h' ↦ hp (hV p h'), h.df, fun r hr ↦ h.regs r (hcl r hr)⟩

/-- What a stretch keeps, with more registers given up. -/
theorem Wr.widen {cl cl' : List Reg64} {V : BitVec 64 → Prop} {m0 m : MachineData} (h : Wr cl V m0 m)
    (hc : (allRegs.all fun r ↦ cl'.contains r || !cl.contains r) = true) : Wr cl' V m0 m :=
  h.mono (fun _ h ↦ h) fun r hr ↦ by
    have h1 := List.all_eq_true.mp hc r (mem_allRegs r)
    rw [hr, Bool.false_or, Bool.not_eq_true'] at h1
    exact h1

theorem Kp.wr {cl : List Reg64} {V : BitVec 64 → Prop} {m0 m : MachineData} (h : Kp cl m0 m) : Wr cl V m0 m :=
  ⟨fun p hp ↦ by rw [h.mem]; exact hp, fun p _ ↦ by rw [h.mem], h.df, h.regs⟩

/-- A readable range stays one. -/
theorem Rd.kept {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Rd d a n) (hk : Kept d d') : Rd d' a n :=
  ⟨fun i hi ↦ hk _ (h.1 i hi), h.2⟩

/-- A piece of a range. -/
theorem inRange_piece {a p : BitVec 64} {n o k : Nat} (ho : o + k ≤ n)
    (h : InRange (a + BitVec.ofNat 64 o) k p) : InRange a n p := by
  unfold InRange at *
  have h1 := p.isLt
  have h2 := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  rw [BitVec.toNat_sub]
  omega

section
variable [Kraken.Labels] {m : MachineData} {a : BitVec 64} {n : Nat}

omit [Kraken.Labels] in
theorem wrE_regs (r : Reg64) : (wrE m a n).regs r = reg m r := rfl

omit [Kraken.Labels] in
theorem wrE_region {r : Nat} {b : BitVec 64} {sz : Nat} (h : (wrE m a n).regions[r]? = some (b, sz)) :
    r = 0 ∧ b = a ∧ sz = n := by
  change [(a, n)][r]? = some (b, sz) at h
  rcases r with - | r
  · rw [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨rfl, h.1.symm, h.2.symm⟩
  · rw [List.getElem?_cons_succ, List.getElem?_nil] at h
    cases h

omit [Kraken.Labels] in
theorem wrE_wf (h : Rd m.dmem a n) : (wrE m a n).WFRo where
  noWrap r b sz hb := by
    obtain ⟨-, rfl, rfl⟩ := wrE_region hb
    exact h.2
  mapped r b sz hb := by
    obtain ⟨-, rfl, rfl⟩ := wrE_region hb
    exact h.1
  disjointOf r r' b b' sz sz' _ hne h1 h2 :=
    absurd ((wrE_region h1).1.trans (wrE_region h2).1.symm) hne

theorem wrE_match {aliases : List (Sym × Nat × Int)} {vs : List RegMm}
    (ha : AllOf (fun p ↦ p.1.eval (wrE m a n) = (wrE m a n).base p.2.1 + BitVec.ofInt 64 p.2.2) aliases) :
    Match (wrE m a n) (wrS n aliases vs) m := by
  have h := match_ofMachine_ro (m := m) (regions := [(a, n)]) (vars := fun _ ↦ 0) (ret := 0) (ro := [])
    (sregions := [n]) (known := []) (labels := []) (bounds := []) ⟨rfl, trivial⟩ trivial trivial trivial ha
  exact { h with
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

/-- **A walk that writes one region**: from each leaf, the values its state says and what it keeps. -/
theorem wr_walk (hp : NativeRustcX64.Placed code k) {i n : Nat} {aliases : List (Sym × Nat × Int)} {vs : List RegMm} {lv : List Leaf}
    (hw : run code jt cuts i (wrS n aliases vs) = some lv) (hok : wrOk n lv = true)
    (cl : List Reg64) (hcl : lv.all (fun lf ↦ keepsR cl lf.S) = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (a : BitVec 64) (hrd : Rd st.data.dmem a n)
    (ha : AllOf (fun p ↦ p.1.eval (wrE st.data a n) = (wrE st.data a n).base p.2.1 + BitVec.ofInt 64 p.2.2) aliases)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', (∀ r v, lf.S.reg r = some v → reg st'.data r = v.eval (wrE st.data a n)) →
      CondsOk (wrE st.data a n) lf.conds → lf.stop.Ok (wrE st.data a n) k st' →
      Wr cl (InRange a n) st.data st'.data → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  have hwf := wrE_wf hrd
  have ho := List.all_eq_true.mp hok
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc (wrE_match ha) fun lf hlf st' h ↦ ?_
  · have := ho lf hlf
    obtain ⟨c, s, stop⟩ := lf
    cases stop <;> simp at this ⊢ <;> trivial
  · obtain ⟨hm, hc, hs⟩ := h
    have he : writesWithin lf.S [(0, 0, n)] = true := by
      have := ho lf hlf
      rw [Bool.and_eq_true] at this
      exact this.1
    refine mem_of_allOf cont hlf st' (fun r v h ↦ hm.regs r v h) hc hs
      ⟨hm.kept_ro hwf, (hm.sameOutside_within hwf he).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_, hm.df,
        fun r hr ↦ ?_⟩
    · rw [List.mem_singleton] at hq
      subst hq
      obtain ⟨-, rfl, rfl⟩ := wrE_region hb
      have h1 : b.toNat + 0 ≤ p.toNat := h1
      have h2 : p.toNat < b.toNat + sz := h2
      unfold InRange
      rw [nsub (by omega)]
      omega
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcl lf hlf) r (mem_allRegs r)
      rw [hr, Bool.false_or, beq_iff_eq] at h1
      exact hm.regs r _ h1

end

/-! ## Words and masks -/

/-- `8 * x`, as a scaled index. -/
theorem mul8 (x : BitVec 64) : x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide),
    Nat.mul_comm]

/-- **A mask that clears the low `j` bits**, its literal taken as `N`. -/
theorem and_high (x : BitVec 64) {N j : Nat} (hj : j < 64) (hN : N + 2 ^ j = 2 ^ 64) :
    (x &&& BitVec.ofNat 64 N).toNat = x.toNat - x.toNat % 2 ^ j := by
  have h2 : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hj
  have h0 : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hc : BitVec.ofNat 64 N = ~~~(BitVec.ofNat 64 (2 ^ j - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h1 := congrArg BitVec.toNat (and_split x (BitVec.ofNat 64 (2 ^ j - 1)))
  have h3 : (x &&& BitVec.ofNat 64 (2 ^ j - 1)).toNat = x.toNat % 2 ^ j := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  have h4 : (x &&& ~~~(BitVec.ofNat 64 (2 ^ j - 1))).toNat ≤ x.toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_left
  have h5 := x.isLt
  have h6 := Nat.mod_le x.toNat (2 ^ j)
  rw [BitVec.toNat_add, h3] at h1
  rw [hc]
  by_cases hlt : (x &&& ~~~(BitVec.ofNat 64 (2 ^ j - 1))).toNat + x.toNat % 2 ^ j < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hlt] at h1
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega

/-- `testb $12` finds a bit: at least `4` of the low four bits' value. -/
theorem and12 (x : BitVec 64) (h : ¬ x.toNat &&& 12 = 0) : 4 ≤ x.toNat % 16 := by
  refine Nat.le_of_not_lt fun hlt ↦ h ?_
  have h1 : x.toNat &&& 12 = x.toNat % 16 &&& 12 := by
    rw [← (Nat.and_two_pow_sub_one_eq_mod x.toNat 4 : x.toNat &&& 15 = x.toNat % 16), Nat.and_assoc,
      show 15 &&& 12 = 12 from rfl]
  have h2 : ∀ y < 4, y &&& 12 = 0 := by decide
  rw [h1]
  exact h2 _ hlt

/-- A walk's values and conditions in numbers, in the environment of `wr_walk`. -/
macro "evalw" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, SBool.eval, BinOp.apply, UnOp.apply, CmpOp.apply, low_W64, ext_W64, wrE_regs,
    Bool.not_eq_true', Bool.not_eq_false', beq_t, beq_f, ult_t, ult_f] $[$loc]?)

end

end ProverAsm.Runtime.Topo.PerfCores
