module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Entry

/-!
# Cuts of a function that writes only given bytes

The kernels of WHIR's fold rounds, and their pool jobs, read some bytes `R`, write some bytes `W` and use their stack.
What their cut proofs share:

- `Shape`: what all the cuts of one function have in common: the frame's size, the read-only regions,
    the label regions,
  the aligned regions, and the count `n` of the ghosts that no step changes. `Std s A`: `A` is such a cut; its regions
  past the common ones are windows, each read-only or in `W` (born).
- `Area`: an entry with its bytes; `Area.Ok`: what the entry gives.
- `Base`: the fixed ghosts, and memory as at the entry but on the stack and in `W`. `Win`: the windows of a cut.
- `At`: the machine is at a cut, with `Base`, `Win` and the cut's own facts.
- The rules: `At.walk` (a walk, under any step relation that takes the steps within the bytes),
    `At.edge` (a leaf at the
  next cut), `At.div` (a division), `At.exit` (the return), `Area.Ok.entry` (the entry).
-/

namespace ProverAsm.Whir.X64.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul (KeccakGkr.scratch_iff KeccakGkr.scratchRet_iff KeccakGkr.toNat_sub_of_le)
open ProverX64V3Clmul.KeccakGkr.StepSums (apart_of toNat_off noH)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)

@[expose] public section

/-- **What a function's cuts have in common.** -/
structure Shape where
  /-- The frame's bytes below the return address. -/
  F : Nat
  /-- The read-only regions `1` on: base ghost and size. -/
  ro : List (Nat × Nat)
  /-- The label regions. -/
  labels : List (Label × Nat)
  /-- The aligned regions: the region and its alignment. -/
  al : List (Nat × Nat)
  /-- The ghosts below `n` stay as at the entry. -/
  n : Nat

namespace Shape

/-- The common regions. -/
def rs (s : Shape) : List (Nat × Nat) := (17, s.F + 8) :: s.ro

/-- Their count. -/
def p (s : Shape) : Nat := s.ro.length + 1

/-- The entry's cut, the words `rw` known. -/
def entry (s : Shape) (rw : List Write) : Cut2 where
  i := 0
  rs := s.rs
  regs := allRegs.map fun r => (r, if r == .rsp then .ptr 0 s.F else match findVar r.idx s.ro with
    | some j => .ptr (j + 1) 0
    | none => .var r.idx)
  words := ⟨0, s.F, 8, .var 16⟩ :: rw
  bounds := s.al.map fun q => alignFact q.1 q.2
  ro := List.range' 1 s.ro.length
  labels := s.labels
  dirty := [(0, 0, s.F)]

end Shape

/-- **`A` is a cut of the function**: the common regions, then windows, each read-only or born. -/
def Std (s : Shape) (A : Cut2) : Bool :=
  A.rs.take s.p == s.rs && A.bounds == s.al.map (fun q => alignFact q.1 q.2) && A.labels == s.labels &&
    A.dirty == [(0, 0, s.F)] && (List.range A.rs.length).all fun r =>
      if r = 0 then !A.ro.contains 0 && !A.born.contains 0
      else if r < s.p then A.ro.contains r && !A.born.contains r else A.ro.contains r != A.born.contains r

/-- The writes of a leaf: in the frame, or in a window that the function writes. -/
def limOk (s : Shape) (A : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ s.F) || A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)

/-- **An entry of the function**, with `S` bytes of stack: it reads `R`, and reads and writes `W`; `G` the ghosts. -/
structure Area where
  s : Shape
  m0 : MachineData
  S : Nat
  R : BitVec 64 → Prop
  W : BitVec 64 → Prop
  G : Nat → BitVec 64

namespace Area

/-- The bytes that the function may read. -/
def Rd (x : Area) (q : BitVec 64) : Prop := x.R q ∨ x.W q ∨ scratchRet x.m0 x.S q

/-- The bytes that it may write. -/
def Wr (x : Area) (q : BitVec 64) : Prop := x.W q ∨ scratchRet x.m0 x.S q

/-- The outer memory of the cuts: `W`, and the stack below the frame. -/
def Out (x : Area) (q : BitVec 64) : Prop :=
  x.W q ∨ ((rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat + x.s.F < (rspOf x.m0).toNat)

/-- **What the entry gives.** -/
structure Ok [Kraken.Labels] (x : Area) : Prop where
  fixed : Fixed x.m0 x.s.F x.G
  stk : StackOk x.m0 x.S
  room : x.s.F ≤ x.S
  df : x.m0.df = false
  rdM : ∀ q, x.R q → (x.m0.dmem.get? q).isSome
  wrM : ∀ q, x.W q → (x.m0.dmem.get? q).isSome
  sep : ∀ q, x.W q → ¬ x.R q
  off : ∀ q, scratchRet x.m0 x.S q → ¬ x.R q ∧ ¬ x.W q
  n18 : 18 ≤ x.s.n
  ro : ∀ p ∈ x.s.ro, p.1 < x.s.n ∧ NoWrap (x.G p.1) p.2 ∧ 0 < p.2 ∧ ∀ i < p.2, x.R (x.G p.1 + BitVec.ofNat 64 i)
  lab : ∀ q ∈ x.s.labels, ∃ p, x.s.rs[q.2]? = some p ∧ x.G p.1 = (Kraken.label! q.1).toBitVec
  al : ∀ q ∈ x.s.al, ∃ p, x.s.rs[q.1]? = some p ∧ (x.G p.1).toNat % q.2 = 0 ∧ ∃ e < 64, q.2 = 2 ^ e

end Area

/-- **The fixed ghosts**, and memory as at the entry but on the stack and in `W`. -/
structure Base (x : Area) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  gs : ∀ j < x.s.n, g j = x.G j
  fr : SameOutside x.m0.dmem d.dmem fun q => scratch x.m0 x.S q ∨ x.W q

/-- **The windows of a cut**: bytes of `R`, or of `W` where the window is born; two born windows are apart. -/
def Win (x : Area) (A : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r j n, x.s.p ≤ r → A.rs[r]? = some (j, n) → NoWrap (g j) n ∧ 0 < n ∧
    (r ∈ A.ro → ∀ i < n, x.R (g j + BitVec.ofNat 64 i)) ∧ (r ∈ A.born → ∀ i < n, x.W (g j + BitVec.ofNat 64 i)) ∧
    ∀ r2 j2 n2, x.s.p ≤ r2 → r2 ≠ r → A.rs[r2]? = some (j2, n2) → r ∈ A.born → r2 ∈ A.born → Apart (g j) n (g j2) n2

/-- **The machine at the cut `A`**, with the cut's own facts `Q`. -/
def At [Host] (x : Area) (k : Nat) (A : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  At2 k x.m0 x.s.F x.Out noH A (fun g d => Base x g d ∧ Win x A g ∧ Q g d) g st

end

public section

/-! ## The regions of a cut -/

variable {x : Area} {A B : Cut2}

theorem Shape.rs_length (s : Shape) : s.rs.length = s.p := by simp [Shape.rs, Shape.p]

theorem Std.rs (h : Std x.s A = true) {r : Nat} (hr : r < x.s.p) : A.rs[r]? = x.s.rs[r]? := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1.1.1.1, List.getElem?_take, ite_eq_left hr]

theorem Std.bounds (h : Std x.s A = true) : A.bounds = x.s.al.map fun q => alignFact q.1 q.2 := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

theorem Std.dirty (h : Std x.s A = true) : A.dirty = [(0, 0, x.s.F)] := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem Std.kind (h : Std x.s A = true) {r : Nat} (hr : r < A.rs.length) :
    (r = 0 ∧ r ∉ A.ro ∧ r ∉ A.born) ∨ (0 < r ∧ r < x.s.p ∧ r ∈ A.ro ∧ r ∉ A.born) ∨
      (x.s.p ≤ r ∧ (r ∈ A.ro ∧ r ∉ A.born ∨ r ∉ A.ro ∧ r ∈ A.born)) := by
  simp only [Std, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.2 r (List.mem_range.mpr hr)
  by_cases h0 : r = 0
  · subst h0
    simp at this
    exact .inl ⟨rfl, this.1, this.2⟩
  · by_cases hp : r < x.s.p
    · simp [h0, hp] at this
      exact .inr (.inl ⟨by omega, hp, this.1, this.2⟩)
    · refine .inr (.inr ⟨by omega, ?_⟩)
      by_cases h1 : r ∈ A.ro <;> by_cases h2 : r ∈ A.born <;> simp [h0, hp, h1, h2] at this ⊢

namespace Area.Ok

variable [Kraken.Labels] (h : x.Ok)
include h

theorem rsp : x.S ≤ (rspOf x.m0).toNat ∧ (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 := ⟨h.stk.1, h.stk.2.1⟩

theorem scr (q : BitVec 64) :
    scratch x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat :=
  KeccakGkr.scratch_iff h.rsp.1

theorem scrR (q : BitVec 64) :
    scratchRet x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat + 8 :=
  KeccakGkr.scratchRet_iff h.rsp.1 h.rsp.2

/-- The frame's base. -/
theorem fb : (x.G 17).toNat + x.s.F = (rspOf x.m0).toNat := by
  have hb := congrArg BitVec.toNat h.fixed.base
  have hr := h.room; have h1 := h.rsp
  have hd : x.s.F < 2 ^ 64 := by have := (rspOf x.m0).isLt; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] at hb
  have := (x.G 17).isLt
  omega

/-- A frame byte is one of the function's stack. -/
theorem frameB {i : Nat} (hi : i < x.s.F + 8) :
    scratchRet x.m0 x.S (x.G 17 + BitVec.ofNat 64 i) ∧ (x.G 17 + BitVec.ofNat 64 i).toNat = (x.G 17).toNat + i := by
  have hb := h.fb; have hr := h.room; have h1 := h.rsp
  have e := toNat_off (a := x.G 17) (n := x.s.F + 8) (by unfold NoWrap; omega) hi
  exact ⟨(h.scrR _).2 (by rw [e]; omega), e⟩

/-- **A cut's regions**: the frame, bytes of `R`, or a window. -/
theorem regions {g : Nat → BitVec 64} {d : MachineData} (hA : Std x.s A = true) (hB : Base x g d) {r : Nat}
    {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ r ∉ A.ro ∧ r ∉ A.born ∧ b = x.G 17 ∧ n = x.s.F + 8) ∨
      (0 < r ∧ r < x.s.p ∧ r ∈ A.ro ∧ r ∉ A.born ∧ NoWrap b n ∧ 0 < n ∧ ∀ i < n, x.R (b + BitVec.ofNat 64 i)) ∨
      (x.s.p ≤ r ∧ (r ∈ A.ro ∧ r ∉ A.born ∨ r ∉ A.ro ∧ r ∈ A.born) ∧ ∃ j, A.rs[r]? = some (j, n) ∧ b = g j) := by
  rw [Cut.regions_get] at hb
  obtain ⟨⟨j, n'⟩, hq, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hlt := (List.getElem?_eq_some_iff.mp hq).1
  rcases Std.kind hA hlt with ⟨rfl, h1, h2⟩ | ⟨h0, hp, h1, h2⟩ | ⟨hp, hk⟩
  · rw [Std.rs hA (by unfold Shape.p; omega)] at hq
    simp only [Shape.rs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact .inl ⟨rfl, h1, h2, hB.gs 17 (by have := h.n18; omega), rfl⟩
  · rw [Std.rs hA hp] at hq
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Shape.rs, List.getElem?_cons_succ] at hq
    obtain ⟨e1, e2, e3, e4⟩ := h.ro _ (List.mem_of_getElem? hq)
    refine .inr (.inl ⟨h0, hp, h1, h2, ?_, e3, ?_⟩)
    · rw [hB.gs j e1]; exact e2
    · rw [hB.gs j e1]; exact e4
  · exact .inr (.inr ⟨hp, hk, j, hq, rfl⟩)

theorem read {g : Nat → BitVec 64} {d : MachineData} (hB : Base x g d) {q : BitVec 64} (hq : x.R q) :
    d.dmem.get? q = x.m0.dmem.get? q :=
  hB.fr q fun hn => hn.elim (fun hs => (h.off q (LibcWitness.scratch_scratchRet hs)).1 hq) fun hb => h.sep q hb hq

/-- **A cut's regions are within what the function may read and write.** -/
theorem cutIn {g : Nat → BitVec 64} {d : MachineData} (hA : Std x.s A = true) (hB : Base x g d) (hw : Win x A g) :
    A.In x.Rd x.Wr g := by
  intro r b n hb i hi
  rcases h.regions hA hB hb with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, hro, -, -, -, hR⟩ | ⟨hp, hk, j, hj, rfl⟩
  · have := (h.frameB hi).1
    exact ⟨.inr (.inr this), fun _ => .inr this⟩
  · exact ⟨.inl (hR i hi), fun hn => absurd hro hn⟩
  · obtain ⟨-, -, h1, h2, -⟩ := hw r j n hp hj
    rcases hk with ⟨hro, -⟩ | ⟨-, hbo⟩
    · exact ⟨.inl (h1 hro i hi), fun hn => absurd hro hn⟩
    · exact ⟨.inr (.inl (h2 hbo i hi)), fun _ => .inl (h2 hbo i hi)⟩

/-- **The windows of a cut are well placed.** -/
theorem fresh {g : Nat → BitVec 64} {d : MachineData} (hA : Std x.s A = true) (hB : Base x g d) (hw : Win x A g)
    (hk : Kept x.m0.dmem d.dmem) : Fresh2 x.m0 d x.Out A g x.s.p := by
  intro r hr b n hb
  rcases h.regions hA hB hb with ⟨h0, -⟩ | ⟨-, hlt, -⟩ | ⟨-, hkd, j, hj, rfl⟩
  · unfold Shape.p at hr; omega
  · omega
  obtain ⟨hnw, hn, h1, h2, h3⟩ := hw r j n hr hj
  -- a byte of the window is of `R` or of `W`
  have hRW : ∀ i < n, x.R (g j + BitVec.ofNat 64 i) ∨ x.W (g j + BitVec.ofNat 64 i) := fun i hi =>
    hkd.elim (fun hk => .inl (h1 hk.1 i hi)) fun hk => .inr (h2 hk.2 i hi)
  refine ⟨fun i hi => hk _ ((hRW i hi).elim (h.rdM _) (h.wrM _)), hnw, fun r2 b2 n2 hne hb2 hor => ?_,
    fun hnb i hi ho => ?_, fun hbo i hi => .inl (.inl (h2 hbo i hi))⟩
  · rcases h.regions hA hB hb2 with ⟨rfl, -, -, rfl, rfl⟩ | ⟨-, -, hro2, -, -, hn2, hR2⟩ | ⟨hp2, hk2, j2, hj2, rfl⟩
    · exact apart_of hn (by omega) fun i hi i' hi' e => (hRW i hi).elim
        (fun hr => (h.off _ (h.frameB hi').1).1 (e ▸ hr)) fun hr => (h.off _ (h.frameB hi').1).2 (e ▸ hr)
    · rcases hkd with ⟨hro, -⟩ | ⟨-, hbo⟩
      · exact absurd hor (by simp [hro, hro2])
      · exact apart_of hn hn2 fun i hi i' hi' e => h.sep _ (h2 hbo i hi) (e ▸ hR2 i' hi')
    · obtain ⟨hnw2, hn2, h12, h22, -⟩ := hw r2 j2 n2 hp2 hj2
      rcases hkd with ⟨hro, -⟩ | ⟨-, hbo⟩ <;> rcases hk2 with ⟨hro2, -⟩ | ⟨-, hbo2⟩
      · exact absurd hor (by simp [hro, hro2])
      · exact apart_of hn hn2 fun i hi i' hi' e => h.sep _ (h22 hbo2 i' hi') (e ▸ h1 hro i hi)
      · exact apart_of hn hn2 fun i hi i' hi' e => h.sep _ (h2 hbo i hi) (e ▸ h12 hro2 i' hi')
      · exact h3 r2 j2 n2 hp2 hne hj2 hbo hbo2
  · have hro : r ∈ A.ro := hkd.elim (fun hk => hk.1) fun hk => absurd hk.2 hnb
    rcases ho with ho | ⟨o1, o2⟩
    · exact h.sep _ ho (h1 hro i hi)
    · exact (h.off _ ((h.scrR _).2 ⟨o1, by omega⟩)).1 (h1 hro i hi)

end Area.Ok

/-! ## Values of the fixed ghosts -/

theorem gOf_low {σ : List (Nat × Sym)} {n : Nat} (hσ : ∀ q ∈ σ, n ≤ q.1) [Kraken.Labels] {env : Env} {j : Nat}
    (hj : j < n) :
    gOf σ env j = env.vars j := by
  have : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      obtain ⟨a, s⟩ := q
      have ha : (j == a) = false := by
        have := hσ (a, s) (List.mem_cons_self ..)
        simp only at this
        simp only [beq_eq_false_iff_ne]; omega
      simp only [List.lookup, ha]
      exact ih fun q hq => hσ q (List.mem_cons_of_mem _ hq)
  simp [gOf, sv, this, Sym.eval]

theorem edge_parts {n : Nat} {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOkF n σ A B p S lim = true) : (∀ q ∈ σ, n ≤ q.1) ∧ writesWithin S lim = true := by
  unfold edgeOkF at h
  simp only [Bool.and_eq_true] at h
  exact ⟨fun q hq => Nat.le_of_ble_eq_true (List.all_eq_true.mp h.1.1.1.1.1.1.1.1.2 q hq), h.1.1.2⟩

/-! ## The rules -/

variable [Host] {k : Nat} {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat →
    BitVec 64} {st st' : MachineState}

/-- The bytes of a leaf's writes: on the function's stack, or in `W`. -/
theorem At.lim (h : x.Ok) (hA : At x k A Q g st) (sA : Std x.s A = true) {lim : List (Nat × Nat × Nat)}
    (hl : limOk x.s A lim = true) {a : BitVec 64} (ha : InLim (A.envAt k g st.data) lim a) :
    ((x.G 17).toNat ≤ a.toNat ∧ a.toNat < (x.G 17).toNat + x.s.F) ∨ x.W a := by
  obtain ⟨hB, hw, -⟩ := hA.p
  obtain ⟨q, hq, b, sz, hr, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases h.regions sA hB hr with ⟨h0, -, hbo, rfl, rfl⟩ | ⟨hr0, -, -, hbo, -⟩ | ⟨hp, hk, j, hj, rfl⟩
  · rcases hq' with ⟨-, hs⟩ | ⟨hc, -⟩
    · exact .inl ⟨by omega, by omega⟩
    · exact absurd (List.contains_iff_mem.mp hc) hbo
  · rcases hq' with ⟨h0, -⟩ | ⟨hc, -⟩
    · omega
    · exact absurd (List.contains_iff_mem.mp hc) hbo
  · rcases hq' with ⟨h0, -⟩ | ⟨hc, hs⟩
    · unfold Shape.p at hp; omega
    · rw [sizeAt_of hr] at hs
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g j) (n := sz) (a := a) (by omega) (by omega)
      exact .inr ((hw q.1 j sz hp hj).2.2.2.1 (List.contains_iff_mem.mp hc) i hi)

/-- Memory after a leaf: as before but in its writes. -/
theorem At.same (hA : At x k A Q g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {q : BitVec 64}
    (hq : ¬ InLim (A.envAt k g st.data) lim q) : st'.data.dmem.get? q = st.data.dmem.get? q :=
  hm.sameOutside_within hA.wf hw q hq

/-- **A walk from a cut**, under any step relation that takes the steps within the function's bytes. -/
theorem At.walk {tr : MachineState → (MachineState → Prop) → Prop} (h : x.Ok) (hl : Lift tr x.Rd x.Wr)
    {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (sA : Std x.s A = true)
    (hA : At x k A Q g st) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually tr R st') lv) :
    Eventually tr R st :=
  At2.walkR hl hp hA (h.cutIn sA hA.p.1 hA.p.2.1) hw hret cont

/-- **`Base` across a leaf.** -/
theorem At.base (h : x.Ok) (sA : Std x.s A = true) (hA : At x k A Q g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : limOk x.s A lim = true) {g' : Nat → BitVec 64} (e : ∀ j < x.s.n, g' j = g j) : Base x g' st'.data where
  df := hm.df.trans hA.p.1.df
  gs j hj := (e j hj).trans (hA.p.1.gs j hj)
  fr q hq := (hA.same hm hw fun ha => hq ((hA.lim h sA hl ha).imp_left fun ⟨h1, h2⟩ => by
    have := h.fb; have := h.room
    exact (h.scr q).2 ⟨by omega, by omega⟩)).trans (hA.p.1.fr q hq)

/-- The aligned regions of a cut. -/
theorem Base.bounds (h : x.Ok) {d : MachineData} (sB : Std x.s B = true) (hB : Base x g d) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [Std.bounds sB] at hq
  obtain ⟨⟨r, a⟩, hra, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨j, n⟩, hj, hm, e, he, rfl⟩ := h.al _ hra
  simp only at hj hm
  have hlt : r < x.s.p := by rw [← Shape.rs_length]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hjn : j < x.s.n := by
    have hmem := List.mem_of_getElem? hj
    simp only [Shape.rs, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, -⟩ | hmem
    · have := h.n18; omega
    · exact (h.ro _ hmem).1
  have hb : (B.envAt k g d).base r = x.G j := by
    refine Env.base_eq (n := n) ?_
    show (B.regions g)[r]? = _
    rw [Cut.regions_get, Std.rs sB hlt, hj, ← hB.gs j hjn]
    rfl
  have h2 : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) he
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **A leaf at the next cut.** -/
theorem At.edge (h : x.Ok) (sA : Std x.s A = true) (sB : Std x.s B = true) (hA : At x k A Q g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOkF x.s.n σ A B x.s.p S lim = true) (hl : limOk x.s A lim = true)
    (hw : Win x B (gOf σ (A.envAt k g st.data)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ : Base x (gOf σ (A.envAt k g st.data)) st'.data → Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At x k B Q' (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hσ, hwr⟩ := edge_parts hok
  have hB := hA.base h sA hm hwr hl (g' := gOf σ (A.envAt k g st.data)) fun j hj => gOf_low hσ hj
  have hk : Kept x.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine hA.nextFO hm hpc hok (h.fresh sB hB hw hk) hal (hB.bounds h sB) (fun a ha => ?_) ⟨hB, hw, hQ hB⟩
  rcases ha with ha | ha
  · have hfr : ((x.G 17).toNat ≤ a.toNat ∧ a.toNat < (x.G 17).toNat + x.s.F) ∨ x.W a :=
      (inLim_append.mp ha).elim (fun h1 => hA.lim h sA (by
        rw [Std.dirty sA]; simp [limOk]) h1) fun h1 => hA.lim h sA hl h1
    rcases hfr with ⟨h1, h2⟩ | h1
    · refine .inl ?_
      rw [Std.dirty sB]
      refine ⟨_, List.mem_singleton_self _, x.G 17, x.s.F + 8, ?_, h1, h2⟩
      show (B.regions _)[0]? = _
      rw [Cut.regions_get, Std.rs sB (by unfold Shape.p; omega)]
      show some (gOf σ (A.envAt k g st.data) 17, x.s.F + 8) = _
      rw [hB.gs 17 (by have := h.n18; omega)]
    · exact .inr (.inr (.inl (.inl h1)))
  · exact ha.elim

/-- The facts at a cut may be changed. -/
theorem At.imp (hA : At x k A Q g st) (h : Q g st.data → Q' g st.data) : At x k A Q' g st :=
  { hA with p := ⟨hA.p.1, hA.p.2.1, h hA.p.2.2⟩ }

/-- **The return.** -/
theorem At.exit (h : x.Ok) (sA : Std x.s A = true) (hA : At x k A Q g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk x.s.F A.toCut S a lim = true) (hl : limOk x.s A lim = true) :
    st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ Saved x.m0 st'.data ∧ st'.data.df = false ∧
      (SameOutside x.m0.dmem st'.data.dmem fun q => scratch x.m0 x.S q ∨ x.W q) ∧
      ∀ q, ¬ InLim (A.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hwr : writesWithin S lim = true := by simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  obtain ⟨e1, e2, e3, -⟩ := At2.exit hA hm hpc hok
  have hB := hA.base h sA hm hwr hl (g' := g) fun _ _ => rfl
  exact ⟨e1, e2, e3, hB.df, hB.fr, fun q hq => hA.same hm hwr hq⟩

/-! ## A division -/

omit [Host] in
/-- **A cut with two of its ghosts set**: those of a division's results. -/
theorem Win.setG {i : Nat} {v : BitVec 64} (hw : Win x A g) (hr : ∀ p ∈ A.rs, p.1 ≠ i) : Win x A (setG g i v) := by
  have e : ∀ {r : Nat} {q : Nat × Nat}, A.rs[r]? = some q → Cfg.setG g i v q.1 = g q.1 := fun h =>
    setG_ne (hr _ (List.mem_of_getElem? h))
  intro r j n hp hj
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw r j n hp hj
  rw [show Cfg.setG g i v j = g j from e hj]
  refine ⟨h1, h2, h3, h4, fun r2 j2 n2 hp2 hne hj2 hb hb2 => ?_⟩
  rw [show Cfg.setG g i v j2 = g j2 from e hj2]
  exact h5 r2 j2 n2 hp2 hne hj2 hb hb2

/-- What a division's check asks: the ghosts `60` and `61` free at the cut, RDX zero, the divisor and the dividend. -/
def divOk (s : Shape) (A B : Cut2) (w : Width) (r : Reg64) (num den : Sym) : Bool :=
  edgeOkF s.n [] A B s.p (afterDiv 60 61 A.S) [(0, 0, s.F)] && stFree (some 60) A.S && stFree (some 61) A.S &&
    A.rs.all (fun p => p.1 != 60 && p.1 != 61) && A.S.reg .rdx == some (.lit 0) &&
    A.S.reg .rax == some (match w with | .W64 => num | w => .un .trunc w num) && A.S.reg r == some den &&
    B.i == A.i + 1 && B.aliases.isEmpty && decide (B.rs.length ≤ s.p) && decide (s.n ≤ 60)

/-- **A division** of `N` by `D`, at the cut `A`: the quotient and the remainder are the ghosts `60` and `61` at
    `B`. -/
theorem At.div {tr : MachineState → (MachineState → Prop) → Prop} (h : x.Ok) (hl : Lift tr x.Rd x.Wr)
    {code : List Directive} (hp : Placed code k) (sA : Std x.s A = true) (sB : Std x.s B = true)
      (hA : At x k A Q g st)
    {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} {num den : Sym} (hok : divOk x.s A B w r num den = true)
    (hin : code[A.i]? = some (divDir w r)) {N D : Nat} (hD : 0 < D) (hN : N < 2 ^ w.bits) (hDw : D < 2 ^ w.bits)
    (hnum : ∀ v v', (num.eval (A.envAt k (setG (setG g 60 v) 61 v') st.data)).toNat = N)
    (hden : ∀ v v', (den.eval (A.envAt k (setG (setG g 60 v) 61 v') st.data)).toNat = D)
    (hQ : ∀ g' d, (∀ j, j ≠ 60 → j ≠ 61 → g' j = g j) → g' 60 = BitVec.ofNat 64 (N / D) →
      g' 61 = BitVec.ofNat 64 (N % D) →
      d.dmem = st.data.dmem → Q' g' d) :
    Eventually tr (fun st' => ∃ g', At x k B Q' g' st') st := by
  simp only [divOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hed, f60⟩, f61⟩, hrs⟩, hdx⟩, hax⟩, hdi⟩, hi⟩, hba⟩, hlen⟩, hn⟩ := hok
  have hr : ∀ p ∈ A.rs, p.1 ≠ 60 ∧ p.1 ≠ 61 := fun p hp => by
    have := List.all_eq_true.mp hrs p hp
    simpa using this
  have hset : ∀ {g : Nat → BitVec 64} {d : MachineData} {i : Nat} {v : BitVec 64}, 60 ≤ i → (∀ p ∈ A.rs, p.1 ≠ i) →
      Base x g d ∧ Win x A g ∧ True → Base x (setG g i v) d ∧ Win x A (setG g i v) ∧ True :=
    fun hi hr ⟨hB, hW, _⟩ => ⟨{ hB with gs := fun j hj => (setG_ne (by omega)).trans (hB.gs j hj) }, hW.setG hr,
      trivial⟩
  have h0 : At x k A (fun _ _ => True) g st := hA.imp fun _ => trivial
  have h1 := At2.update h0 (j := 60) (x := BitVec.ofNat 64 (N / D)) (by decide) (fun p hp =>
    (hr p hp).1) f60 (fun _ => Iff.rfl)
    (hset (by decide) (fun p hp => (hr p hp).1) h0.p)
  have h2 : At x k A (fun _ _ => True) (setG (setG g 60 (BitVec.ofNat 64 (N / D))) 61 (BitVec.ofNat 64 (N % D))) st :=
    At2.update h1 (j := 61) (x := BitVec.ofNat 64 (N % D)) (by decide) (fun p hp => (hr p hp).2) f61 (fun _ =>
      Iff.rfl)
      (hset (by decide) (fun p hp => (hr p hp).2) h1.p)
  have g60 : setG (setG g 60 (BitVec.ofNat 64 (N / D))) 61 (BitVec.ofNat 64 (N % D)) 60 = BitVec.ofNat 64 (N / D) :=
    (setG_ne (show (60 : Nat) ≠ 61 by decide)).trans setG_eq
  have g61 : setG (setG g 60 (BitVec.ofNat 64 (N / D))) 61 (BitVec.ofNat 64 (N % D)) 61 = BitVec.ofNat 64 (N % D) :=
    setG_eq
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + A.i) := hA.pc
  subst hpc
  have eax : (low w (d.regs.get64 .rax)).toNat = N := by
    rw [h2.m.regs .rax _ hax]
    rcases hw with rfl | rfl
    · show (low .W32 (UnOp.apply .trunc .W32 (num.eval _))).toNat = N
      have := hnum (BitVec.ofNat 64 (N / D)) (BitVec.ofNat 64 (N % D))
      simp only [Width.bits] at hN
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
      rw [this]; omega
    · show (low .W64 (num.eval _)).toNat = N
      rw [low_W64]
      exact hnum _ _
  have edi : (low w (d.regs.get64 r)).toNat = D := by
    rw [h2.m.regs r _ hdi]
    have := hden (BitVec.ofNat 64 (N / D)) (BitVec.ofNat 64 (N % D))
    rcases hw with rfl | rfl
    · simp only [Width.bits] at hDw
      simp only [low, Width.bits, BitVec.toNat_setWidth]
      rw [this]; omega
    · rw [low_W64]; exact this
  refine Eventually.thenR hl (step_divAcc (i := 60) (j := 61) hw (placed_infix hp hin) h2.m ?_ ?_ ?_ ?_) fun st1
    ⟨hpc1, hm1⟩ => ?_
  · rw [h2.m.regs .rdx _ hdx]
    rcases hw with rfl | rfl <;> rfl
  · intro e
    rw [e] at edi
    simp at edi
    omega
  · rw [udivW, eax, edi]; exact g60
  · rw [umodW, eax, edi]; exact g61
  · have hBa : B.aliases = [] := List.isEmpty_iff.mp hba
    refine .done _ ⟨_, At.edge (σ := []) h sA sB h2 hm1 (by rw [hpc1, hi,
      Nat.add_assoc]) hed (by simp [limOk]) (fun r j n hp hj => ?_)
      (fun q hq => by rw [hBa] at hq; cases hq) fun _ => hQ _ _ (fun j h6 h7 => ?_) g60 g61 ?_⟩
    · have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    · exact (setG_ne h7).trans (setG_ne h6)
    · exact hm1.dmem_eq_ro h2.wf rfl

/-! ## The entry -/

/-- The value of a word that the entry knows. -/
@[expose] def wval (x : Area) : Sym → BitVec 64
  | .lit n => BitVec.ofNat 64 n
  | .var j => x.G j
  | .ptr r _ => x.G ((x.s.rs[r]?).map (·.1) |>.getD 0)
  | _ => 0

/-- The words that the entry knows: literals, fixed ghosts and pointers to the common regions. -/
@[expose] def wordsOk (s : Shape) (rw : List Write) : Bool :=
  rw.all fun w => w.n == 8 && decide (w.r < s.p) && match w.v with
    | .lit _ => true
    | .var j => decide (j < s.n)
    | .ptr r o => decide (r < s.p) && o == 0
    | _ => false

/-- **The entry.** -/
theorem Area.Ok.entry (h : x.Ok) {rw : List Write} (hs : Std x.s (x.s.entry rw) = true) (hrw : wordsOk x.s rw = true)
    (hmem : ∀ w ∈ rw, WordAt x.m0.dmem (x.G ((x.s.rs[w.r]?).map (·.1) |>.getD 0) + BitVec.ofNat 64 w.off) 8
      (wval x w.v).toNat) :
    At x k (x.s.entry rw) (fun _ d => d = x.m0) x.G ⟨x.m0, Host.addrOf k⟩ := by
  have hB : Base x x.G x.m0 := ⟨h.df, fun _ _ => rfl, SameOutside.refl _ _⟩
  have hW : Win x (x.s.entry rw) x.G := fun r j n hp hj => by
    have h1 := (List.getElem?_eq_some_iff.mp hj).1
    have h2 : (x.s.entry rw).rs.length = x.s.p := Shape.rs_length _
    omega
  have hrsp := h.rsp; have hfb := h.fb; have hroom := h.room
  have hbase : ∀ r < x.s.p, ((x.s.entry rw).envAt k x.G x.m0).base r = x.G ((x.s.rs[r]?).map (·.1) |>.getD 0) :=
    fun r hr => by
    obtain ⟨p, hp⟩ : ∃ p, x.s.rs[r]? = some p := ⟨_, List.getElem?_eq_getElem (by rw [Shape.rs_length]; exact hr)⟩
    rw [hp]
    refine Env.base_eq (n := p.2) ?_
    show (Cut.regions _ x.G)[r]? = _
    rw [Cut.regions_get]
    show (x.s.rs[r]?).map _ = _
    rw [hp]; rfl
  have hw0 : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, ((x.s.entry rw).regions x.G)[r]? = some (b,
    n) → r < x.s.p := fun {r b n} hr => by
    have := regions_lt (B := (x.s.entry rw).toCut) (g' := x.G) hr
    rwa [show (x.s.entry rw).rs = x.s.rs from rfl, Shape.rs_length] at this
  refine ⟨rfl, h.fixed, ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' hn hne hr hr' => ?_⟩,
    Cut2.match_of (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => ?_) (fun p hp => by cases hp)
      (fun p hp => by cases hp) (hB.bounds h hs), Kept.refl _, SameOutside.refl _ _, fun r b n hr _ i hi ho => ?_,
    (fun r hr => by cases hr), hB, hW, rfl⟩
  · rcases h.regions hs hB hr with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, -, hw, -⟩ | ⟨hp, -⟩
    · omega
    · exact hw
    · exact absurd (hw0 hr) (by omega)
  · rcases h.regions hs hB hr with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, -, -, -, hR⟩ | ⟨hp, -⟩
    · have hsc := (h.scrR _).1 (h.frameB hi).1
      obtain ⟨o, ho, e⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (n := x.S + 8)
        (a := x.G 17 + BitVec.ofNat 64 i) (by rw [KeccakGkr.toNat_sub_of_le hrsp.1]; exact hsc.1)
        (by rw [KeccakGkr.toNat_sub_of_le hrsp.1]; omega)
      show (x.m0.dmem.get? _).isSome
      rw [e]
      exact h.stk.2.2 o ho
    · exact h.rdM _ (hR i hi)
    · exact absurd (hw0 hr) (by omega)
  · rcases h.regions hs hB hr with ⟨rfl, -, -, rfl, rfl⟩ | ⟨-, -, hro, -⟩ | ⟨hp, -⟩
    · rcases h.regions hs hB hr' with ⟨rfl, -⟩ | ⟨-, -, -, -, -, hn', hR⟩ | ⟨hp, -⟩
      · exact absurd rfl hne
      · exact apart_of (by omega) hn' fun i hi i' hi' e => (h.off _ (h.frameB hi).1).1 (e ▸ hR i' hi')
      · exact absurd (hw0 hr') (by omega)
    · exact absurd hro hn
    · exact absurd (hw0 hr) (by omega)
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    by_cases hr : r = .rsp
    · subst hr
      show rspOf x.m0 = x.G 17 + BitVec.ofInt 64 ((x.s.F : Nat) : Int)
      rw [BitVec.ofInt_natCast]
      exact h.fixed.base.symm
    · simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hr, Bool.false_eq_true,
        ite_false]
      split
      · rename_i j hj
        obtain ⟨n, hn⟩ := findVar_spec hj
        show x.m0.regs.get64 r = ((x.s.entry rw).envAt k x.G x.m0).base (j + 1) + BitVec.ofInt 64 0
        rw [hbase _ (by have := (List.getElem?_eq_some_iff.mp hn).1; unfold Shape.p; omega)]
        simp only [Shape.rs, List.getElem?_cons_succ, hn, Option.map_some, Option.getD_some]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact (h.fixed.regs r).symm
      · exact (h.fixed.regs r).symm
  · rcases List.mem_cons.mp hw with rfl | hw
    · show x.m0.dmem.get? (x.G 17 + BitVec.ofNat 64 (x.s.F + i)) = some (Sym.byteOf (x.G 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, h.fixed.base, h.fixed.ret]
      refine get?_of_word (fun j hj => ?_) hi
      have := h.stk.2.2 (x.S + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · have hw' := List.all_eq_true.mp hrw w hw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
      obtain ⟨⟨hn, hr⟩, hv⟩ := hw'
      rw [hn] at hi
      have hval : w.v.eval ((x.s.entry rw).envAt k x.G x.m0) = wval x w.v := by
        revert hv
        cases w.v <;> simp only [Bool.false_eq_true, false_implies, wval, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq]
        · intro; rfl
        · intro; rfl
        · rintro ⟨h1, rfl⟩
          show _ + BitVec.ofInt 64 0 = _
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hbase _ h1]
      show x.m0.dmem.get? (((x.s.entry rw).envAt k x.G x.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval ((x.s.entry rw).envAt k x.G x.m0)) i)
      rw [hbase _ hr, hval]
      exact ProverX64V3Clmul.KeccakGkr.StepSums.word_bytes (hmem w hw) rfl rfl i hi
  · obtain ⟨p', h1, h2⟩ := h.lab p hp
    refine (hbase p.2 (by rw [← Shape.rs_length]; exact (List.getElem?_eq_some_iff.mp h1).1)).trans ?_
    rw [h1]; exact h2
  · rcases h.regions hs hB hr with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, -, -, -, hR⟩ | ⟨hp, -⟩
    · rcases ho with ho | ho
      · exact (h.off _ (h.frameB hi).1).2 ho
      · have := (h.frameB hi).2; omega
    · rcases ho with ho | ⟨h1, h2⟩
      · exact h.sep _ ho (hR i hi)
      · exact (h.off _ ((h.scrR _).2 ⟨h1, by omega⟩)).1 (hR i hi)
    · exact absurd (hw0 hr) (by omega)

end

end ProverAsm.Whir.X64.Fold
