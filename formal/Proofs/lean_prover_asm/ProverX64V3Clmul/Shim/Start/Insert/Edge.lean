module

public import ProverX64V3Clmul.Shim.Start.Insert.Facts
public import Elf.X64.Sym.Cfg.At2

/-!
# The hint map's `insert`: an edge between cuts

Every cut of `insert` has the base regions `base5` (the frame, `out`, the header, the value, the
pool) and, from region 5 on, windows into the table's block (`InBlk`). Its dirty range is the
frame's 88 bytes; the heap part `Hp` is the block.

- `base_regions`: at a cut, regions 0 to 4 are `baseRegs`;
- `At2.edge`: a leaf at a cut, its windows ranges of the block, its writes in the frame or in
  `A`'s windows.
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable

public section

variable [Host] {k : Nat} {c : Ctx}

/-- What a cut of `insert` looks like: the base regions first, the pool's label at region 4, its
dirty ranges the frame's, no born region. -/
def CutOk (A : Cut2) : Prop :=
  A.rs.take 5 = base5 ∧ A.labels = labsI ∧ (∀ q ∈ A.dirty, q = (0, 0, 88)) ∧ A.born = []

theorem cutOk_entry : CutOk entry := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [entry, Cut2.entry]

theorem cutOk95 : CutOk c95 := by
  refine ⟨rfl, rfl, by simp [c95], rfl⟩
theorem cutOk102 : CutOk c102 := by
  refine ⟨rfl, rfl, by simp [c102], rfl⟩
theorem cutOk116 : CutOk c116 := by
  refine ⟨rfl, rfl, by simp [c116], rfl⟩
theorem cutOk149 : CutOk c149 := by
  refine ⟨rfl, rfl, by simp [c149], rfl⟩
theorem cutOk198 : CutOk c198 := by
  refine ⟨rfl, rfl, by simp [c198], rfl⟩
theorem cutOk202 : CutOk c202 := by
  refine ⟨rfl, rfl, by simp [c202, c149], rfl⟩
theorem cutOk153 : CutOk c153 := by
  refine ⟨rfl, rfl, by simp [c153], rfl⟩
theorem cutOk163 : CutOk c163 := by
  refine ⟨rfl, rfl, by simp [c163], rfl⟩


/-- Region `r < 5` of a cut is `baseRegs`'s. -/
theorem base_regions {A : Cut2} (hc : CutOk A) {g : Nat → BitVec 64}
    (hf : Fixed c.m0 frameSize g) (h18 : g 18 = poolA) {r : Nat} (hr : r < 5) :
    (A.regions g)[r]? = (baseRegs c)[r]? := by
  rw [Cut.regions_get, show A.rs = A.rs.take 5 ++ A.rs.drop 5 from (List.take_append_drop _ _).symm,
    hc.1, List.getElem?_append_left (by simp [base5]; omega)]
  have e17 : g 17 = c.fr := hf.base_eq
  have e5 : g 5 = c.out := hf.regs .rdi
  have e4 : g 4 = c.hdr := hf.regs .rsi
  have e2 : g 2 = c.val := hf.regs .rcx
  rcases r with _ | _ | _ | _ | _ | r
  · simp [base5, baseRegs, e17]
  · simp [base5, baseRegs, e5]
  · simp [base5, baseRegs, e4]
  · simp [base5, baseRegs, e2]
  · simp [base5, baseRegs, h18]
  · omega

/-- The pool's base ghost at a cut. -/
theorem At2.g18 {A : Cut2} (hc : CutOk A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) A P g st) : g 18 = poolA := by
  have h := hA.m.labels poolLabel 4 (by simp only [Cut2.S, init, hc.2.1]; rfl)
  rw [Env.base] at h
  have hr : (A.regions g)[4]? = some (g 18, 16) := by
    rw [Cut.regions_get, show A.rs = A.rs.take 5 ++ A.rs.drop 5 from (List.take_append_drop _ _).symm,
      hc.1, List.getElem?_append_left (by simp [base5])]
    rfl
  have h' : ((A.regions g)[4]?.map (·.1)).getD 0 = (Kraken.label! poolLabel).toBitVec := h
  rw [hr] at h'
  exact h'

/-- **A leaf at a cut** `B` under `σ`: `B`'s windows ranges of the block, those both written apart;
the leaf's writes in the frame or `A`'s windows (`lim`); `B`'s aliases, bounds and facts. -/
theorem At2.edge (he : Facts c) {A B : Cut2} (hcA : CutOk A) (hcB : CutOk B)
    (hdB : B.dirty = [(0, 0, 88)])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 5 S lim = true)
    (h18 : σ.lookup 18 = none)
    (hlim : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 88) ∨ (5 ≤ q.1 ∧ q.2.2 ≤ sizeAt A.toCut q.1))
    (hwinA : ∀ r b n, 5 ≤ r → (A.regions g)[r]? = some (b, n) → InBlk c b n)
    (hwinB : ∀ r b n, 5 ≤ r → (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      InBlk c b n)
    (happ : ∀ r r2 b n b2 n2, 5 ≤ r → 5 ≤ r2 → r ≠ r2 →
      (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      (B.regions (gOf σ (A.envAt k g st.data)))[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize (Out c) (Hp c) B P' (gOf σ (A.envAt k g st.data)) st' := by
  set g' := gOf σ (A.envAt k g st.data) with hg'
  have hσ : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1.1.1
  have hlow : ∀ j < 18, g' j = g j := fun j hj => by
    simp only [hg', gOf, fixed_sv hσ hj]; rfl
  have hf' : Fixed c.m0 frameSize g' := hA.fixed.of_low hlow
  have h18' : g' 18 = poolA := by
    rw [← At2.g18 hcA hA]
    simp only [hg', gOf, sv, h18, Option.getD_none]; rfl
  have hk : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hnw := he.blk.2.2
  refine At2.next hA hm hpc hok ?_ hal hbd (fun a ha => ?_) hP
  · intro r hr b n hb
    have hw := he.win hk (hwinB r b n hr hb)
    refine ⟨hw.mapped, hw.noWrap, fun r2 b2 n2 hne hb2 hro => ?_, fun _ => hw.out,
      fun hb' => by rw [hcB.2.2.2] at hb'; cases hb'⟩
    rcases Nat.lt_or_ge r2 5 with h5 | h5
    · rw [base_regions hcB hf' h18' h5] at hb2
      exact hw.apart _ (List.mem_of_getElem? hb2)
    · exact happ r r2 b n b2 n2 hr h5 (Ne.symm hne) hb hb2 hro
  · rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha
    · have hb0 : (A.envAt k g st.data).regions[0]? = some (c.fr, 96) := by
        show (A.regions g)[0]? = _
        rw [base_regions hcA hA.fixed (At2.g18 hcA hA) (by decide)]; rfl
      have hframe : q.1 = 0 → q.2.2 ≤ 88 →
          InLim (B.envAt k g' st'.data) B.dirty a := fun h0 hhi => by
        rw [h0, hb0] at hb
        cases hb
        refine ⟨(0, 0, 88), by rw [hdB]; exact List.mem_singleton_self _, c.fr, 96, ?_,
          by simp only; omega, by simp only; omega⟩
        show (B.regions g')[0]? = _
        rw [base_regions hcB hf' h18' (by decide)]; rfl
      rw [List.mem_append] at hq
      rcases hq with hq | hq
      · exact .inl (hframe (by rw [hcA.2.2.1 q hq]) (by rw [hcA.2.2.1 q hq]))
      · rcases hlim q hq with ⟨h0, hhi⟩ | ⟨h5, hhi⟩
        · exact .inl (hframe h0 hhi)
        · right
          have hsz := sizeAt_of (c := A.toCut) (g := g) hb
          obtain ⟨hb1, hb2⟩ := hwinA q.1 b sz h5 hb
          show InRange c.blkB c.blkN a
          rw [inRange_iff hnw]
          omega
    · exact .inr ha

end

end ProverX64V3Clmul.Shim.Start.Insert
