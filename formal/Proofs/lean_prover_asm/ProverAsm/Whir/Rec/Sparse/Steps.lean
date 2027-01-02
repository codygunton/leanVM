module

public import ProverAsm.Whir.Rec.Sparse.Kit
public import ProverAsm.Whir.Rec.OpenFirst.Mid
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The sparse arm: its loops over held buffers (x86-64)

- `Cx.endW`: a leaf of a walk that writes the frame and held blocks; the blocks `own2` stay.
- `Cx.rd`: a number of a buffer as a word of a region. `Cx.grow`: a buffer that has `a` numbers has `a + c` after a leaf that writes `c` more.
- `StepKept` is transitive, and keeps the numbers of a held buffer.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Whir.Rec.OpenFirst (part_ok parts_apart extra_of has_grow)
open ProverX64V3Clmul.Whir.Open (Has)
open ProverX64V3Clmul.Whir.Open.HeapWalk (shift_add)

set_option linter.unusedSectionVars false

public section

section
variable [Kraken.Labels] {m0 m m' m'' : MachineData} {own own' : List (BitVec 64 × Nat)}

theorem StepKept.refl : StepKept m0 own m m := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

theorem StepKept.trans (h : StepKept m0 own m m') (h' : StepKept m0 own m' m'') : StepKept m0 own m m'' := by
  have := h.1.trans h'.1
  exact ⟨this, h.2.trans h'.2⟩

theorem StepKept.sub (h : StepKept m0 own m m') (hs : ∀ b ∈ own', b ∈ own) : StepKept m0 own' m m' := ⟨h.1, h.2.sub hs⟩

/-- The numbers of a held buffer stay. -/
theorem has_keep {n : Nat} {F : Nat → Nat} {b : BitVec 64 × Nat} (h : Has n F b.1 m) (hs : OwnSame own m.dmem m'.dmem) (hb : b ∈ own) (hn : 8 * n ≤ b.2) : Has n F b.1 m' :=
  h.same fun i hi ↦ Eqs.ofOwn hs (.inr ⟨b, hb, rfl, hn⟩) i hi

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 own2 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st st' : MachineState} {L : List (Nat × Nat)}
  {A : Cut2} {g : Nat → BitVec 64} {es : List (BitVec 64 × Nat)} {lf : Leaf}

/-- **A leaf of a walk that writes the frame and held blocks.** `own2`: the blocks that it does not write. -/
theorem Cx.endW (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data) (hl : lf.Holds (A.envAt k g st.data) k st')
    (hE : Extra S m0 st.data es) (hA : WideAt m0 recFrame es A g) (h12 : ∀ b ∈ own1, b ∈ own2) (h2 : ∀ b ∈ own2, b ∈ own) (f' o : Nat) (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = recFrame + 8)
    (lim : List (Nat × Nat × Nat)) (hw : writesWithin lf.S lim = true)
    (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨ ∃ i r, p.1 = i + 1 ∧ es[i]? = some r ∧ p.2.2 ≤ r.2 ∧ ∃ c ∈ own, c ∉ own2 ∧ ∀ q, InRange r.1 r.2 q → InRange c.1 c.2 q) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f' σ' lines own (L ++ frOf lim) st'.data ∧ FrSame m0 recFrame frN (frOf lim) st.data.dmem st'.data.dmem ∧ OwnSame own2 st.data.dmem st'.data.dmem ∧
      (∀ {o : Nat} {v : Sym}, hasWord A lf.S 0 (o + 8) v = true → FrWord m0 o (v.eval (A.envAt k g st.data)).toNat st'.data) ∧
      (∀ r {v : Sym}, lf.S.reg r = some v → reg st'.data r = v.eval (A.envAt k g st.data)) ∧ (∀ r {o : Nat}, lf.S.reg r = some (.ptr 0 ((o + 8 : Nat) : Int)) → reg st'.data r = fr m0 o) ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, ∀ i r, p.1 = i + 1 → es[i]? = some r → ¬ (r.1.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < r.1.toNat + p.2.2)) → st'.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨h1, h3, h4, h5⟩ := seg_leaf (own1 := own2) C.home C.args C.room hM.kept hA hE h2 hl (f' := f') (o := o) hsp ho hw hlim
  obtain ⟨-, -, h6⟩ := wide_leaf C.home C.args hM.kept (by decide) C.room hA hE hl hsp ho hw fun p hp ↦ (hlim p hp).imp_right fun ⟨i, r, a1, a2, a3, c, hc, _, a4⟩ ↦ ⟨i, r, a1, a2, a3, fun q hq ↦ .inr ⟨c, hc, a4 q hq⟩⟩
  exact ⟨hM.trans_keep (h1.less h12), h1.frame, h1.same, h3, h4, h5, h6⟩

/-- Number `i + j` of a held buffer, as a word of a region that starts at number `i`. -/
theorem rd_word (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own st.data) {b : BitVec 64 × Nat} (hb : b ∈ own) {n : Nat} {F : Nat → Nat} (h : Has n F b.1 st.data) (hn : 8 * n ≤ b.2) {i j : Nat} (hi : i + j < n) :
    WordAt st.data.dmem (b.1 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * j)) 8 (F (i + j)) := by
  have e : b.1 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * j) = b.1 + BitVec.ofNat 64 (8 * (i + j)) := by rw [shift_add]; congr 2; omega
  rw [e]
  exact ⟨(part_ok hk hb (o := 8 * (i + j)) (n := 8) (by omega) (by decide)).1, h (i + j) hi⟩

/-- **A buffer with `a` numbers has `c` more** after a leaf that writes the next `c`, which are its region `i + 1`. -/
theorem Cx.grow (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own st.data) {b : BitVec 64 × Nat} (hb : b ∈ own) {a c i : Nat} {F : Nat → Nat}
    (h : Has a F b.1 st.data) (hB : 8 * (a + c) ≤ b.2) (h0 : 0 < c) (hi : es[i]? = some (b.1 + BitVec.ofNat 64 (8 * a), 8 * c))
    (hs : ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ [(i + 1, 0, 8 * c)], ∀ j r, p.1 = j + 1 → es[j]? = some r → ¬ (r.1.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < r.1.toNat + p.2.2)) → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hv : ∀ j < c, WordAt st'.data.dmem (b.1 + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * j)) 8 (F (a + j))) : Has (a + c) F b.1 st'.data := by
  refine has_grow h (fun x hx ↦ ?_) fun j hj ↦ ?_
  · have hq := part_ok hk hb (o := x) (n := 1) (by omega) (by decide)
    refine hs _ (hk.own_stk C.home hb (hq.2.2.2.2 _ (ProverAsm.Runtime.inRange_self (by decide)))) fun y hy j r' e1 e2 ↦ ?_
    obtain rfl := List.mem_singleton.mp hy
    obtain rfl : i = j := by simpa using e1
    rw [hi] at e2
    cases e2
    have e : (b.1 + BitVec.ofNat 64 (8 * a)).toNat = b.1.toNat + 8 * a := (part_ok hk hb (o := 8 * a) (n := 1) (by omega) (by decide)).2.2.1
    rw [hq.2.2.1]
    show ¬ ((b.1 + BitVec.ofNat 64 (8 * a)).toNat + 0 ≤ _ ∧ _)
    rw [e]
    omega
  · have := (hv j hj).2
    rwa [shift_add, show 8 * a + 8 * j = 8 * (a + j) by omega] at this

end

#guard_axioms Cx.endW
#guard_axioms Cx.grow

end

end ProverAsm.Whir.Rec.Sparse
